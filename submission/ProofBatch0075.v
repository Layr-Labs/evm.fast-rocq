From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0039 ProofBatch0046 ProofBatch0031 ProofBatch0038 ProofBatch0072 ProofBatch0029 ProofBatch0050 ProofBatch0002 ProofBatch0023 ProofBatch0040 ProofBatch0032 ProofBatch0028 ProofBatch0052 ProofBatch0013 ProofBatch0074 ProofBatch0033 ProofBatch0059 ProofBatch0036 ProofBatch0004 ProofBatch0058 ProofBatch0020 ProofBatch0018 ProofBatch0011 ProofBatch0026 ProofBatch0025 ProofBatch0001 ProofBatch0060 ProofBatch0035 ProofBatch0024 ProofBatch0044 ProofBatch0042 ProofBatch0073 ProofBatch0069 ProofBatch0068 ProofBatch0055 ProofBatch0053 ProofBatch0051 ProofBatch0067 ProofBatch0006 ProofBatch0066 ProofBatch0034 ProofBatch0043 ProofBatch0021 ProofBatch0054 ProofBatch0010 ProofBatch0014 ProofBatch0045 ProofBatch0049 ProofBatch0022 ProofBatch0061 ProofBatch0037 ProofBatch0056 ProofBatch0047 ProofBatch0070 ProofBatch0065 ProofBatch0064 ProofBatch0009 ProofBatch0041 ProofBatch0005 ProofBatch0007 ProofBatch0017 ProofBatch0048 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0057.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.

Module Qz1800.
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
Import Qz5 Qz3 Qz7e Qz19d Qz659 Qz9de Qz3ff Qz19e Qz5f7.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz16c6 Qz16c9 Qz3ae Qzbe7 Qz5f Qz17 Qz2ff Qz6a2 Qz3fc Qz400 Qz7 Qz3fa Qz39b Qzca5 Qz1 Qz1a3.
Import Qz17fe Qz17ff Qz4b.
Theorem sender_recovery_word {F}(s t:state 64 F) tx cid hp sender st pad frontier (a:word64) rv:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tx")tx ->has_word s(strlit "chain_id")cid ->
has_word s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender ->
(forall entry,reached recovery_routine s public_key_routine entry ->
has_word entry(strlit "tx")tx ->has_word entry(strlit "chain_id")cid ->
has_word entry(strlit "out64")(hp+n2w 1)%w ->
recovery_encoder_regions entry a /\recovery_hash_regions entry a /\recovery_curve_regions entry a) ->
evaluate(recovery_routine,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(recovery_preserves_reached_frame s t tx cid hp sender st pad frontier rv (word_points_to a(memory s a))
(proj1 M) Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc & Hash & Curve).
change(memory last a=memory s a);rewrite(public_recovery_regions_word entry last a v
(path_mapped _ _ _ _ M At) Enc Hash Curve Body);exact Own.
Qed.
End Qz1800.

Module Qz1801.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ff Qz196.
Definition sender_cid_operand:exp 64:=match sender_body with Seq(panLang.Call _ _ [_;e;_]) _=>e|_=>Const(n2w 0)end.
Definition sender_recovery_call:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id")
[Var Local(strlit "tx");sender_cid_operand;Var Local(strlit "sender")].
Definition after_sender_recovery:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq sender_recovery_call after_sender_recovery.
Proof. reflexivity. Qed.
Lemma sender_call_parameters (v c:panSem.v 64) (sender:word64) pc ls sh:
lookup_code guest_table(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->
pc=recovery_routine /\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\
FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP guest_table(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(recovery_routine,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(shaped_one v(eq_sym V))as[tx ->];destruct(shaped_one c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qz9b4.
Theorem returning_sender_call_frames {F}(s t:state 64 F) sender:
code s=guest_table ->has_word s(strlit "sender")sender ->evaluate(sender_recovery_call,s)=(None,t) ->
exists en last rv tx cid,reached sender_recovery_call s recovery_routine en /\
evaluate(recovery_routine,en)=(Some(panSem.Return rv),last) /\
has_word en(strlit "tx")tx /\has_word en(strlit "chain_id")cid /\has_word en(strlit "out20")sender /\
globals en=globals s /\memory en=memory s /\memory t=memory last /\globals t=globals last.
Proof.
intros C Send E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(R:reached sender_recovery_call s pc (set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");sender_cid_operand;Var Local(strlit "sender")]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s sender_cid_operand)as[c|];[|discriminate];injection Args as <-.
rewrite C in Look;destruct(sender_call_parameters v c sender _ _ _ Look)as(-> & tx & cid & Tx & Id & Out).
exists (set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End Qz1801.

Module Qz1802.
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
Import Qz3 Qz5 Qz7e Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ae.
Definition generic_encoder_mark(p:prog 64):=match p with DecCall k _ f _ (DecCall l _ g _ _)=>
bool_decide(k=strlit "bound") && bool_decide(f=strlit "tx_encode_bound") && bool_decide(l=strlit "buf") && bool_decide(g=strlit "alloc")|_=>false end.
Import Qz634 Qz5f9 Qz5db Qz5d9 Qz1801 Qz3ff Qz17ff Qz63b ProtectedGlobal Qz1012.
Example generic_encoder_outside_writers:forallb(excluded_entry generic_encoder_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:output_tail_floor_check sender_recovery_call=true.
Proof. vm_compute;reflexivity. Qed.



Import Qz162 Qz4b.

Theorem reached_sender_encoder_regions_at_word {F}(start s t pk:state 64 F)lower hp a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start sender_body s ->
evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
heap_ptr_at s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->
reached sender_recovery_call s public_key_routine pk ->recovery_encoder_regions pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(reached_trans _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached Qz1d.entry_call start sender_recovery_call s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Call Here)as At.
pose proof(reached_exit_clock _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:guest_arenas u).
{ eapply(paired_source_arena generic_encoder_mark start u encoding_program lower);try eassumption;try reflexivity;
try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(observed_output_floor generic_encoder_mark sender_recovery_call s u encoding_program (w2n a+8)
generic_encoder_outside_writers (proj1(path_mapped _ _ _ _ Map Recovery)) sender_call_floor_check Floor Here eq_refl)
as(next & Ptr & Bound).
destruct Arenas as(cap & fp & sp & Pointers & Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as <-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
Qed.
End Qz1802.

Module Qz1803.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ff Qz196.
Import Qz7 Qz19d Qz34f Qz320 Qz17fd Qz1801 Qz17ff Qz46 Qz1a3.
Definition sponge_entry_mark(p:prog 64):=match p with
|Dec k One (Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") && bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i")
|_=>false end.
Definition calls_keccak_name(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:origins_checked sponge_entry_mark no_origin calls_keccak_name /\sponge_entry_mark hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma sponge_entry_arguments (vs:list(panSem.v 64)) pc ls sh:
lookup_code guest_table(strlit "keccak256")vs=Some(pc,(ls,sh)) ->
exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= _ <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(shaped_one n(eq_sym N))as[len ->];destruct(shaped_one out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem sender_hash_arguments {F}(s u:state 64 F):
code s=guest_table ->reached sender_recovery_call s hash_body u ->
exists dst n,has_word u(strlit "out")dst /\has_word u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D & P) & Hit).
destruct(reached_incoming sponge_entry_mark no_origin calls_keccak_name D P sender_recovery_call s u hash_body C eq_refl eq_refl At Hit)
as(p & v & Seen & _ & [No|(f & args & ls & rt & Fn & _ & (vs & A & Look & _) & ->)]);[discriminate|].
unfold calls_keccak_name in Fn;apply bool_decide_spec in Fn;subst f;rewrite(path_code _ _ C _ _ Seen)in Look.
destruct(sponge_entry_arguments _ _ _ _ Look)as(n & out & N & O);exists out,n;exact(conj O N).
Qed.
Import Qz60f.
End Qz1803.

Module Qz1804.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma binding_before_observer {F} mark allow k sh f args b target (s dest:state 64 F):
forallb(excluded_entry mark allow)(functions guestAst)=true ->code s=guest_table ->
mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->
reached(DecCall k sh f args b)s target dest ->
exists pc ls rt v z,Qz7e.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let bound:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args b)s b bound /\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & u & Edge & Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(excluded_reach mark allow Closed _ _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition mark_alloc_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem marked_buffer_before_observer {F} mark target key size tail (s dest:state 64 F) hp:
forallb(excluded_entry mark mark_alloc_calls)(functions guestAst)=true ->
mark(marked_buffer key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->
mark target=true ->size<dimword 64 ->code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
reached(marked_buffer key size tail)s target dest ->
exists u,reached(marked_buffer key size tail)s tail u /\reached tail u target dest /\
has_word u key hp /\w2n hp+size<=w2n(heap_next hp(n2w size))<=w2n heap_limit.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(binding_before_observer _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)
as(pc & ls & rt & val & z & (args & A & L & _) & Run & Edge & Tail).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L)as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in * end.
destruct(binding_before_observer _ _ _ _ _ _ _ _ _ _ Closed (C:code bound=guest_table) Off2 eq_refl Hit Tail)
as(pc2 & ls2 & rt2 & v & mid & (vs & Args & Look & _) & Body & Edge2 & After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(w & V & Arg & ->);injection V as <-.
destruct(heap_alloc_return (set_locals ls2(dec_clock bound)) mid (n2w size) v C Arg Body)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qz1804.

Module Qz1805.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ff Qz196.
Import Qz7 Qz19d Qz34f Qz320 Qz17fd Qz1801 Qz17ff Qz1a3.
Import Qz1a2 Qz3ac Qz431 Qz2f4 Qz1ad Qz3b2 Qz46.
Import Qz1803 Qz1804.
Definition nonhash_recovery_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";
"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";
"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";
"fp_sub";"heap_mark";"heap_release";"max";"memcpy";"mod_half";"mod_sub";
"modinv_bin";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";
"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";
"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";
"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";
"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";
"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"].
Example nonhash_recovery_closed:forallb(excluded_entry sponge_entry_mark nonhash_recovery_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition signature_parameters:=function_body guestFn_signature_recovery_parameters.
Definition after_signature_parameters:=match public_key_hash_tail with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma signature_output_argument (v c:panSem.v 64)(hp:word64) pc ls rt:
lookup_code guest_table(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->
pc=signature_parameters /\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP guest_table(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(signature_parameters,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem signing_buffer_origin {F}(en u:state 64 F) hp:
code en=guest_table ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
reached public_key_routine en hash_body u ->
exists entry,reached public_key_routine en signature_parameters entry /\reached signature_parameters entry hash_body u /\
has_word entry(strlit "out_hash")hp /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit.
Proof.
intros C Hp Top At.
destruct(marked_buffer_before_observer sponge_entry_mark hash_body (strlit "h") 32 public_key_hash_tail en u hp
ltac:(vm_compute;reflexivity) eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s & Seen & Path & H & Fit).
pose proof(path_code _ _ C _ _ Seen)as Cs.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters")
[Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]after_signature_parameters)s q t)in Edge.
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Tick) end.
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as <-.
rewrite Cs in Look;destruct(signature_output_argument v c hp _ _ _ Look)as(-> & Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(excluded_reach sponge_entry_mark nonhash_recovery_calls nonhash_recovery_closed _ _ _ _
(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))
(eq_refl:excludes_site sponge_entry_mark nonhash_recovery_calls after_signature_parameters=true) Tail)as No;discriminate No.
Qed.
End Qz1805.

Module Qz1806.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ff Qz196.
Import Qz7 Qz19d Qz34f Qz320 Qz17fd Qz1801 Qz17ff.
Import Qz1a2 Qz3ac Qz431 Qz2f4 Qz1ad Qz3b2 Qz46.
Import Qz3e Qz1a3 Qz4bf.
Section Trace.
Variables (target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=
if stop p then true else if target p then false else if excludes_site target allow p then true else
match p with
|Seq a b=>trace_local a &&framed key a &&trace_local b
|If _ a b=>trace_local a &&trace_local b
|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b
|DecCall k _ f _ b=>allow f &&negb(bool_decide(key=k))&&trace_local b
|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(excluded_entry target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition traced_value p s:=exists q u,stop q=true /\reached p s q u /\reached q u dst last /\FLOOKUP(locals u)key=Some value.
Lemma trace_value_lift p s q u:child_run p s q u ->traced_value q u ->traced_value p s.
Proof. intros Edge (b & t & S & At & To & K);exists b,t;split;[exact S|split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma trace_value_sound p s:code s=guest_table ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->traced_value p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn [trace_local]in Check;
lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];
destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex;
[pose proof(excluded_reach _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & Edge & Tail)];[rewrite Eq in T;congruence|];
apply(trace_value_lift _ _ _ _ Edge);pose proof(child_code _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(slot_update_unequal _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+ apply IHp1;assumption.
+ apply IHp2;try assumption;erewrite framed_sound;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with |- traced_value (if ?cond then _ else _) _=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(excluded_reach _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+ apply IHp;try assumption;change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(slot_update_unequal _ _ _ _ Diff);exact K.
Qed.
End Trace.

Section WordTrace.
Variables (target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition traced_local :=traced_value stop key dst last (ValWord w).


Hypothesis Closed:forallb(excluded_entry target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma trace_local_sound p s:code s=guest_table ->trace_local target stop allow key p=true ->
has_word s key w ->reached p s dst last ->traced_local p s.
Proof. exact(trace_value_sound target stop allow key dst last (ValWord w) Closed Hit p s). Qed.
End WordTrace.
End Qz1806.

Module Qz1807.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ff Qz196.
Import Qz7 Qz19d Qz34f Qz320 Qz17fd Qz1801 Qz17ff Qz1a3.
Import Qz1a2 Qz3ac Qz431 Qz2f4 Qz1ad Qz3b2 Qz46.
Import list.
Lemma evaluated_last_local {F}(s:state 64 F) args k (w:word64) vs:
has_word s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn [app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as <-;exists [];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma last_parameter_lookup (ps:list(varname*shape))(us:list(panSem.v 64)) k sh v fm:
List.length ps=List.length us ->
FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t] ps IH];intros [|u us] fm E;try discriminate E.
- change(FLOOKUP(fm |+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us (fm |+ (n,u)));cbn in E;lia.
Qed.
Definition plain_forward (discard:bool) f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma last_local_at_callee {F}(s dest:state 64 F) discard f args key (w:word64) target ps k body rt:
code s=guest_table ->has_word s key w ->List.length ps=List.length args ->
FLOOKUP guest_table f=Some(ps++[(k,One)],(body,rt)) ->
plain_forward discard f (args++[Var Local key])<>target ->
reached(plain_forward discard f (args++[Var Local key]))s target dest ->
exists en,reached body en target dest /\has_word en k w /\code en=guest_table.
Proof.
intros C K Len Fn Ne Path;destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & u & Edge & Tail)];[contradiction|].
assert(Ent:exists ls rt',Qz7e.entry_call s f (args++[Var Local key]) q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls & sh & (vs & Args & Look & _) & ->).
destruct(evaluated_last_local s args key w vs K Args)as(us & -> & N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply last_parameter_lookup;lia|exact C]].
Qed.
End Qz1807.

Module Qz1808.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ff Qz196.
Import Qz7 Qz19d Qz34f Qz320 Qz17fd Qz1801 Qz17ff Qz1a3.
Import Qz1a2 Qz3ac Qz431 Qz2f4 Qz1ad Qz3b2 Qz46.
Import Qz1803 Qz1804.
Import Qz1805 Qz1806 Qz1807 Qz3e.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition signing_variants:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition signing_name k:=strlit(match k with |Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition signing_body k:=function_body(match k with |Signpre155=>guestFn_signing_hash_pre155 |Sign155=>guestFn_signing_hash_155 |Sign2930=>guestFn_signing_hash_2930 |Sign1559=>guestFn_signing_hash_1559 |Sign4844=>guestFn_signing_hash_4844 |Sign7702=>guestFn_signing_hash_7702 end).
Definition variant_args k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition variant_params k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition signing_call k:=plain_forward true(signing_name k)(variant_args k++[local_arg "out_hash"]).
Definition matches_signing_call (p:prog 64) k:=match p with
|panLang.Call(Some(None,None)) f [Var Local x;Var Local o]=>match k with Sign155=>false|_=>
bool_decide((f,x,o)=(signing_name k,strlit "tx",strlit "out_hash"))end
|panLang.Call(Some(None,None)) f [Var Local x;Var Local c;Var Local o]=>match k with Sign155=>
bool_decide((f,x,c,o)=(signing_name k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end
|_=>false end.
Definition observes_signing_call(p:prog 64):=existsb(matches_signing_call p)signing_variants.
Definition signing_mode_body:=function_body guestFn_tx_signing_hash_mode.
Definition mode_args k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));
match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition mode_parameters:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition hash_args:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition signing_hash_call:=plain_forward true(strlit "keccak256")(hash_args++[local_arg "out"]).
Definition observes_signing_hash(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [RField i(Var Local x);RField j(Var Local y);Var Local o]=>
bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out"))
|_=>false end.
Example signing_argument_routes:
trace_local sponge_entry_mark observes_signing_call nonhash_recovery_calls (strlit "out_hash") signature_parameters=true /\
trace_local sponge_entry_mark observes_signing_hash nonhash_recovery_calls (strlit "out") signing_mode_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma signing_call_selected p:observes_signing_call p=true ->exists k,p=signing_call k.
Proof.
unfold observes_signing_call;intros Found;apply existsb_exists in Found as(k & _ & Found);exists k.
destruct k;unfold matches_signing_call in Found;
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;
apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma signing_hash_selected p:observes_signing_hash p=true ->p=signing_hash_call.
Proof.
unfold observes_signing_hash;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition inner_sponge_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma sponge_same_entry {F}(en u:state 64 F):
code en=guest_table ->reached hash_body en hash_body u ->u=en.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(q & t & Edge & Tail)];[reflexivity|].
set(rest:=match hash_body with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(excluded_reach sponge_entry_mark inner_sponge_calls ltac:(vm_compute;reflexivity) rest _ hash_body u
(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) eq_refl Tail)as No;discriminate No.
Qed.
Theorem signing_hash_uses_buffer {F}(en u:state 64 F) hp:code en=guest_table ->has_word en(strlit "out_hash")hp ->
reached signature_parameters en hash_body u ->has_word u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants & Hash).
destruct(trace_local_sound _ _ _ _ _ _ _ nonhash_recovery_closed (eq_refl:sponge_entry_mark hash_body=true) _ _ C Variants Out At)
as(p & caller & Choice & Site & To & Bound);destruct(signing_call_selected p Choice)as(k & ->).
pose proof(path_code _ _ C _ _ Site)as C1.
destruct(last_local_at_callee caller u true(signing_name k)(variant_args k)(strlit "out_hash")hp hash_body
(variant_params k)(strlit "out")(signing_body k)One C1 Bound ltac:(destruct k;reflexivity)
ltac:(destruct k;vm_compute;reflexivity) ltac:(discriminate) To)as(wrapper & W & H & Cw).
assert(Route:signing_body k=plain_forward false(strlit "tx_signing_hash_mode")(mode_args k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(last_local_at_callee wrapper u false(strlit "tx_signing_hash_mode")(mode_args k)(strlit "out")hp hash_body
mode_parameters(strlit "out")signing_mode_body One Cw H eq_refl ltac:(vm_compute;reflexivity) ltac:(discriminate) W)
as(mode & R & O & Cm).
destruct(trace_local_sound _ _ _ _ _ _ _ nonhash_recovery_closed (eq_refl:sponge_entry_mark hash_body=true) _ _ Cm Hash O R)as(q & call & Mark & Where & Go & V).
apply signing_hash_selected in Mark;subst q.
destruct(last_local_at_callee call u true(strlit "keccak256")hash_args(strlit "out")hp hash_body
[(strlit "p",One);(strlit "n",One)](strlit "out")hash_body One(path_code _ _ Cm _ _ Where) V eq_refl
ltac:(vm_compute;reflexivity) ltac:(discriminate) Go)as(entry & E & Dst & Ce).
rewrite(sponge_same_entry entry u Ce E);exact Dst.
Qed.
End Qz1808.

Module Qz1809.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz196.
Import Qz17fd Qz1800 Qz17ff Qz1801 Qz60f Qz62f Qz46 Qz1a3 Qz3ff.
Import Qz1802 Qz248 Qz4da Qzfd7 Qz2f5 ProtectedGlobal.
Import Qz1808 Qz1805 Qz1803 Qz19d Qz634 Qz5f9 Qz5db Qz5d9 Qz5da Qz2f4.
Definition public_buffer_mark(p:prog 64):=match p with DecCall _ _ f [] (DecCall k _ g _ _)=>
bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(excluded_entry public_buffer_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.






Import Qz7 Qz162 Qz4b.

Theorem initialized_signing_buffer_at_word {F}(start s pk:state 64 F)hp a:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start sender_body s ->
heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n a ->
reached sender_recovery_call s public_key_routine pk ->recovery_hash_regions pk a.
Proof.
intros Map Base Seen Heap (Below & Limit) Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(reached_trans _ _ _ _ _ _ Public At)as Here.
destruct(sender_hash_arguments s u Code Here)as(dst & n & Dst & Len).
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(observed_output_floor public_buffer_mark sender_recovery_call s pk public_key_routine (w2n a+8)
public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf & Buf & Gap & Fit).
pose proof(path_code _ _ Code _ _ Public)as Cp.
destruct(signing_buffer_origin pk u buf Cp Buf Fit At)as(entry & From & To & Out & Size).
pose proof(signing_hash_uses_buffer entry u buf (path_code _ _ Cp _ _ From)Out To)as Same.
unfold has_word in Dst,Same;rewrite Dst in Same;injection Same as <-.
assert(Layout:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier).
{ destruct(recover_route _ _ _ _ start s recovery_sender_route (proj1 Map)Seen)
as(alloc & Visit & p & ready & [= <-] & Edge & _ & <-).
eapply(sender_descendant_sponge start alloc u hash_body Map Base Visit);eapply reached_trans;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists sponge_state_address,sponge_pad_address,sponge_frontier,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(heap_next dst(n2w 32)));lia.
Qed.
End Qz1809.

Module Qz180a.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Theorem reached_allocated_slot {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F) low:
let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in
unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->
branch_slot_route key ds tail=true ->alloc_mark site=true ->
forallb(excluded_entry alloc_mark Qz5da.writer_family)(functions guestAst)=true ->
output_tail_floor_check root=true ->size<dimword 64 ->code start=guest_table ->
reached Qz1d.entry_call start root initial ->pointer_property(above_floor low)initial ->reached root initial goal last ->
exists b,has_word last key b /\low<=w2n b /\w2n b+size<=w2n heap_limit.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(recover_relative_route _ _ _ _ _ _ _ _ U Safe C Begin At)as(s & Seen & q & u & D & E & Tail).
change(Some tail=Some q)in D;injection D as <-.
pose proof(path_code _ _ C _ _ Begin)as Ci;pose proof(path_code _ _ Ci _ _ Seen)as Cs.
destruct(observed_output_floor alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b & Hp & Low & High).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc & ls & rt & val & t & (vs & Args & Look & _) & Run & En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
rewrite Cs in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(w & V & Arg & ->);injection V as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t (n2w size) val Cs Arg Run)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold has_word;rewrite(branch_lexical_slot _ _ _ _ _ _ _ (proj2 U) Slot (child_code _ _ _ _ Cs E) Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qz180a.

Module Qz180b.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition point_key(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition point_input(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition point_target(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition point_root(k:point_use):=match k with normalize_sum=>function_body guestFn_ec_mul2|_=>curve_recovery end.
Definition point_alloc_tail k:=match find_binding(point_key k)(point_root k) with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition point_use_mark k(p:prog 64):=match p with
|panLang.Call _ f(Var Local x::_ )|DecCall _ _ f(Var Local x::_) _=>bool_decide(f=point_target k /\x=point_key k)|_=>false end.
Definition point_alloc_mark k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=point_key k)|_=>false end.
Definition point_use_route k:=List.hd [](lexical_paths(point_use_mark k)(point_alloc_tail k)).
Definition point_use_site k:=lexical_at(point_use_route k)(point_alloc_tail k).
Example point_use_routes k:
unique_route(binding_tail::point_use_route k)(point_use_mark k)(DecCall(point_key k) One(strlit "alloc")[Const(n2w 96)](point_alloc_tail k))(point_use_site k) /\
route_root_checks(binding_tail::point_use_route k)(point_use_mark k)sender_recovery_call=true /\
branch_slot_route(point_key k)(point_use_route k)(point_alloc_tail k)=true /\
forallb(excluded_entry(point_alloc_mark k)Qz5da.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_point_pointer {F} k(start s u:state 64 F) low:code start=guest_table ->
reached Qz1d.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(point_use_site k)u ->exists b,has_word u(point_key k)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(reached_allocated_slot sender_recovery_call (point_use_route k)(point_use_mark k)(point_alloc_mark k)(point_key k)
96(point_alloc_tail k)(point_use_site k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
End Qz180b.

Module Qz180c.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180b.
Import list.
Lemma later_parameters_frame (names:list varname)(args:list(panSem.v 64)) tab k:
forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab |++ ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros [|v vs] tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab |+ (x,v)) |++ ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma forwarded_first_word {F}(s:state 64 F) f arg rest k (b:word64) ps sh body rt pc ls r:
code s=guest_table ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->
FLOOKUP guest_table f=Some((k,sh)::ps,(body,rt)) ->Qz7e.entry_call s f(arg::rest)pc ls r ->
has_word(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D (vs & A & L & _);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate].
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L)as(_ & ->);unfold has_word.
change(FLOOKUP((FEMPTY |+ (k,ValWord b)) |++ ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite later_parameters_frame by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition point_body wide:=if wide:bool then function_body guestFn_ec_mul2 else function_body guestFn_ec_to_affine.
Definition point_formal wide:=strlit(if wide:bool then "out" else "pt").
Definition point_name wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition point_header wide(p:prog 64):=if wide:bool then match p with
|Seq(panLang.Call _ f [Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end
else match p with Dec k _(panLang.Load _ (Op asm.Add[Var Local n;Const w]))(DecCall d _ g _ (Seq _ (DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64 /\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition point_decl_mark wide(p:prog 64):=point_header wide p.
Definition calls_point wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=point_name wide)|_=>false end.
Example point_body_origins wide:
forallb(declaration_origin(point_decl_mark wide)(fun f=>bool_decide(f=point_name wide)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent(point_decl_mark wide)(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_sites(calls_point wide)sender_recovery_call=(if wide then [point_use_site multiply_out] else [point_use_site normalize_sum;point_use_site normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]);
(strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma entered_point_pointer {F} k(s:state 64 F)args ls rt b:
code s=guest_table ->has_word s(point_key k)b ->calls_here(point_use_site k)(point_target k)args ->
Qz7e.entry_call s(point_target k)args(point_body(match k with multiply_out=>true|_=>false end))ls rt ->
has_word(set_locals ls(dec_clock s))(point_input k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_ <-].
- eapply(forwarded_first_word s (strlit "ec_mul2")(Var Local(strlit "pq")) _ _ _ multiparameters One (function_body guestFn_ec_mul2) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(forwarded_first_word s (strlit "ec_to_affine")(Var Local(strlit "pq")) _ _ _ [] One (function_body guestFn_ec_to_affine) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(forwarded_first_word s (strlit "ec_to_affine")(Var Local(strlit "sum")) _ _ _ [] One (function_body guestFn_ec_to_affine) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem point_entry_region {F}wide(start s u:state 64 F)low:code start=guest_table ->
reached Qz1d.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(point_body wide)u ->
exists b,has_word u(point_formal wide)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D & Parents & Sites).
destruct(reached_incoming(point_decl_mark wide)(fun _=>false)(fun f=>bool_decide(f=point_name wide))D Parents sender_recovery_call s u (point_body wide) Cs
ltac:(destruct wide;reflexivity) ltac:(destruct wide;reflexivity) At ltac:(destruct wide;vm_compute;reflexivity))
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:calls_point wide p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[calls_point];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _ (point_use_site ?k) _=>
destruct(reached_point_pointer k start s st low C Root Floor Site)as(b & Hb & L & H);
exists b;split;[exact(entered_point_pointer k st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto]end.
Qed.
End Qz180c.

Module Qz180d.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Definition decompress_call:=match find_binding(strlit "okr")curve_recovery with Some b=>b|None=>Skip end.
Definition decompress_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition pr_alloc_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition decompressor_entry(p:prog 64):=match p with Dec k _ (Var Local x) _=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition decompress_name(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:
unique_route[binding_tail]decompress_mark(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]decompress_call)decompress_call /\
forallb(excluded_entry pr_alloc_mark Qz5da.writer_family)(functions guestAst)=true /\
forallb(declaration_origin decompressor_entry decompress_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent decompressor_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_sites decompress_mark sender_recovery_call=[decompress_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition decompress_caller(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>decompress_name f|_=>false end.
Example all_decompress_callers:guest_sites decompress_caller sender_recovery_call=[decompress_call].
Proof. vm_compute;reflexivity. Qed.
Lemma decompressor_out {F}(s:state 64 F) args ls rt b:
code s=guest_table ->has_word s(strlit "pr")b ->calls_here decompress_call(strlit "secp256k1_decompress_r")args ->
Qz7e.entry_call s(strlit "secp256k1_decompress_r")args(function_body guestFn_secp256k1_decompress_r)ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call (vs & Args & Look & _).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_ <-];cbn[OPT_MMAP eval]in Args;unfold has_word in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(function_body guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(point_dispatch _ _ _ _ D _ _ _ _ Look)as(_ & ->);reflexivity.
Qed.
Theorem reached_decompression_output {F}(start s u:state 64 F) low:code start=guest_table ->
reached Qz1d.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(function_body guestFn_secp256k1_decompress_r)u ->
exists b,has_word u(strlit "out")b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U & Written & Decl & Parents & _).
destruct(reached_incoming decompressor_entry(fun _=>false)decompress_name Decl Parents sender_recovery_call s u (function_body guestFn_secp256k1_decompress_r) Cs eq_refl eq_refl At eq_refl)
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:decompress_caller p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(reached_allocated_slot sender_recovery_call [] decompress_mark pr_alloc_mark (strlit "pr") 96 decompress_call decompress_call
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity) eq_refl C Root Floor Site)as(b & Hb & L & H).
exists b;split;[exact(decompressor_out st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto].
Qed.
End Qz180d.

Module Qz180e.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qzfd7 Qz162 ProtectedGlobal Qz99b.
Import Qz16d7 Qz16d0 Qz16c9 Qz17ff Qz1801 Qz16c6 Qz3ff Qz46 Qz5f7 Qz659.
Import Qz180d Qz180c Qz1015 Qz16c8 Qz16c7 Qz634 Qz5db Qz5d9 Qz1802 Qz5da Qz2f4.
Example multiplication_entry_observed:forallb(excluded_entry(point_decl_mark true)Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz180e.

Module Qz180f.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6 Qz1015.
Inductive emission_link:=sender_key|public_curve|emit_x|emit_y.
Definition link_owner k:=match k with sender_key=>recovery_routine|public_curve=>public_key_routine|_=>curve_recovery end.
Definition link_scope k:=match k with sender_key=>match find_binding(strlit "pk")recovery_routine with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>link_owner k end.
Definition source_slot k:=strlit(match k with sender_key=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition link_func k:=strlit(match k with sender_key=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition link_mark k(p:prog 64):=match k,p with
|sender_key,panLang.Call _ f [Var Local tx;Var Local cid;_]=>bool_decide(f=link_func k /\tx=strlit "tx" /\cid=strlit "chain_id")
|public_curve,DecCall _ _ f [_;_;_;_;Var Local o] _=>bool_decide(f=link_func k /\o=strlit "out64")
|emit_x,panLang.Call _ f [Var Local x;_]|emit_y,panLang.Call _ f [Var Local x;_]=>bool_decide(f=link_func k /\x=strlit(match k with emit_y=>"qy"|_=>"qx" end))
|_,_=>false end.
Definition link_route k:=List.hd [](lexical_paths(link_mark k)(link_scope k)).
Definition link_site k:=lexical_at(link_route k)(link_scope k).
Definition pk_alloc_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:
unique_route(binding_tail::link_route sender_key)(link_mark sender_key)
(DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](link_scope sender_key))(link_site sender_key) /\
route_root_checks(binding_tail::link_route sender_key)(link_mark sender_key)sender_recovery_call=true /\
branch_slot_route(strlit "pk")(link_route sender_key)(link_scope sender_key)=true /\
forallb(excluded_entry pk_alloc_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:
unique_route(link_route k)(link_mark k)(link_scope k)(link_site k) /\
route_root_checks(link_route k)(link_mark k)sender_recovery_call=true /\branch_slot_route(source_slot k)(link_route k)(link_scope k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem key_buffer_at_call {F}(start s t:state 64 F)low:code start=guest_table ->
reached Qz1d.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(link_site sender_key)t ->exists b,has_word t(strlit "pk")b /\low<=w2n b /\w2n b+72<=w2n heap_limit.
Proof.
intros C R H P;destruct key_buffer_routes as(U & S & K & Cl).
exact(reached_allocated_slot sender_recovery_call _ _ _ (strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity) eq_refl C R H P).
Qed.
Theorem link_preserves_output {F} k(start s t:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start sender_recovery_call s ->reached sender_recovery_call s(link_site k)t ->
exists en,reached sender_recovery_call s(link_scope k)en /\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U & Safe & Slot).
destruct(recover_relative_route _ _ _ _ _ _ _ _ U Safe C R P)as(en & From & Way);exists en;split;[exact From|].
exact(branch_lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ (path_code _ _ C _ _ R) _ _ From) Way).
Qed.
End Qz180f.

Module Qz1810.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz7e Qz1d Qz3 Qz5 Qz1 Qzcb0 Qz1807.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import list.
Lemma evaluated_last_expression {F}(s:state 64 F) args e (w:word64) vs:
eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn [app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as <-;exists [];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma passed_last_expression {F}(s:state 64 F) f args e (b:word64) ps k body rt pc ls sh:
code s=guest_table ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->
FLOOKUP guest_table f=Some(ps++[(k,One)],(body,rt)) ->Qz7e.entry_call s f(args++[e])pc ls sh ->
has_word(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D (vs & A & Look & _);destruct(evaluated_last_expression s args e b vs V A)as(us & -> & N).
rewrite C in Look;destruct(point_dispatch _ _ _ _ D _ _ _ _ Look)as(_ & ->);apply last_parameter_lookup;lia.
Qed.
End Qz1810.

Module Qz1811.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Definition link_arguments k:=match link_site k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[] end.
Definition link_args k:=List.removelast(link_arguments k).
Definition link_offset k:=match k with sender_key=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with sender_key|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(link_offset k))]|_=>Var Local(source_slot k)end.
Definition link_word k(b:word64):=match k with sender_key|emit_y=>(b+n2w(link_offset k))%w|_=>b end.
Definition link_result k:=match k with sender_key=>public_key_routine|public_curve=>curve_recovery|_=>be32_emitter end.
Definition link_param k:=strlit(match k with sender_key=>"out64"|_=>"out" end).
Definition prior_params k:=let word4:=Comb[One;One;One;One]in match k with sender_key=>[(strlit "tx",One);(strlit "chain_id",One)]
|public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)]
|_=>[(strlit "a",word4)]end.
Example link_dispatch k:
link_arguments k=link_args k++[link_value k] /\List.length(prior_params k)=List.length(link_args k) /\
FLOOKUP guest_table(link_func k)=Some(prior_params k++[(link_param k,One)],(link_result k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma forwarded_output {F} k(s:state 64 F) args ls rt b:code s=guest_table ->has_word s(source_slot k)b ->
calls_here(link_site k)(link_func k)args ->Qz7e.entry_call s(link_func k)args(link_result k)ls rt ->
has_word(set_locals ls(dec_clock s))(link_param k)(link_word k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A & L & Fn).
assert(Args:link_arguments k=args)by(destruct k;exact(proj2 Call)).
rewrite <-Args,A in Ent;refine(passed_last_expression s (link_func k)(link_args k)(link_value k) _ (prior_params k) _ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value link_word link_offset eval OPT_MMAP];unfold has_word in H;rewrite H;reflexivity.
Qed.
End Qz1811.

Module Qz1812.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1811 Qz1015.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition first_link stage:=match stage with public_stage=>sender_key|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition stage_root stage:=match stage with emitter_stage=>curve_recovery|_=>sender_recovery_call end.
Definition stage_links stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[first_link stage]end.
Definition stage_entry stage (p:prog 64):=match stage,p with
|public_stage,DecCall _ _ f [] (DecCall k _ g _ (DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters")
|curve_stage,DecCall k _ f _ (Seq _ (DecCall d _ g [_;panLang.RStruct(Const w::_)] _))=>bool_decide(w=n2w 13822214165235122497 /\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt")
|emitter_stage,Seq(If _ (DecCall k _ f [RField i(Var Local x)] _) _) _=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3 /\x=strlit "a")
|_,_=>false end.
Definition stage_callees stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
(match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition invalid_link stage(p:prog 64):=match p with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=link_func(first_link stage))&&negb(existsb(fun k=>link_mark k p)(stage_links stage))
|_=>false end.
Example stage_origins stage:let entry:=stage_entry stage in let name:=link_func(first_link stage)in
forallb(declaration_origin entry(fun f=>bool_decide(f=name)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry(invalid_link stage)(stage_callees stage))(functions guestAst)=true /\
excludes_site(invalid_link stage)(stage_callees stage)(stage_root stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:guest_sites(link_mark k)Qz1d.entry_call=[link_site k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem reached_link {F} stage(start r u:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(stage_root stage)r ->
reached(stage_root stage)r(link_result(first_link stage))u ->
exists k t args ls rt,List.In k(stage_links stage) /\reached(stage_root stage)r(link_site k)t /\
calls_here(link_site k)(link_func k)args /\Qz7e.entry_call t(link_func k)args(link_result k)ls rt /\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(path_code _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D & Parents & Closed & Safe).
destruct(reached_incoming(stage_entry stage)(fun _=>false)(fun f=>bool_decide(f=link_func(first_link stage)))D Parents
(stage_root stage) r u (link_result(first_link stage)) Cr ltac:(destruct stage;reflexivity) ltac:(destruct stage;reflexivity)
R ltac:(destruct stage;reflexivity))as(p & t & At & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(excluded_reach _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>link_mark k p)(stage_links stage)=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[invalid_link]in Good;
assert(E:bool_decide(link_func(first_link stage)=link_func(first_link stage))=true)by(apply bool_decide_spec;reflexivity);
rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k & K & Tag).
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Root At) Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[stage_links first_link]in K;repeat destruct K as[<-|K];auto;contradiction.
Qed.
End Qz1812.

Module Qz1813.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10f1 Qz4be Qz16d2 Qz634 Qz5d9 Qz5db Qz5f9 Qz5da Qz17 Qz1d.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz31f Qz46b Qz1a3 Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812 Qz46.
Definition buffer_region {F}(s:state 64 F) key low size:=exists b,has_word s key b /\low<=w2n b /\w2n b+size<=w2n heap_limit.
Lemma recovered_public_buffer {F}(start s u:state 64 F)low:code start=guest_table ->
reached Qz1d.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s public_key_routine u ->buffer_region u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(reached_link public_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(key_buffer_at_call start s st low C Root Floor Site)as(b & Hb & Lo & Hi).
pose proof(forwarded_output sender_key st args ls rt b (path_code _ _ (path_code _ _ C _ _ Root) _ _ Site) Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
Lemma recovered_curve_buffer {F}(start s u:state 64 F)low:code start=guest_table ->
reached Qz1d.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s curve_recovery u ->buffer_region u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(reached_link curve_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(link_preserves_output public_curve start s st C Root Site)as(pk & P & Same).
destruct(recovered_public_buffer start s pk low C Root Floor P)as(b & Hb & Lo & Hi).
assert(H:has_word st(source_slot public_curve)b)by(unfold has_word;rewrite Same;exact Hb).
exists b;split;[exact(forwarded_output public_curve st args ls rt b (path_code _ _ (path_code _ _ C _ _ Root) _ _ Site) H Call Ent)|auto].
Qed.
Theorem emitted_curve_buffer {F}(start s en u:state 64 F)low:code start=guest_table ->
reached Qz1d.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s curve_recovery en ->reached curve_recovery en be32_emitter u ->buffer_region u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
destruct(reached_link emitter_stage start en u C Full At)as(k & st & args & ls & rt & K & Site & Call & Ent & ->).
pose proof(reached_trans _ _ _ _ _ _ Curve Site)as Caller;destruct(link_preserves_output k start s st C Root Caller)as(orig & O & Same).
destruct K as[<-|[<-|[]]];destruct(recovered_curve_buffer start s orig low C Root Floor O)as(b & Hb & Lo & Hi).
all:assert(H:has_word st(strlit "out")b)by(unfold has_word;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(forwarded_output emit_x st args ls rt b (path_code _ _ (path_code _ _ C _ _ Full) _ _ Site) H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(forwarded_output emit_y st args ls rt b (path_code _ _ (path_code _ _ C _ _ Full) _ _ Site) H Call Ent)|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
End Qz1813.

Module Qz1814.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz3 Qz1 Qz180c Qz16c9 Qz180d Qz5ea Qz16c8 Qz5db Qz5d9 Qz180e Qz17 Qz5f7 Qz16c7 Qz5f9 Qz2ff Qz17ff Qz19d Qz7e Qz16d7 Qz1813 Qz3ff Qz1015 Qz1a3 Qz16d0 Qz1801 Qz1802 Qz1d Qz634 Qz162 Qz1012 Qz4b.

Open Scope N_scope.

Theorem recovery_curve_at_older_word {F}(start s pk:state 64 F)hp a ws:
mapped start ->reached Qz1d.entry_call start sender_body s ->
heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws)) ->
reached sender_recovery_call s public_key_routine pk ->recovery_curve_regions pk a.
Proof.
intros Map Seen Heap (Below & Limit) Workspace Stable Public en t rv At Run.
assert(Call:reached Qz1d.entry_call start sender_recovery_call s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(path_code _ _ (proj1 Map) _ _ Call)as Code.
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(reached_trans _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s curve_recovery en).
{ rewrite sender_call_layout;eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(reached_trans _ _ _ _ _ _ Seen From)as Full.
apply(curve_recovery_from_product en t a rv (path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look (function_body guestFn_fn_mul).
exact(reached_scalar_product_word start v z ws a res Map
(reached_trans _ _ _ _ _ _ Full Site)(Stable _ _ (reached_trans _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt heap_limit)as Fit.
split;[|split;[|split]];intros e E.
+ destruct(reached_decompression_output start s e (w2n a+8)(proj1 Map)Call Floor
(reached_trans _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ pose proof(reached_trans _ _ _ _ _ _ Curve E)as Path.
destruct(point_entry_region true start s e (w2n a+8)(proj1 Map)Call Floor Path)
as(dst & Out & Low & High).
destruct(observed_output_floor (point_decl_mark true) sender_recovery_call s e mul2 (w2n a+8)
multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))
as(cap & Ptr & Gap & Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+ destruct(point_entry_region false start s e (w2n a+8)(proj1 Map)Call Floor
(reached_trans _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ destruct(emitted_curve_buffer start s en e (w2n a+8)(proj1 Map)Call Floor Curve E)
as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qz1814.

Module Qz1815.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1 Qz5ea Qz436 Qz1809 Qz400 Qz17 Qz2ff Qz60f Qz17ff Qz7e Qz3ff Qz1814 Qz1a3 Qz17fd Qz1801 Qz1802 Qz1800 Qz1d Qz162 Qz1012 Qz4b.

Open Scope N_scope.

Theorem returning_initialized_sender_keeps_older_word {F}(start s t:state 64 F)lower hp sender a ws:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start sender_body s ->
evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
has_word s(strlit "sender")sender ->heap_ptr_at s hp ->
w2n sender+20<=w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws)) ->
heap_ptr_at t hp /\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap (Room & Limit) Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(returning_sender_call_frames s t sender(proj1 Ms)Sender Run)
as(en & last & rv & tx & cid & At & Body & Tx & Id & Out & EnterG & EnterM & ExitM & ExitG).
pose proof(sender_body_sponge start s Map Base Seen)as Layout.
assert(EnLayout:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout in *;rewrite EnterG;exact Layout. }
assert(EnHeap:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n heap_limit)by lia.
assert(Regions:forall pk,reached recovery_routine en public_key_routine pk ->
recovery_encoder_regions pk a /\recovery_hash_regions pk a /\recovery_curve_regions pk a).
{ intros pk Visit.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Public.
split.
+ exact(reached_sender_encoder_regions_at_word start s t pk lower hp a Map Base Releases Saved Seen
Run Time Heap (proj1 Older)Limit Public).
+ split.
* exact(initialized_signing_buffer_at_word start s pk hp a Map Base Seen Heap Older Above Public).
* exact(recovery_curve_at_older_word start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(sender_recovery_word en last tx cid hp sender _ _ _ a rv
(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below
(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast & Cell).
split.
- unfold heap_ptr_at;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End Qz1815.

Module Qz1816.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz2f5 Qz1 Qz5ea Qz46b Qz99a Qzca8 Qz99b Qz17 Qz2ff Qz9e5 Qz19d Qz7e Qz16ce Qz1a3 Qz5 Qz1d Qz1012.

Open Scope N_scope.

Local Example sender_after_state_init:
forallb(cut_entry tail_marker recovery_prefix_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker recovery_prefix_mark safe_before_init Qz1d.entry_call=true /\
before_cut tail_marker recovery_prefix_mark safe_before_init sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_sender_workspace_before_block input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1d.entry_call start sender_body s ->
exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs /\
forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed & Scan & Target).
destruct(reached_cut _ _ _ Closed _ _ _ _ Code Scan Target At)as(q & st & Marker & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(bs & ws & Block & Workspace & Floor).
pose proof(path_code _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Ct
(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st p v Ct
eq_refl (reached_trans _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End Qz1816.

Module Qz1817.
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

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1551 Qz1550 Qz9f7.
Lemma scan_catalog_above_block_parts {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
catalog_directory en hp directory segments records zones ->
catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones ->
separated_builder_index en bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_address_floor directory records zones floor ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
catalog_directory last top directory segments records zones /\
catalog_table_snapshot last top bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index last bs pl rows n bo arr tx log builder buf segments records zones /\
forall b len,directory_read_piece en hp directory segments records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor
Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0 & _ & _ & H & _ & _ & BsTx & TxEnd & _).
unfold heap_ptr_at in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,directory_read_piece en hp directory segments records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a [Lo Hi].
pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece).
pose proof(directory_piece_bounds en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(catalog_directory_piece_frame en last hp top directory segments segments records zones Dir M Dom Byte Top
(proj1 Span)(or_introl eq_refl) (Names _ (or_intror(or_intror(or_introl eq_refl)))) Pieces).
- split.
+ refine(proj1(catalog_snapshot_after_growth en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
* split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
* split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
* intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Seg)as(Lo & End).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold contained_word in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base & _);unfold sourceBase in Base;lia.
+ split.
* exact(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp top buf segments records zones
Group (proj1 Dir) Top A Span (Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl)))
Dom Byte Keep (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ix).
* exact Pieces.
Qed.

Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions) Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & _).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj (N.le_trans _ _ _ Bound (proj1 Span)) Regions))))).
Qed.

Lemma bounded_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs<=w2n arr+128 ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_catalog_before last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix h os fs (proj1 Dir) Block Tx Full)as(index & Global & _ & Low & Ready & _).
apply(catalog_reads_before_frame en last h top directory seg seg rec zones ceiling index
Dir Reads Pieces Global (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last h top _ _ _ (table_lanes index) _ Content (proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg [Lo End];pose proof(instance_span en h index b len (conj Base(conj Width(conj Wide Content))) Seg).
apply Keep;lia.
Qed.
End Qz1817.

Module Qz1818.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz5 Qz441 Qz43c Qz62f Qz5f Qz60f Qz1d Qz7e Qz17 Qz19d Qz2f4 Qz5ef Qz5f2 Qz434 Qz869 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table.
Import Qz1012.
Definition sender_alloc_mark(p:prog 64):=match p with
|DecCall k One f [Const w] _=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24)
|_=>false end.
Local Example sender_alloc_closed:
forallb(excluded_entry sender_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry sender_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem sender_allocation_heap {F}(start alloc:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start sender_allocation alloc ->
lower<=clock alloc ->heap_ptr_at alloc hp ->aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C & I).
assert(A:guest_arenas alloc).
{ refine(paired_source_arena sender_alloc_mark start alloc sender_allocation lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.
End Qz1818.

Module Qz1819.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz2a5 ProtectedGlobal Qz5ea Qz437 Qz1817 Qz13e7 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Definition sender_regions (extra:word 64->N->Prop) (key:word 64) b len :=
extra b len \/(b=key /\ len=24).
Lemma allocated_sender_query extra key:
aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(sender_regions extra key)key.
Proof.
intros Al Fit;split;[lia|intros a (j & J & ->);exists key,24;split;[right;auto|]].
unfold contained_word;rewrite(query_cell_address key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:
globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)sender_recovery_call=true /\
globals_check(builder_index_name false)(preserves_key(builder_index_name false)24)sender_recovery_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example sender_globals:
globals_check(strlit "bs")(preserves_key(strlit "bs")24)sender_recovery_call=true /\
globals_check(strlit "ts")(preserves_key(strlit "ts")24)sender_recovery_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start sender_body s ->evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
reached Qz1d.entry_call start sender_allocation alloc ->
heap_ptr_at alloc key ->heap_ptr_at s hp ->has_word s(strlit "sender")key ->
aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n heap_limit ->
memory s=memory alloc ->globals s=globals alloc |+ (strlit "heap_ptr",ValWord hp) ->
forall bs pl rows n bo arr tx log buf extra,w2n sponge_frontier<=w2n bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc ->
query_owned(sender_regions extra key)key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf (sender_regions extra key) t /\
w2n bs+80<=w2n key /\
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\
forall cell directory floor,w2n bs<=floor ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead (Space & Limit) Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group & _).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsTx & TxKey & Bs & Ts & _).
unfold heap_ptr_at in Ptr;rewrite Hkey in Ptr;injection Ptr as <-.
destruct(initialized_sender_workspace_before_block input ctxt s0 k s D At)as(bs' & ws & Name & Low & Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->heap_ptr_at t hp /\memory t a=memory alloc a).
{ intros a L E;destruct(returning_initialized_sender_keeps_older_word start s t lower hp key a ws
M Base U P At Run Cut Sender Hptr ltac:(lia) ltac:(lia) E ltac:(lia) Stable)as(End & W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qzdf8.reached_byte_order _ _ _ _ At);symmetry;exact(Qzdf8.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name [<-|[<-|[<-|[<-|[]]]]];
first [rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj1 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj2 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj1 sender_directory_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj2 sender_directory_globals)s t None(proj1 Ms)Run)];
rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)).
{ refine(active_table_frame alloc t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) key hp Group Hkey End Ahead
ltac:(lia) _ _ Dom Be (fun a L E=>proj2(Keep a L E))).
- exact(Names _ (or_introl eq_refl)).
- exact(Names _ (or_intror(or_introl eq_refl))). }
split;[exact(allocated_sender_query extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(ordinary_mark_layout_extend alloc t bs pl rows n bo arr tx log buf extra (sender_regions extra key) key hp
Layout Active Hkey End ltac:(lia) Dom Be (fun a L E=>proj2(Keep a L E)) _).
intros b len [Old|[-> ->]];[now left|right;change(w2n sponge_frontier)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp
(path_mapped _ _ _ _ M Before) Group Scan Below Hkey End Ahead ltac:(lia) Dom Be (fun a L E=>proj2(Keep a L E)) Names).
Qed.
End Qz1819.

Module Qz181a.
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

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz191 Qz2c8 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qzfe5.
Import Qzfe7 Qz172.
Import Qz1092.
Import Qz1093 Qz1565 Qz248 Qz19b Qzbe8 Qz34f Qz320 Qzb19 Qz1091 Qz5f2 Qz196 Qzfe2 Qz2f4.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import Qz17f6 Qz3ad Qzbe7.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma seq_prefix_step a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma binding_prefix_step k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->
mark(DecCall k sh f args b)=false ->
exists pc ls rt v mid,Qz7e.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh /\
caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma marked_sequence_stop a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b /\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End Qz181a.

Module Qz181b.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7e Qz191 Qz4bf Qz46c Qz2f4 Qz5 Qz3 Qz391 Qz431.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End Qz181b.

Module Qz181c.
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

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qz1091 Qz1092 Qz196.
Import Qz1093 Qz1098 Qz1094 Qz99b Qz46b Qz4da Qz2fc Qz4bf Qz181b.
Definition indexed_payload high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:
forallb(excluded_entry transaction_route_mark outside_transaction_entry)(functions guestAst)=true /\
checked_binding_spine transaction_route_mark outside_transaction_entry tx_body=true /\
incoming_slot transaction_route_mark(strlit "index")tx_body=true /\
forall high,incoming_slot(payload_parent(indexed_payload high))(strlit "index")receipt_prefix=true.
Proof. repeat split;try (vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma reached_receipt_index {F} high (s u:state 64 F):
code s=guest_table ->reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=indexed_payload high).
assert(K:payload_mark k(Store(receipt_field_address high)(receipt_field_source high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin & Closed & Check & _).
destruct(receipt_parent _ _ _ _ _ Origin C At K)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(incoming_slot_sound _ _ _ _ _ _ Way (proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End Qz181c.

Module Qz181d.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4 Qz46c.
Import Qz10dd Qz46b.
Import Qz112d Qz1d Qzce4 Qzcdb Qz99b.
Import Qz10de.
Import Qz10c0 Qzc7e.
Example receipt_allocation_unique_check:
forallb(excluded_entry receipt_alloc_mark outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated receipt_alloc_mark outside_beacon p)) Qz1d.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem unique_receipt_allocation {F}(start s t:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start receipt_alloc s ->reached Qz1d.entry_call start receipt_alloc t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed & Static).
exact(unique_marked_state _ _ Closed Qz1d.entry_call start receipt_alloc s t C Static eq_refl A B).
Qed.
End Qz181d.

Module Qz181e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4bf.
Import Qz63 Qz162 Qz181c Qz1098 Qz1094 Qz1093 Qz4da Qz31f Qz181b Qz2fc Qz46b Qz99b Qzc7e Qzc80 Qzfe2 Qzfe7 Qz19b Qzfe3 Qz516 Qz159 Qz1a3.
Import extra.
Import Qz17f6 Qz5f2 Qz181d Qzbe8 Qzbe7 Qzbe9 Qz16cc.
Definition encoded_parent_route(high:bool):=
[seq_second;seq_second;binding_tail]++(if high then [seq_second] else []).
Definition encoded_parent_node(high:bool):=if high then Seq(descriptor_write true)descriptor_tail else after_transaction_encoding.
Example encoded_parent_checks:forall high,
sole_parent(encoded_store_mark high)(encoded_parent_node high) /\
unique_route(encoded_parent_route high)(path_mark [seq_first](encoded_store_mark high))tx_body(encoded_parent_node high) /\
slot_route(strlit "index")(encoded_parent_route high)tx_body=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.

Theorem descriptor_store_ordinal {F} high(start u pub:state 64 F)count:
mapped start ->reached Qz1d.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
reached Qz1d.entry_call start(descriptor_write high)u ->
exists j,has_word u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent & Route & Slot).
assert(On:encoded_store_mark high(descriptor_write high)=true)by(destruct high;reflexivity).
destruct(recover_sole_parent _ _ _ _ _ Parent (proj1 M) At On)as(x & Seen & Edge).
destruct(recover_route _ _ _ _ start x Route (proj1 M) Seen)as(en & Entry & Path).
pose proof(lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(reached_transaction_history start en M Entry)as(init & head & j & ls & rv & last & Visit & Past & Guard & Id & Cap & Rest).
destruct(count_publication_origin start init M Visit)as(pub2 & Pub2 & _ & Same).
pose proof(unique_receipt_allocation start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold has_word;rewrite Keep;exact Id|].
apply(active_prefix_ordinal start init head j count M Visit Past);[unfold has_word;rewrite Same;exact Count|exact Guard].
Qed.
End Qz181e.

Module Qz181f.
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

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz191 Qz2c8 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qzfe5.
Import Qzfe7 Qz172.
Import Qz1092.
Import Qz1093 Qz1565 Qz248 Qz19b Qzbe8 Qz34f Qz320 Qzb19 Qz1091 Qz5f2 Qz196 Qzfe2 Qz2f4.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import Qz17f6 Qz3ad.
Import Qz181a Qz181e Qz5f Qz10e1 Qzbe9 Qz65 Qz17f7 Qzbe5 Qz1a3 Qzbe7 Qz16cc.
Lemma balance_index_frame {F}(m enc:state 64 F):
evaluate(set_balance_index,m)=(None,enc) ->memory enc=memory m /\
forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold set_balance_index in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as <-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End Qz181f.

Module Qz1820.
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
Import Qz191.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=
if early p then Some p else if late p then None else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma first_before_marked p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn [first_before];rewrite H;reflexivity. Qed.
Theorem split_caller_path {F} target(last:state 64 F) p s q:
caller_path late target last p s ->first_before p=Some q ->
exists u,caller_path early q u p s /\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn [first_before];intro Found.
- rewrite(first_before_marked target H)in Found;destruct(early target)eqn:Hit.
+ injection Found as <-;eexists;split;apply at_mark;assumption.
+ discriminate Found.
- destruct(early(Dec k sh e b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_dec;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(mid & Left & Right);exists mid;split;[eapply after_dec;eassumption|exact Right].
- destruct(early(Seq a b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_seq;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_seq;eassumption|exact Right].
- destruct(early(DecCall k sh f args q0))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_bind;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_bind;eassumption|exact Right].
Qed.
End FirstCut.
Import Qz7e.
Lemma cut_binding_edge {F} mark target(u s:state 64 F) key sh f args tail:
mark(DecCall key sh f args tail)=false ->caller_path mark target u (DecCall key sh f args tail)s ->
exists pc ls rt val z,Qz7e.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let bound:=set_var key val(set_locals(locals s)z)in
child_run(DecCall key sh f args tail)s tail bound /\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End Qz1820.

Module Qz1821.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Import Qz17e4 Qzc2d Qz9f7 Qz9fd Qz1441 Qz1433 Qzd63 Qzd69 Qz6b0 Qzc30 Qz6b5 Qz14f3 Qz13e7.
Import Qz17e6 Qzd66 Qz1444 Qzefa Qz14e9.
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
Import Qz9ec.
Import Qz17f7 Qzd5e Qzc2f Qzc30 Qz1444 Qzd63.
Lemma initial_block_instances_end {F}(s:state 64 F)hp bs pl rows n bo arr dst:
sourceBase<=w2n bs ->initial_block_tables s bs ->w2n(block_key_address bs)<=w2n dst ->misses_block_instances s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start & End & Records) Bound log buf items Group Rows q In b len Seg [Lo Hi].
destruct(record_instances s bs (block_key_address bs)(block_rows++[account_index_table])(heap_next bs(n2w 80))
ltac:(lia) block_row_compatible Records)as(initial & Bind & Ordered).
assert(Eq:items=initial).
{ apply(bound_instance_list_unique s hp (block_key_address bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(ordered_instance_range s _ _ _ item Ordered Member)as(stop & _ & Max & Ready).
exact(instance_grow_floor s stop _ item Ready Max). }
subst items;destruct(ordered_instance_range s _ _ _ q Ordered In)as(stop & _ & Max & Ready).
destruct(instance_span s stop q b len Ready Seg);lia.
Qed.
End Qz1821.

Module Qz1822.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1434 Qz9fd Qzd65 Qz67e Qz665 Qz65e Qz9f7 Qz67b Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz162 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1435 Qz17f7 Qz1444 Qzc30 Qzc2d Qz6b5 Qzd63 Qz1433 Qzc2f Qz1821 Qz9ec Qz196 Qz46.
Import Parameters.
Definition receipt_region_size (bo req:word 64):=w2n req+128-w2n bo.
Definition with_receipt_region owns (bo req b:word 64)(bytes:N):Prop:=
owns b bytes \/(b=bo /\bytes=receipt_region_size bo req).
Definition receipt_separated_items (bo req:word 64)(items:list table_instance):=
forall q,List.In q items ->forall b bytes,instance_segments q b bytes ->
segment_apart bo(receipt_region_size bo req)b bytes.
Lemma extend_receipt_group {F}(s:state 64 F)hp owns items bo req:
instance_group s hp owns items ->receipt_separated_items bo req items ->
instance_group s hp (with_receipt_region owns bo req)items.
Proof.
intros(G & Peers) Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R & Apart);split;[exact R|].
intros base len b n [Old|[-> ->]] Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.





Import Qz6b0 Qzd69 Qz14f4.
Lemma ordered_receipt_gap {F}(s:state 64 F)lo hi items bo req:
ordered_instances s lo hi items ->
w2n hi<=w2n bo \/ (w2n bo<=w2n req /\w2n req+128<=w2n lo) ->
receipt_separated_items bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(ordered_instance_range s hi items lo q Ordered In)as(stop & Min & Max & Ready).
destruct(instance_span s stop q b len Ready Seg).
unfold segment_apart,receipt_region_size;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.


Lemma combine_receipt_gap bo req old fresh:
receipt_separated_items bo req old ->receipt_separated_items bo req fresh ->
receipt_separated_items bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End Qz1822.

Module Qz1823.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz15bf Qz1822 Qz1444.
Definition active_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
receipt_separated_items bo arr(old++fresh).



Import Qz17f7 Qz14f3.
End Qz1823.

Module Qz1824.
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

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
active_receipt_gap t bs pl rows n bo arr tx log builder /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Gr':instance_group t hp owns(old++fresh)).
{ apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a I Seg [Lo End];pose proof(Sep r I b len Seg).
unfold segment_apart,receipt_region_size in *;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row t tx)tx_rows fs ->instance_group t top owns(os++fs) ->old=os /\fresh=fs).
{ intros top os fs B T G;exact(record_groups_agree t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:active_block_transaction_tables t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra (_ & Size & Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold heap_ptr_at in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh (proj1 Dir) Bl Tr Gr). }
exists hp,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Dom Byte Top
(N.le_refl _)(or_introl eq_refl) ltac:(rewrite Gl;reflexivity) _).
intros b len Piece a [Lo End];pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);apply Keep;lia.
+ split.
* destruct Snap as(os & fs & B & T & G & OldSep).
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
* split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold heap_ptr_at in H;rewrite Top in H;injection H as <-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _) W eq_refl Dom Byte _).
intros b len a Seg [Lo End];pose proof(instance_segment_after_header s hp r Ready b len Seg);apply Keep;lia.
Qed.
End Qz1824.

Module Qz1825.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_transaction_encoding st ->
caller_path mark sender_allocation alloc after_transaction_encoding st ->
reached Qz1d.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->
FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->gas_cell st bo 24=Word txs ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
active_receipt_gap st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_block_transaction_tables st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor /\
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra st ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change after_transaction_encoding with(Seq(descriptor_write false)(Seq(descriptor_write true)descriptor_tail))in Path.
destruct(seq_prefix_step _ _ _ _ _ _ Path eq_refl)as(mid & First & Rest).
destruct(seq_prefix_step _ _ _ _ _ _ Rest eq_refl)as(v & Second & Tail).
assert(Root:reached Qz1d.entry_call start(descriptor_write false)st)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(descriptor_store_ordinal false start st pub count M Pub Count Root)as(j & Index & J).
destruct(proj2(reached_encoded_record start st M B At))as(bytes & len & Enc).
assert(L:w2n(slice_address txs(n2w j))=w2n txs+j*16)
by(rewrite(proj1(descriptor_offset txs j 8));apply frame_slot_offset;pose proof(w2n_lt arr);lia).
assert(H:w2n(slice_address txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))
by(rewrite(proj2(descriptor_offset txs j 8));apply frame_slot_offset;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>slice_address txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(descriptor_stores_frame st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv & Dv & Bv & Keep).
assert(AtV:reached Qz1d.entry_call start descriptor_tail v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(reached_trans _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(arithmetic_prefix_data _ _ _ _ _ Tail chain_id_prefix_read_only (proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor (path_mapped _ _ _ _ M At)
Group C Gap Bs Tx Floor (eq_trans(f_equal snd Data)Gv)
ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)
ltac:(rewrite(Qzdf8.reached_byte_order _ _ _ _ AtA),<-(Qzdf8.reached_byte_order _ _ _ _ AtV);exact Bv)
Frame)as(Ga & Ca & _ & Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Qz1825.

Module Qz1826.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Local Abbreviation body:=(transaction_after_fresh false).
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation encoder:=(function_body guestFn_encode_transaction).
Definition lookup_globals:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)lookup_globals=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP guest_table(strlit "encode_transaction")=
Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start body m ->
lower<=clock m ->caller_path mark sender_allocation alloc body m ->
exists st,caller_path mark sender_allocation alloc after_transaction_encoding st /\
reached Qz1d.entry_call start after_transaction_encoding st /\
mapped st /\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\
forall hp,heap_ptr_at m hp ->
(forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\
forall bs pl rows n bo arr tx log buf cell directory floor,
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->
active_block_transaction_tables st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra m ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq set_balance_index from_encoding)in Path.
destruct(seq_prefix_step _ _ _ _ _ _ Path eq_refl)as(enc & Index & Tail).
change from_encoding with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction")
[Var Local(strlit "tx")]after_transaction_encoding)in Tail.
destruct(cut_binding_edge mark sender_allocation alloc enc (strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")] after_transaction_encoding eq_refl Tail)as(pc & ls & rt & v & last & Enter & Run & Edge & Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(mapped_preserved _ _ _ _ Index Mm)as Me.
destruct Enter as(vs & Args & Look & Tick);rewrite(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key lookup_globals ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(full_globals_sound key _ (preserves_key_sound key 24) encoder (All key In)
(set_locals ls(dec_clock enc)) last _ (proj1 Me) Run).
apply(proj2(balance_index_frame m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(mapped_preserved _ _ _ _ Run Me)|split;[apply Names;cbn[lookup_globals List.In];tauto|]].

intros hp Hp.
destruct(ordinary_prefix_arenas start m lower M B U P At Cut)as(h & fp & sp & Ap & O).
pose proof(proj1 Ap)as H;unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
destruct(balance_index_frame m enc Index)as(Mem & Gl).
assert(Ae:arena_pointers enc hp fp sp).
{ destruct Ap as(A & Fp & Sp);unfold arena_pointers;rewrite !Gl by discriminate;auto. }
destruct(wrapper_encoding_frame (set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top & Post & Ord & Grow & Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Index)as(Di & _ & Bi & _).
pose proof Ord as(_ & Limit & _ & _ & _ & Al & _).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp (proj1 Post)
Al (conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)
ltac:(intros key In;apply Names;cbn[lookup_globals List.In]in *;tauto))as(Gt & Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(ordinary_mark_layout_older m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp (proj1 Post)
Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Qz1826.

Module Qz1827.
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
Import Qz891 Qz9e3 Qz12e3 Qz1304 Qz12f9.
Theorem beacon_witness_scratch_order input ctxt s0 k b sys lower ws bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
w2n sponge_frontier<=w2n ws /\ w2n ws+8<=w2n bs /\
exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(first & hp & owner & lo & hi & base & row & Site & _ & _ & Layout & Order).
pose proof(unique_beacon_call_state start b first (evaluate_decls_functions _ guestAst s0 D) B Site)as <-.
destruct Layout as(_ & _ & Front & Earlier & _ & W & Registered & G & _).
rewrite Ws in W;injection W as <-. rewrite Bs in G;injection G as <-.
destruct Registered as(_ & _ & _ & Scratch & _).
split;[lia|split;[exact(proj1 Order)|]].
destruct(initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & hp0 & ws0 & bs0 & bo & item & Site0 & Path & H & Limit & Bs0 & Older & Work & Cache & Rest).
destruct Work as(_ & _ & _ & nib & Nib & _).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End Qz1827.

Module Qz1828.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc6c Qzc6a Qza22 Qzc6d Qz99b Qz99a Qz99c Qz1a3 Qz7e Qz19d Qz31f Qz2f4 Qz46b Qz1d Qz9e4 Qz3e Qz52 Qz51 Qz3 Qz5 Qz1 Qz29f Qz431 Qz30c Qzdb Qz194 Qz9e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz4be Qzd40.
Import SourceSemantics.
Import Qzc69 Qz9e6 Qz9ed Qz436 Qz162 Qz4b Qzb8f Qzb52 Qzb90 Qzc6b Qz22 Qzbd0.
Import Qz46 Qz1048 Qzbf2 Qzbf3.
Theorem initialized_header_transaction_spans input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start header_binding h ->
exists hdr si pl arr n,
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n /\Qzbf2.descriptors_below_payload h arr n pl /\
w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr /\descriptor_order start hdr (pl+n2w 32)%w /\w2n sponge_frontier<=w2n si /\descriptor_order start hdr si /\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors_with_witness input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & (Size & arr & n & Arr & Num & Bound & Order & Fits & [Raw Ranges]) & Witness).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(header_binding_scan_data st h pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|split].
+ apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+ split;[unfold Qzbf2.descriptors_below_payload;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
* right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
* split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia|exact Order]].
Qed.
End Qz1828.

Module Qz1829.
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
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qz436 Qza02.
Import Qzb18.
Import Qzb35 Qzb1a.
Import Qza15 Qz60f Qz29e Qzb34 Qzb4d Qzb49 Qzb50 Qzc6f Qzc70 Qzc71 Qzc73 Qzc74 Qzb19 Qz321 Qz9ff Qz921 Qz191.
Import Qzb52 Qzb8f Qzd33 Qzd34 Qzd36 Qzd2e Qzd2f Qzd3e.
Import Qzd3f Qzbf2 Qz7fa.
Theorem returning_header_spans input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->descriptors_below_payload en arr n pl ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
descriptors_below_payload fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=tx_length_cell arr j)by(unfold tx_length_cell,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor & O).
assert(Ord:descriptor_order start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(returning_header_pair input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V (conj P (eq_ind_r (fun a=>memory en a=Word len) L Len)) ltac:(lia) ltac:(lia) Ord Prior Saved Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qz1829.

Module Qz182a.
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
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz8de Qz7ae Qz793 Qz812 Qz8f0 Qz8ef.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz8f1 Qz787 Qz770 Qze8 Qze Qz786 Qz778 Qz1a0.
Import Qz8f2 Qz78a Qz789 Qz788 Qz18b Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qzbd5 Qz7b2 Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431 Qz7b7 Qz7b6 Qz2f5 Qz2a5 Qz1b.
Import Qzbd6 Qzbd7 Qz7c8 Qz74c Qz8ef Qz805 Qz7dd Qz7c6 Qz72 Qz40a.
Local Opaque guestAst evaluate_decls.
Import Qzbd8 Qz7b5 Qz7b4 Qz7b3.
Import Qzbdb Qz400 Qz436 Qz5f.
Import Qzbe0 Qz890 Qz2f5 Qz2a0.
Import Qzbf9 Qzbf3 Qzbfa Qzbfb Qz99b Qz891 Qz798.
Import Qzc19 Qzc1d Qzc1c Qzc26 Qzc27 Qzc28 Qz9b3 Qz99a Qz9a6 Qzc16 Qzc68 Qzc14 Qzc66 Qzc3f Qz89a Qzc3e Qzc62.
Import Qzc69 Qzd30 Qzbf2 Qz1048 Qzd40 Qzc6c.
Theorem setup_transaction_spans_before_block input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail u ->
exists si pl bs,has_word u(strlit "si")si /\memory u si=Word pl /\has_word u(strlit "pl")pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs)(globals u) /\decoded_tx_spans u pl bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1d.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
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
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Block & Before).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(initialized_setup_descriptors_with_witness input ctxt s0 k u D Path)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & lo' & ws' & other & _ & H & A & _).
rewrite Block in H;injection H as <-;exact A.
- apply(transport_decoded_spans b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl & rows & cnt & P & C & B & G & Top & [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import Qzc6c Qz1a3 Qz9e4 Qz4be Qzd40 Qz1048.
Theorem header_transaction_spans_before_block input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs)(globals h) /\decoded_tx_spans h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & At & Path).
destruct(setup_transaction_spans_before_block input ctxt s0 k st D At)as(i & payload & bs & Si & O & P & B & Fl & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data st h payload arr n (path_code _ _ C _ _ At) P Arr Count ltac:(lia) Path)as(_ & Mem & G & _ & _ & Loc).
unfold has_word in S,Si;rewrite Loc,Si in S;injection S as <-;rewrite Mem,O in Obj;injection Obj as <-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(transport_decoded_spans st h payload bs bs Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qz182a.

Module Qz182b.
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
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qz436 Qza02.
Import Qzb18.
Import Qzb35 Qzb1a.
Import Qza15 Qz60f Qz29e Qzb34 Qzb4d Qzb49 Qzb50 Qzc6f Qzc70 Qzc71 Qzc73 Qzc74 Qzb19 Qz321 Qz9ff Qz921 Qz191.
Import Qzb52 Qzb8f Qzd33 Qzd34 Qzd36 Qzd2e Qzd2f Qzd3e.
Import Qzd3f Qzbf2 Qz7fa.
Import Qzc77.
Import extra.
Import Qz1828 Qz1829 Qzbf2.
Local Lemma header_parameter {F}(s:state 64 F) f body params sh pc rt p:
code s=guest_table ->FLOOKUP guest_table f=Some([(strlit "si",One)],(body,sh)) ->
lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->
has_word(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;reflexivity|discriminate]. Qed.
Import Qz182a Qzc6c Qz2f5.
Theorem returned_initialized_spans input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->reached Qz1d.entry_call start header_binding h ->
Qz7e.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\has_word h(strlit "si")si /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory fin si=Word pl /\allocated_through(w2n hdr)(globals fin) /\decoded_tx_spans fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(At:reached Qz1d.entry_call start payload_header_body en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(initialized_header_transaction_spans input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values & Rows & Gap & Fit & PlOrder & Front & SiOrder & After).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs & Args & Lookup & _);rewrite A in Args;injection Args as <-.
assert(Param:has_word en(strlit "si")si)by(exact(header_parameter h _ _ _ _ _ _ si (proj1(path_mapped _ _ _ _ M To)) Fn Lookup)).
destruct(header_transaction_spans_before_block input ctxt s0 k h si pl D To Si Obj)as(bs & Block & Bfloor & FitB & row & cnt & Arow & Lcnt & Small & _ & Ext & _).
rewrite Arr in Arow;injection Arow as <-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(run_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Obj Other) Front ltac:(lia) SiOrder Prior Saved Run Time)).
- split;[eapply returning_payload_header_floor;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
destruct(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower (pl+n2w 32)%w arr (n2w n) D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Arr (eq_ind_r (fun a=>memory h a=Word(n2w n)) Count Off)) ltac:(lia) ltac:(lia) PlOrder Prior Saved Run Time)as(P & L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(returning_header_spans input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values Rows Prior Saved Run Time).
Qed.
End Qz182b.

Module Qz182c.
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
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qz436 Qza02.
Import Qzb18.
Import Qzb35 Qzb1a.
Import Qza15 Qz60f Qz29e Qzb34 Qzb4d Qzb49 Qzb50 Qzc6f Qzc70 Qzc71 Qzc73 Qzc74 Qzb19 Qz321 Qz9ff Qz921 Qz191.
Import Qzb52 Qzb8f Qzd33 Qzd34 Qzd36 Qzd2e Qzd2f Qzd3e.
Import Qzd3f Qzbf2 Qz7fa.
Import Qzc77.
Import extra.
Import Qz1828 Qz1829 Qzbf2.
Import Qz182b Qzc98 Qzc99 Qz4be Qz4bf.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]header_buffer_mark header_binding block_hash_allocation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qzc6c Qz2f5.
Theorem initialized_hash_input_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock site ->
reached Qz1d.entry_call start block_hash_allocation site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\has_word site(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory site si=Word pl /\allocated_through(w2n hdr)(globals site) /\decoded_tx_spans site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route (proj1 M) Root)as(h & To & q & b & [= <-] & Bind & q2 & u & [= <-] & Sk & _ & <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as <-.
destruct(installed_binding_edge [seq_second] header_buffer_mark _ _ _ _ _ block_hash_allocation h b header_hash_binding_route (proj1(path_mapped _ _ _ _ M To)) Bind)
as(pc & ls & rt & rv & fin & Act & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
destruct Act as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M To)) Fn Look)as ->.
destruct(returned_initialized_spans input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To (ex_intro _ vs (conj Args(conj Look Tick))) Run)as(si & pl & hdr & Block & Si & En & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
Qed.
End Qz182c.

Module Qz182d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz99a Qzc97 Qz1a3 ProtectedGlobal Qz436 Qzc98 Qzc99 Qzc9a Qz9ed Qz60f Qz611 Qz31c Qzca1.
Import Qz22 Qz437 Qz182c Qzbf2.
Import Qzc6c Qz2f5.
Theorem initialized_versioned_input_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start vvh_site t ->
guest_arenas t /\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz437.declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route)(proj1 M) Root)as(s & At & Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(initialized_hash_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) At)
as(si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Ptr & Low & Cap) & Rows).
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ To);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz2a5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz2a5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) block_hash_allocation _ _ _ (proj1 Ms) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz182d.

Module Qz182e.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qzd40 Qz19d Qz1048 Qzd31 Qzd2f Qzc69 Qz9e4 Qzc6c Qz182c Qzc98 Qzc99 Qz99c.
Local Lemma prior_input_slot {F} (start:state 64 F) ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=guest_table ->
reached Qz1d.entry_call start goal t ->has_word t(strlit "si")si ->
exists b,reached Qz1d.entry_call start base b /\has_word b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(recover_route _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold has_word in Si|-*;rewrite <- (lexical_slot _ _ _ _ _ _ _ U Frame (path_code _ _ C _ _ R) Steps);exact Si.
Qed.
Theorem validation_input_digit_order input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start validation_site s ->has_word s(strlit "si")si ->digit_workspace_before start si.
Proof.
intros D start R S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1(proj2 count_validation_path)) eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1 allocated_hash_route) eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold has_word in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
End Qz182e.

Module Qz182f.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qzc6c Qz2f5.
Theorem initialized_validation_input_spans input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
reached Qz1d.entry_call start validation_site s ->
guest_arenas s /\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\has_word s(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory s si=Word pl /\allocated_through(w2n hdr)(globals s) /\decoded_tx_spans s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(b & V & Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(initialized_versioned_input_spans input ctxt s0 k b lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) V)
as((hp & fp & sp & Ptr & Order) & si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Hp & Low & High) & Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) vvh_site _ _ _ (proj1 Mb) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
apply(transport_decoded_spans b s pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
End Qz182f.

Module Qz1830.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qzd40 Qz19d Qz1048 Qzd31 Qzd2f Qzc69 Qz9e4 Qzc6c Qz182c Qzc98 Qzc99 Qz99c.
Import Qz182e Qz12f9 Qz891 Qzaea Qz9e3.
Definition input_nibble_order {F}(start:state 64 F)(pl:word 64):=forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl.
Theorem validation_nibble_before_payload input ctxt s0 k s si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start validation_site s ->has_word s(strlit "si")si ->w2n si+96<=w2n pl ->input_nibble_order start pl.
Proof.
intros D start Root S Gap.
pose proof(validation_input_digit_order input ctxt s0 k s si D Root S)as Digit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1(proj2 count_validation_path)) C Root)as(v & V & _).
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route) C V)as(a & A & _).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route C A)as(h & H & _).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & At & _).
destruct(initialized_attempt_witness_cache input ctxt s0 k st D At)as(hp & ws & bs & item & _ & _ & _ & _ & _ & (_ & _ & (digits & Hp & _) & _) & _ & Order).
intros nib N;pose proof(Order nib digits N Hp);specialize(Digit digits Hp);lia.
Qed.
End Qz1830.

Module Qz1831.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qzd31 Qzd2f Qzc69 Qz9e4 Qz182c Qzc98 Qz99c.
Import Qz19d Qz9b4 Qz182e Qz182f Qzcaa Qzd43 Qzccd Qzcab Qz5eb Qz437 Qzc99 Qz5ea.
Import Qz1830 Qzc6c Qz2f5.
Theorem initialized_environment_input_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock out ->
reached Qz1d.entry_call start environment_setup out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word out(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory out si=Word pl /\allocated_through(w2n hdr)(globals out) /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & q & t & [= <-] & Edge & _ & <-).
assert(Next:reached validation_site s environment_setup t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(initialized_validation_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia) Visit)
as((hp & fp & sp & P & O) & si & pl & hdr & Block & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)as(ws & HpW & W).
pose proof(validation_input_digit_order input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
assert(Normal:evaluate(validation_call,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz1d.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
pose proof(validator_division_frame start en ws M At W)as Writes.
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) validation_site _ _ _ (proj1 Ms) eq_refl Next));exact Block|].
split;[exact(validation_nibble_before_payload input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];apply(transport_decoded_spans s _ pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1831.

Module Qz1832.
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
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qz5f.
Import Qz356 Qz94 Qz357.
Import Qz29f Qzd42 Qzd44.
Import Qzc2f Qz9ec.
Import Qz1831 Qzbf2.
Import Qz1830 Qzc6c Qz2f5.
Theorem initialized_execute_suffix_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start execute_suffix t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Site & Path).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct(initialized_environment_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ At);lia) Site)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ At);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) environment_setup _ _ _ (proj1 Ms) eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))].
+ apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1832.

Module Qz1833.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31f Qz320 Qz2f4 Qz1c7 Qzc7b Qz34f Qz195.
Import Qz2a0 Qzc82 Qzc7e.
Import Qz40a Qz31c Qzc84 Qzc86 Qz1832 Qzbf2 Qz4be Qz60f Qz436 Qz22 Qz437 Qz1a3 Qz9ff Qz99a.
Import SourceSemantics.
Local Lemma timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached Qz1d.entry_call start block_body en ->
exists u,reached Qz1d.entry_call start exec_call u /\
clock en<=clock u /\globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents Qz1d.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls Qz1d.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[apply (path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "si")) as[tx|] eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Si;reflexivity.
Qed.

Import Qz1830 Qzc6c Qz2f5.
Theorem initialized_block_entry_spans input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock en ->
reached Qz1d.entry_call start block_body en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory en si=Word pl /\allocated_through(w2n hdr)(globals en) /\decoded_tx_spans en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(timed_execute_caller start en M Root)as(c & Call & Time & G & Mem & _ & S).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup) (proj1 M) Call) as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(initialized_execute_suffix_spans input ctxt s0 k c lower D Prior Saved ltac:(lia) Z)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
apply(transport_decoded_spans c en pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qz1833.

Module Qz1834.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz159 Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1830 Qzc6c Qz2f5.
Theorem initialized_output_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock out ->
reached Qz1d.entry_call start output_init out ->
exists pl hdr arr n,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word out(strlit "pl")pl /\has_word out(strlit "ntx")(n2w n) /\memory out(pl+n2w 32)%w=Word arr /\memory out(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\allocated_through(w2n hdr)(globals out) /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) C Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
pose proof Rows as(_ & arr & n & A & Count & Bound & More).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(p & P & W);unfold has_word in P;rewrite Si in P;injection P as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer _ (strlit "pl")40 w V)as(p & P & W);unfold has_word in P;cbn [locals set_var set_locals] in P;rewrite FLOOKUP_UPDATE in P;injection P as <-;change(memory en(pl+n2w 40)%w=Word w)in W;rewrite Count in W;injection W as <- end.
exists pl,hdr,arr,n;split;[exact Block|].
split;[exact Nibble|].
split;[lia|].
split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact(conj A(conj Count(conj Bound(conj Cap Rows))))]].
Qed.
End Qz1834.

Module Qz1835.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz159 Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Definition cleared_output_mark:=path_mark [binding_tail;seq_second] at_receipt_array.
Example cleared_output_route:unique_route [seq_second;seq_second] cleared_output_mark output_init output_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz1830 Qzc6c Qz2f5.
Theorem initialized_cleared_spans input ctxt s0 k last lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock last ->
reached Qz1d.entry_call start output_tail last ->
exists pl hdr bo n,FLOOKUP(globals last)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word last(strlit "pl")pl /\has_word last(strlit "ntx")(n2w n) /\memory last(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals last) /\decoded_tx_spans last pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ cleared_output_route (proj1 M) Root)as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & _ & <-).
assert(Path:reached output_init s output_tail b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Ea]|exact Eb]).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(initialized_output_spans input ctxt s0 k s lower D Prior Saved Time Begin)as(pl & hdr & arr & n & Block & Nibble & PlLow & Pl & Ntx & Arr & Count & Bound & (old & Ptr & Low & High) & Rows).
assert(A:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M (declaration_base _ _ _ D) Prior Saved eq_refl Begin Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(bo & fp & sp & P & O);rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma.
assert(G:globals b=globals a)by(exact(clearing_block_globals a b bo (proj1 Ma) Bo (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next bo(n2w 88)));lia) Clear)).
destruct(initialized_output_prefix_frame s a b hdr bo fp sp Ms P O Low Alloc Clear)as(Pl' & _ & Keep).
assert(Loc:locals b=locals a)by(destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) output_init _ _ _ (proj1 Ms) eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite Pl';exact Pl|split;[unfold has_word;rewrite Loc,(global_call_locals _ _ _ _ _ Alloc);exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite G;exact Bo|split;[exact Low|split]]].
+ exists(heap_next bo(n2w 88));rewrite G;exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa)))).
+ apply(transport_decoded_spans s b pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1835.

Module Qz1836.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Import Qzcd3 Qzcd1 Qz39b Qzcd2 Qz4d Qz70 Qz159.
Definition builder_route:=spine_route(before_call "bal_init")output_tail.
Example reflected_builder_route:unique_route builder_route (before_call "bal_init")output_tail bal_initialization_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition factory_frame_path ds p:=forall F(s t:state 64 F)bo frame,
unique_route ds (before_call "bal_init")p bal_initialization_site ->
follows_route ds p s bal_initialization_site t ->
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).

Local Lemma factory_store_path ds q off value:q<>Store(gas_addr(strlit "bo")off)value ->off<88 ->factory_frame_path ds q ->
factory_frame_path(seq_second::ds)(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Diff Small IH F s t bo frame U (b & a & [= <-] & E & Path) M Bo Floor Below Held.
assert(W:evaluate(Store(gas_addr(strlit "bo")off)value,s)=(None,a))by(inversion E;subst;try contradiction;assumption).
destruct(store_keeps_bindings _ _ _ _ W)as(_ & G).
apply(IH F a t bo frame (proj2 U) Path (mapped_preserved _ _ _ _ W M) ltac:(rewrite G;exact Bo) ltac:(rewrite G;exact Floor) Below).
apply(frame_below frame bo (memory s)(memory a));[|exact Below|exact Held].
intros addr H;apply(store_above s a (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset;destruct Floor as(h & _ & Hi & _);pose proof(w2n_lt h);lia|exact W|lia].
Qed.
Local Lemma factory_binding_path ds q key sh args k:factory_frame_path ds q ->
factory_frame_path(binding_tail::ds)(DecCall key sh(block_factory_name k)args q).
Proof.
intros IH F s t bo frame U (b & a & [= <-] & E & Path) M Bo Floor Below Held.
destruct(installed_binding_edge ds (before_call "bal_init") _ _ _ _ _ bal_initialization_site _ _ U (proj1 M) E)as(pc & ls & rt & rv & mid & Call & Run & ->).
destruct(block_factory_frame k _ _ _ _ _ _ _ (w2n bo+88) frame M Call Floor ltac:(intros x H;specialize(Below x H);lia) Held Run)as(Floor' & Held').
pose proof(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Call Run (strlit "bo")(or_introl eq_refl))as B.
eapply IH;[exact(proj2 U)|exact Path|exact(mapped_preserved _ _ _ _ Run M)|exact(eq_trans B Bo)|exact Floor'|exact Below|exact Held'].
Qed.
Theorem builder_factory_frame_path:factory_frame_path builder_route output_tail.
Proof.
assert(Stop:factory_frame_path [] bal_initialization_site)by(intros F s t bo frame _ (_ & <-) _ B G _ H;auto).
repeat first[exact Stop|apply factory_store_path;[discriminate|vm_compute;reflexivity|]|apply(factory_binding_path _ _ _ _ _ BlockAllocate)|apply(factory_binding_path _ _ _ _ _ BlockList)].
Qed.
End Qz1836.

Module Qz1837.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Import Qzcd3 Qzcd1 Qz39b Qzcd2 Qz4d Qz70 Qz159.
Import Qz1835 Qz1836 Qz516 Qz10de Qzcdb Qzd4b.
Import Qzfd7 Qz1830 Qzc6c Qz2f5.
Theorem initialized_builder_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start bal_initialization_site t ->
exists pl hdr bo n,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word t(strlit "pl")pl /\has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof reflected_builder_route as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(initialized_cleared_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
destruct(builder_factory_frame_path _ s t bo (prior_words(w2n hdr)(memory s)) U Path Ms Bo Cap ltac:(intros a Size;change(w2n a+8<=w2n hdr)in Size;lia) ltac:(intros addr H;reflexivity))as(Bt & Fl & Keep).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) output_tail _ _ _ (proj1 Ms) eq_refl (route_reaches _ _ _ _ _ Path)));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "pl") _ _ U eq_refl (proj1 Ms) Path);exact Pl|split].
- unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "ntx") _ _ U eq_refl (proj1 Ms) Path);exact Ntx.
- change(forall a,w2n a+8<=w2n hdr -> memory t a=memory s a)in Keep.
split;[rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia]|split;[exact Bound|split;[exact Bt|split;[exact Low|split;[exact Fl|]]]]].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
Example first_beacon_builder_route:unique_route[seq_second;seq_second]beacon_site_mark bal_initialization_site beacon_call_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_beacon_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock site ->
reached Qz1d.entry_call start beacon_call_site site ->
exists pl hdr (bo:word 64) n,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word site(strlit "pl")pl /\has_word site(strlit "ntx")(n2w n) /\memory site(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n hdr+88<=dimword 64 /\decoded_tx_spans site pl hdr /\installed_builder_regions site(w2n bo+88).
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ first_beacon_builder_route (proj1 M) Root)as(s & Visit & q & b & [= <-] & E & q2 & u & [= <-] & Sk & _ & <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Path:reached bal_initialization_site s beacon_call_site b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(initialized_builder_spans input ctxt s0 k s lower D Prior Saved Time Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(bal_site_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Visit Time)as A.
assert(Run:evaluate(bal_call,s)=(None,b))by(inversion E;subst;assumption).
destruct(returning_builder_regions s b (w2n bo+88) Ms A Cap Run)as(Builder & lo & End & Pl' & _ & Keep).
assert(Loc:locals b=locals s)by(destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) bal_initialization_site _ _ _ (proj1 Ms) eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite Loc;exact Pl|split;[unfold has_word;rewrite Loc;exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) bal_initialization_site _ _ _ (proj1 Ms) eq_refl Path));exact Bo|]].
split;[exact Low|split;[destruct Cap as(hp & _ & Floor & _);pose proof(w2n_lt hp);lia|split;[|exact Builder]]].
apply(transport_decoded_spans s b pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1837.

Module Qz1838.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzcd1 Qzcd2 Qzc9a.
Import Qzcd3 Qzd20 Qzce3 Qz2ff Qz4c Qzdb.
Import Qzd25 Qz29d Qzcdb Qzd24 Qzcdc Qz6b0 Qz7f Qz4b Qz162 Qz684.
Import Qz159.
Import Qzd26 Qzc7e Qzc7d Qz10c0.
Import Qz10bf Qzfe6 Qz10a8.
Import Qz4d Qz39b.
Definition output_publication_frame {F}(s t:state 64 F) key (bo:word 64) limit:=
(forall j w,key<>j ->has_word s j w ->has_word t j w) /\
(forall a,w2n bo+88<=w2n a ->w2n a+8<=limit ->memory t a=memory s a).

Lemma factory_publication_frame {F} k key args pc ls sh (s fin t:state 64 F)
value bo limit fields off:
let st:=set_var key(ValWord value)(set_locals(locals s)fin)in
mapped s ->output_fields s bo limit fields ->off+8<=88 ->
Qz7e.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) ->
evaluate(Store(gas_addr(strlit "bo")off)(Var Local key),st)=(None,t) ->
output_publication_frame s t key bo limit.
Proof.
intros st M L Small Entry Run Store.
destruct L as(Bo & Fit & Floor & Fields).
destruct(block_factory_frame k s fin args pc ls sh (ValWord value) limit
(prior_words limit(memory s)) M Entry Floor ltac:(auto) ltac:(intros a W;reflexivity) Run)as(_ & Earlier).
assert(G:FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals fin)(strlit "bo")=Some(ValWord bo)).
rewrite(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Entry Run)by auto;exact Bo. }
destruct(stored_word st t _ (Var Local key) _ value (gas_address_eval _ _ _ _ G)
ltac:(apply bind_same) Store)as(_ & _ & Other).
split.
- intros j w Ne H;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store)).
apply(bind_other _ _ _ _ _ Ne);exact H.
- intros a Above Before;rewrite Other;[apply Earlier;exact Before|].
intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qz1838.

Module Qz1839.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzcd1 Qzcd2 Qzc9a.
Import Qzcd3 Qzd20 Qzce3 Qz2ff Qz4c Qzdb.
Import Qzd25 Qz29d Qzcdb Qzd24 Qzcdc Qz6b0 Qz7f Qz4b Qz162 Qz684.
Import Qz159.
Import Qzd26 Qzc7e Qzc7d Qz10c0.
Import Qz1838.
Lemma output_allocation_pair_frame {F} key args off q(s sys:state 64 F)bo limit fields (size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
output_fields t bo(w2n base+w2n bytes)((off,base)::fields) /\ output_publication_frame s t key bo limit.
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(output_binding_on_system_path BlockAllocate key args(output_pair_site key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockAllocate s fin args pc ls sh (ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>factory_publication_frame BlockAllocate key args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct Ent as(vs & Args & Look & _);destruct(Desc vs Args)as(bytes & Size & ->).
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(block_factory_name BlockAllocate)with(strlit "alloc")in Look;
rewrite alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en fin bytes (ValWord value)(proj1 M) eq_refl Run)
as(hp & H & Grow & Hi & Eq & _ & G) end;injection Eq as <-.
destruct L as(_ & Base & (p & Ptr & L & Max) & _);change(heap_ptr_at s value)in H;
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow Max).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n value+w2n bytes)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists(heap_next value bytes);split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next value bytes)));
rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(skip_excluded_system_prefix st sys(Store(gas_addr(strlit "bo")off)(Var Local key))q ltac:(discriminate) eq_refl
(path_mapped _ _ _ _ M At)Rest)as(t & RunStore & More & Visit).
destruct(output_fields_store_scalar st t bo _ fields off (Var Local key) value Ls ltac:(apply bind_same) ltac:(lia) Apart RunStore)
as((B & Fit & Floor & Old) & New).
specialize(Protect t RunStore).
exists t,value,bytes;split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Size|split;[exact L|]]]].
split;[|exact Protect].
split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v [Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
Qed.
Lemma output_allocation_pair {F} key args off q(s sys:state 64 F)bo limit fields (size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
output_fields t bo(w2n base+w2n bytes)((off,base)::fields).
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(output_allocation_pair_frame key args off q s sys bo limit fields size M Bound Apart L Desc Path)
as(t & base & bytes & A & B & Sz & Low & Fields & _).
exists t,base,bytes;exact(conj A(conj B(conj Sz(conj Low Fields)))).
Qed.
Theorem receipt_request_allocation_order {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists pub t rcs req count,reached output_tail s receipt_alloc pub /\reached receipt_alloc pub sysbody sys /\has_word pub(strlit "ntx")count /\
reached output_tail s after_request_publish t /\reached after_request_publish t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros M L Path.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia)
ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(64,n2w 0)] _
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair (strlit "reqs")req_args 56 after_request_publish c sys bo _ [(32,rcs);(64,n2w 0)] _
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists pub,t,rcs,req,n;exact(conj A(conj Ar(conj Ntx(conj(reached_trans _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))))).
Qed.
End Qz1839.

Module Qz183a.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzcd1 Qzcd2 Qzc9a.
Import Qzcd3 Qzd20 Qzce3 Qz2ff Qz4c Qzdb.
Import Qzd25 Qz29d Qzcdb Qz6b0 Qz7f Qz4b Qz162 Qz684.
Import Qz159.
Import Qzd26 Qzc7e Qzc7d Qz10c0.
Import Qz1839 Qz1090 Qzcdc Qzd24 Qz46 Qz60f Qz31c.
Theorem initialized_receipt_request_order input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists pub t bo rcs req count,reached Qz1d.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz1d.entry_call start after_request_publish t /\reached after_request_publish t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(receipt_request_allocation_order s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes in End;assert(Bound:w2n rcs+w2n count*16+16<=w2n req)by lia;exists pub,t,bo,rcs,req,count.
exact(conj Root(conj Count(conj(reached_trans _ _ _ _ _ _ At T)(conj Rest(conj Space(conj Bound Fields)))))).
Qed.
End Qz183a.

Module Qz183b.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzcd1 Qzcd2 Qzc9a.
Import Qzcd3 Qzd20 Qzce3 Qz2ff Qz4c Qzdb.
Import Qzd25 Qz29d Qz6b0 Qz7f Qz4b Qz162 Qz684.
Import Qz159.
Import Qzd26 Qzc7e Qzc7d Qz10c0.
Import Qz1839 Qz1090 Qzcdc Qzd24 Qz46 Qz60f Qz31c.
Import Qz183a Qzcdb Qzd28 Qzce4 Qz112e.
Lemma request_fields_reach_builder {F}(s sys:state 64 F)bo limit fields:
mapped s ->(forall off v,List.In(off,v)fields ->off<=64) ->output_fields s bo limit fields ->reached after_request_publish s sysbody sys ->
exists t,reached after_request_publish s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\output_fields t bo limit fields.
Proof.
intros M Older L R.
set(tail:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(output_factory_pair BlockList (strlit "rls") _ 72 tail s sys bo _ fields M eq_refl ltac:(lia) ltac:(intros j x I;specialize(Older j x I);lia) L R)as(u & _ & A & Rest & Lu & _).
destruct(skip_excluded_system_prefix u sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx"))) bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M A) Rest)as(t & StoreRun & Next & Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(output_fields_store_above u t bo _ _ 80 _ (path_mapped _ _ _ _ M A) Lu ltac:(lia) ltac:(intros j x I;specialize(Older j x I);lia) StoreRun).
Qed.
Theorem beacon_receipt_request_order input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists pub b bo rcs req count,reached Qz1d.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz1d.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_receipt_request_order input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(pub & t & bo & rcs & req & count & Pub & Count & T & Rest & Space & EndSize & Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(request_fields_reach_builder t sys bo (w2n req+128) [(56,req);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M T)
ltac:(intros off v [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia) Fields Rest)as(b & B & Next & Fb).
pose proof(reached_trans _ _ _ _ _ _ T B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,bo,rcs,req,count;split;[exact Pub|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Space(conj EndSize AfterFields)))]]].
Qed.
End Qz183b.

Module Qz183c.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzcd1 Qzcd2 Qzc9a.
Import Qzcd3 Qzd20 Qzce3 Qz2ff Qz4c Qzdb.
Import Qzd25 Qz29d Qzcdb Qzd24 Qzcdc Qz6b0 Qz7f Qz4b Qz162 Qz684.
Import Qz159.
Import Qzd26 Qzc7e Qzc7d Qz10c0.
Import Qz10bf Qzfe6 Qz10a8 Qz1839.
Import Qz1838 Qz4d.
Lemma output_vector_pair {F} key off q(s sys:state 64 F)bo limit fields:
let cmd:=DecCall key One(strlit "lst_new")block_list_args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
reached cmd s sysbody sys ->
exists t l data,reached cmd s q t /\reached q t sysbody sys /\limit<=w2n l /\w2n l+24<=w2n data /\
output_fields t bo(w2n data+128)((off,l)::fields) /\vector_words t l data 0 16 /\ output_publication_frame s t key bo limit.
Proof.
intros cmd M Bound Apart L Path.
destruct(output_binding_on_system_path BlockList key block_list_args(output_pair_site key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockList s fin block_list_args pc ls sh (ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>factory_publication_frame BlockList key block_list_args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct(block_list_entry s pc ls sh(proj1 M)Ent)as(-> & State);rewrite State in Run.
destruct L as(_ & Base & (l & Ptr & Low & Max) & _).
destruct(heap_list_vector_storage (initial_vector_entry s)fin l (ValWord value)(proj1 M) Ptr Max Run)
as(esz & cap & Esz & Cap & Next & Room & Eq & Head & Words).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-;injection Eq as ->.
set(data:=heap_next l(n2w 24))in *;set(top:=heap_next data(n2w 128))in *.
change(heap_ptr_at fin top)in Next;change(w2n data+128<=w2n top<=w2n heap_limit)in Room.
set(st:=set_var key(ValWord l)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n data+128)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[exists top;exact(conj Next Room)|exact Fields]]]. }
destruct(skip_excluded_system_prefix st sys (Store(gas_addr(strlit "bo")off)(Var Local key))q
ltac:(discriminate) eq_refl(path_mapped _ _ _ _ M At)Rest)as(t & Write & More & Visit).
destruct(output_fields_store_scalar st t bo _ fields off (Var Local key) l Ls ltac:(apply bind_same) ltac:(lia) Apart Write)as((B & Fit & Floor & Old) & New).
destruct(stored_word st t _ (Var Local key) _ l (gas_address_eval _ _ _ _ (proj1 Ls)) ltac:(apply bind_same) Write)as(_ & _ & Preserve).
exists t,l,data;split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Low|split;[exact(proj1 Head)|split]]]].
- split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v [Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
- split;[|exact(Protect t Write)].
assert(Frame:forall i,i+8<=24 ->gas_cell t l i=gas_cell fin l i).
{ intros i I;unfold gas_cell;apply Preserve;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt top);lia);lia. }
destruct Words as(Data & Count & Capacity);split;[rewrite Frame by lia;exact Data|split;rewrite Frame by lia;assumption].
Qed.

Definition output_count_site :=
Seq (Store (gas_addr (strlit "bo") 80) (Var Local (strlit "ntx"))) bal_initialization_site.




Lemma published_vector_words {F}(s t:state 64 F) key bo limit l data count cap:
output_publication_frame s t key bo limit ->
w2n bo+88<=w2n l -> w2n l+24<=limit -> limit<dimword 64 ->
vector_words s l data count cap -> vector_words t l data count cap.
Proof.
intros (_ & Keep) Lo Hi Fit (D & N & C).
assert(E:forall i,i+8<=24 ->gas_cell t l i=gas_cell s l i).
{ intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
split;[rewrite E by lia;exact D|split;rewrite E by lia;assumption].
Qed.

Theorem both_receipt_vectors_at_builder {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists pub t rcs req count logs logdata stable data,
reached output_tail s receipt_alloc pub /\ reached receipt_alloc pub sysbody sys /\has_word pub(strlit "ntx")count /\
reached output_tail s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields t bo(w2n data+128)[(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
vector_words t logs logdata 0 16 /\ vector_words t stable data 0 16 /\
leaf_table_slot t bo 80 count.
Proof.
intros M L Path.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia)
ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair_frame (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(64,n2w 0)] _
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb & F1).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.

destruct(output_vector_pair (strlit "logs") 40 before_request_array b sys bo _ [(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)ltac:(lia)
ltac:(intros j x [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & logs & logdata & C & Cr & Logs & Logdata & Lc & Vc & F2).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair_frame (strlit "reqs")req_args 56 after_request_publish c sys bo _
[(40,logs);(32,rcs);(64,n2w 0)] _ (path_mapped _ _ _ _ M AC)ltac:(lia)
ltac:(intros j x [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(u & req & bytes & U & Ur & -> & Req & Lu & F3).
pose proof(reached_trans _ _ _ _ _ _ AC U)as AU.
destruct(output_vector_pair (strlit "rls") 72 output_count_site u sys bo _
[(56,req);(40,logs);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M AU)ltac:(lia)
ltac:(intros j x [E|[E|[E|[E|[]]]]];apply(f_equal fst)in E;cbn in E;lia)Lu Ur)
as(v & stable & data & V & Vr & Stable & Data & Lv & Sv & F4).
pose proof(reached_trans _ _ _ _ _ _ AU V)as AV.
destruct(skip_excluded_system_prefix v sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))
bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M AV)Vr)
as(t & Write & More & Visit).
change(w2n req+128<=w2n stable)in Stable.
change(output_publication_frame u v (strlit "rls") bo (w2n req+128))in F4.
assert(Nv:has_word v(strlit "ntx") n).
{ apply(proj1 F4);[discriminate|apply(proj1 F3);[discriminate|apply(proj1 F2);[discriminate|apply(proj1 F1);[discriminate|exact Ntx]]]]. }
destruct(output_fields_store_scalar v t bo _ [(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]
80 (Var Local(strlit "ntx")) n Lv Nv ltac:(lia)
ltac:(intros j x [E|[E|[E|[E|[E|[]]]]]];apply(f_equal fst)in E;cbn in E;lia) Write)as(Lt & CountSlot).
destruct(stored_word v t _ (Var Local(strlit "ntx")) _ n (gas_address_eval _ _ _ _ (proj1 Lv)) Nv Write)as(_ & _ & Cells).
assert(F5:output_publication_frame v t (strlit "ntx") bo (w2n data+128)).
{ split;[intros j w _ H;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Write));exact H|].
intros a X Y;apply Cells;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia. }
destruct(proj1(proj2(proj2 Lv)))as(hp & H & Low & High).
pose proof(w2n_lt hp)as Fit.
exists pub,t,rcs,req,n,logs,logdata,stable,data.
split;[exact A|split;[exact Ar|split;[exact Ntx|]]].
refine(conj(reached_trans _ _ _ _ _ _ AV Visit)(conj More(conj Space(conj Logs(conj Logdata
(conj Req(conj Stable(conj Data(conj Lt(conj _ (conj _ CountSlot))))))))))).
- apply(published_vector_words _ _ _ _ _ _ _ _ _ F5);try lia.
apply(published_vector_words _ _ _ _ _ _ _ _ _ F4);try lia.
apply(published_vector_words _ _ _ _ _ _ _ _ _ F3);try lia;exact Vc.
- apply(published_vector_words _ _ _ _ _ _ _ _ _ F5);try lia;exact Sv.
Qed.
End Qz183c.

Module Qz183d.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzcd1 Qzcd2 Qzc9a.
Import Qzcd3 Qzd20 Qzce3 Qz2ff Qz4c Qzdb.
Import Qzd25 Qz29d Qz6b0 Qz7f Qz4b Qz162 Qz684.
Import Qz159.
Import Qzd26 Qzc7e Qzc7d Qz10c0.
Import Qz1839 Qz1090 Qzcdc Qzd24 Qz46 Qz60f Qz31c.
Import Qz183a Qzcdb Qzd28 Qzce4 Qz112e.
Import Qz183c Qz1838 Qz10a8 Qzd4b.
Theorem initialized_beacon_receipt_vectors input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists b bo rcs req count logs logdata stable data,
reached Qz1d.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions b (w2n data+128) /\vector_words b logs logdata 0 16 /\ vector_words b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(both_receipt_vectors_at_builder s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & b & rcs & req & count & logs & logdata & stable & data & Pub & Later & Count & T & Next &
Rcs & Amount & Logs & Logdata & Req & Stable & Fb & Lw & Sw & CountSlot).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(reached_trans _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as Arena.
assert(AllFields:output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G & LowB & H & Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x [E|I];[injection E as <- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb Arena AllFields H)as AfterFields;
destruct(returning_builder_regions _ _ (w2n data+128) Mb Arena (proj1(proj2(proj2 Fb))) H)
as(Installed & edge & Floor & _ & _ & Keep) end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of Keep with forall a, _ ->memory ?fin a=_ =>
assert(Frame:output_publication_frame b fin (strlit "ntx") bo (w2n data+128))
by(split;[intros j w Ne H;unfold has_word;rewrite(discard_call_locals _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia]) end.
destruct(proj1(proj2(proj2 Fb)))as(h & _ & Bound & _);pose proof(w2n_lt h).
eexists _,bo,rcs,req,count,logs,logdata,stable,data;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Lw].
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qz183d.

Module Qz183e.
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

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b7.
Import Qz2a0 Qzfe3 Qz28a Qz249 Qzc Qz321 Qz2b8 Qz1a3 Qz2f4 Qz659.
Definition release_callees f:=existsb(fun k=>bool_decide(f=k))(map strlit["scratch_release";"frame_mem_release"]).
Example settlement_release_writes:forallb(excluded_entry memory_store_site release_callees)(functions guestAst)=true /\
excludes_site memory_store_site release_callees after_merge=true /\checked_writes after_merge=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma settlement_release_frame {F}(s t:state 64 F) r frame:
code s=guest_table ->evaluate(after_merge,s)=(r,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Run;apply(holds_local frame);intros a _.
destruct settlement_release_writes as(Closed & No & Shape).
refine(run_memory_cell after_merge s a C _ (after_merge,s)(reached_root _ _) Shape r t Run).
split;intros;exfalso;match goal with H:reached after_merge s ?q ?st |- _=>pose proof(excluded_reach _ _ Closed after_merge s q st C No H)as Bad;discriminate Bad end.
Qed.
End Qz183e.

Module Qz183f.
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
Import Qzdff.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Import Qz4b2.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Variable p:prog 64.
Hypothesis leaves:forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->preserves_phrase root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,List.In site(invariant_sites leaf p) ->allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma framed_sites_sound:invariant_check leaf allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\mapped u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Mu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Mu & Du & Bu & Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(checked_sites_sound root start Lift Same _ _ p Check _ _).
- intros q In Pass x r t At L E Flow;destruct(Run q x r t At E)as(D & B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q In Pass x r t At Px E Flow)(conj (mapped_preserved _ _ _ _ E(path_mapped _ _ _ _ mapped_start At))(conj D(conj B eq_refl)))).
- intros site f args In Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args In Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
exists t;split;[exact Pt|split;[exact Mt|]].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[|exact E|exact Flow].
exists x;split;[exact Px|split;[exact(path_mapped _ _ _ _ mapped_start At)|]].
split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
End effect_proof.
End Qz183f.

Module Qz1840.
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
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.

Import Qza02 Qz384 Qz19f.
Import Qz5da Qz5d9 Qz43b Qza0a.
Import Qz31a.
Theorem resuming_marked_heap_floor {F} p(s t:state 64 F) low r:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->allocated_through low(globals s) ->
evaluate(p,s)=(r,t) ->heap_resumes r ->allocated_through low(globals t).
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Resume (N.le_0_l _) Init).
Qed.
End Qz1840.

Module Qz1841.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Theorem catalog_window_frame {F}(s t:state 64 F)bo arr pl rows n bs cell low hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->low<=w2n pl ->low<=w2n bo ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PlLo BoLo Keep Keys (Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold decoder_catalog_globals;cbn[List.In];tauto.
destruct(catalog_window_index s t bs pl rows n bo arr hp top low H Top (proj1 Span) D B ltac:(lia) ltac:(lia) ltac:(lia)
Keep ltac:(key_eq Names) ltac:(key_eq Names) ltac:(key_eq Names) Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold gas_cell;rewrite Keep;try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first [split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold gas_cell;rewrite Keep;[exact Value| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* apply(enlarge_block_cap t hp top bs tab _);[|exact(proj1 Span)].
apply(block_table_fields_frame s t hp bs tab _ Read ltac:(key_eq Names) D B);intros a Lo Hi;apply Keep;lia.
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ _).
-- key_eq Names.
-- intros base len Piece a A;destruct A.
pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address base len Piece)as Begin.
pose proof(directory_piece_bounds s hp directory parts records zones Dir base len Piece)as(_ & _ & Last).
apply Keep;lia.
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Qz1841.

Module Qz1842.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Local Abbreviation body:=(function_body guestFn_lst_new).
Definition list_alloc_name f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with").
Example list_catalog_checks:check_marks [] body=true /\writes_other_heap body=true /\
excludes_site mem_init_mark after_memory_init body=true /\
forallb(fun k=>forallb(Qz2f5.entry_ok k list_alloc_name)(functions guestAst) &&
keeps_key k list_alloc_name body)decoder_catalog_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1842.

Module Qz1843.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz191 Qz248 Qz7e Qz51 Qz50.
Open Scope N_scope.
Local Opaque evaluate.

(** Lexical scope can change the locals returned by the cut program. Its
    memory and globals are precisely those seen by the marked statement. *)
Theorem before_mark_frame {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\state_frame t=state_frame u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as (t & Tail & Mem).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite H0.
destruct(bool_decide _) eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
- cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as (t & Tail & Mem);destruct H0 as (vs & Args & Look & Cl).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qz1843.

Module Qz1844.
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

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qz172.
Import Qz7f Qz29f Qz1b Qz387 Qz9a Qz12.
Import Qzfe9 Qz2f5 Qz1093.
Import Qzfe8 Qz1092 Qzfe6 Qzfe4 Qz1842 Qz173e Qz17e3 Qz14f7 Qzfe7 Qz4d Qz46 Qz60 Qz4b8 Qz195.
Import Qz392 Qz1843 Qzd95 Qz8cb Qz30c Qz1096 Qz1740 Qz249 Qz248 Qz194.
Definition stable_push:=match find_binding(strlit "rl")receipt_prefix with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark stable_alloc_site receipt_prefix.
End Qz1844.

Module Qz1845.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.
Local Abbreviation body:=(function_body guestFn_encode_receipt).
Definition encode_calls f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"add_to_bloom";"alloc";"encode_logs";"heap_mark";"heap_release";"keccak256";
"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";
"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Example encoder_catalog_checks:check_marks [] body=true /\writes_other_heap body=true /\
excludes_site mem_init_mark after_memory_init body=true /\
forallb(fun k=>forallb(Qz2f5.entry_ok k encode_calls)(functions guestAst) &&
keeps_key k encode_calls body)decoder_catalog_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Import Qzfe3 Qz461.
End Qz1845.

Module Qz1846.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.

Import Qz1844 Qz1845 Qz1094 Qz10a2 Qzfe3 Qz461 Qzfe7 Qzfe9.
Import Qz194 Qz466 Qz435.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Definition receipt_part (after:bool):=if after then stable_push else receipt_before_stable.
Definition residual_stores:=map(fun ae=>Store(fst ae)(snd ae))remaining_receipt_stores.
End Qz1846.

Module Qz1847.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.
Import Qz1740 Qz1845 Qz173f Qz19b Qz10a2 Qz4b8 Qz3a5 Qz249 Qz5f5 Qz2a0.
Import Qz1846.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz1847.

Module Qz1848.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.

Import Qz1844 Qz1845 Qz1094 Qz10a2 Qzfe3 Qz461 Qzfe7 Qzfe9.
Import Qz194 Qz466 Qz435.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz1846 Qz17f7 Qz1569 Qz248 Qz1094 Qz1093 Qz1844 Qz1092.
Import Qz1847 Qz1097 Qz1098 Qz1095 Qzfe4 Qz109e Qz1096.
Definition receipt_mutator_name f:=f=strlit "create_ether" \/f=strlit "lst_push" \/f=strlit "clear_account_preserving_balance".
Lemma receipt_mutator_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->receipt_mutator_name f ->Qz7e.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Name Enter Run Flow.
destruct(decide(f=strlit "lst_push"))as[->|Other].
- assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(receipt_push_returns (set_locals ls(dec_clock s)) t r C Run Flow).
- destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_receipt_family as(Closed & Roots).
assert(In:List.In f receipt_helper_names)by(destruct Name as[->|[->| ->]];cbn[receipt_helper_names List.map List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.
Section Writers.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).






End Writers.
End Qz1848.

Module Qz1849.
Import Qz7f Qz14f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.

Import Qz1844 Qz1845 Qz1094 Qz10a2 Qzfe3 Qz461 Qzfe7 Qzfe9.
Import Qz194 Qz466 Qz435.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz1846 Qz17f7 Qz1569 Qz248 Qz1094 Qz1093 Qz1844 Qz1092.
Import Qz1847 Qz1097 Qz1098 Qz1095 Qzfe4 Qz109e Qz1096.
Import Qz17e7 Qz10a8 Qz1848.


Definition vector_catalog_geometry {F}(s:state 64 F) l bs pl rows n bo arr cells:=
exists hp data count cap,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\16*cap<dimword 64 /\count<=cap /\
vector_words s l data count cap /\forall c,cells c ->
(forall off,List.In off [0;8;16] ->~catalog_read_word s hp bs pl rows n bo arr c(l+n2w off)%w) /\
(count<cap ->~catalog_read_word s hp bs pl rows n bo arr c(data+n2w count*n2w 8)%w).



Section Pipeline.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz1849.

Module Qz184a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Import Qz17e4 Qzc2d Qz9f7 Qz9fd Qz1441 Qz1433 Qzd63 Qzd69 Qz6b0 Qzc30 Qz6b5 Qz14f3 Qz13e7.
Import Qz17e6 Qzd66 Qz1444 Qzefa Qz14e9.
Import Qz17e7 Qz17f7.
Theorem catalog_gap_excludes_word {F}(s:state 64 F)hp bs pl rows n bo arr cell dst:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
w2n pl+64<=w2n dst ->w2n bo+72<=w2n dst ->w2n bs+80<=w2n dst ->
w2n dst+8<=w2n arr+128 ->misses_block_instances s hp bs pl rows n bo arr dst ->
~catalog_read_word s hp bs pl rows n bo arr cell dst.
Proof.
intros Hp C Pl Bo Bs Upper Miss Read.
pose proof C as(_ & _ & Idx & _).
pose proof Idx as(h & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt dst);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt dst);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite frame_slot_offset in Pl by lia;lia.
- destruct Off as[->| ->];rewrite frame_slot_offset in Bo by lia;lia.
- unfold contained_word in Inside;lia.
- destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(Miss j k its Gr Rw q In b len Seg Inside).
+ assert(q=r)by(apply(reusable_address_unique s hp hp q r (fresh_instance_is_reusable s hp q R)
(fresh_instance_is_reusable s hp r Ready));rewrite Key in Name;now injection Name).
subst q;pose proof(instance_segment_after_header s hp r Ready b len Seg);unfold contained_word in Inside;lia.
+ destruct(row_binding_member s bs _ items account_index_table Rows ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & (Cell & Width & Stride)).
assert(Member:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:instance_ready s hp peer)by exact(proj1(proj1 Group peer Member)).
assert(Addr:table_address peer=tab).
{ destruct Cell as(_ & A);change(gas_cell s bs 72=Word(table_address peer))in A;congruence. }
assert(E:address_table tab arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ R)(fresh_instance_is_reusable s hp peer PE));exact(eq_sym Addr)).
rewrite E in Seg;exact(Miss log buf items Group Rows peer Member b len Seg Inside).
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory))))) Address b len Piece);unfold contained_word in Inside;lia.
Qed.

Import Qz1849 Qz10a8.
Lemma raw_receipt_vector_geometry {F}(s:state 64 F)hp bs pl rows n bo arr cells l data count cap:
heap_ptr_at s hp -> w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
vector_words s l data count cap -> w2n bs+80<=w2n bo ->w2n bo+88<=w2n l ->
w2n l+24<=w2n data ->w2n data+8*cap<=w2n arr ->w2n arr+128<=w2n hp ->
(forall c,cells c ->prior_withdrawal_catalog s bo arr pl rows n bs c) ->
(forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->misses_block_instances s hp bs pl rows n bo arr dst) ->
vector_catalog_geometry s l bs pl rows n bo arr cells.
Proof.
intros Hp Limit Width Size Values Bs Lo Head End Fit Catalog Miss.
exists hp,data,count,cap;split;[exact Hp|split;[exact Limit|split;[exact Width|split;[exact Size|split;[exact Values|]]]]].
intros c C;pose proof(Catalog c C)as Cat.
pose proof Cat as((_ & _ & Pl & _) & _).
assert(A:forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->~catalog_read_word s hp bs pl rows n bo arr c dst).
{ intros dst D E;apply(catalog_gap_excludes_word s hp bs pl rows n bo arr c dst Hp Cat);try lia;auto. }
split.
- intros off In;apply A;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros Room;apply A;unfold word_add,word_mul;rewrite !w2n_n2w.
all:change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia.
Qed.
End Qz184a.

Module Qz184b.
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

Import Qz112e Qz1306 Qz1827 Qz1837 Qz31c Qz46 Qz17e3 Qz1830.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1821 Qz183b Qz17f7 Qz10c0 Qzc7e Qzd24 Qzc2f Qzd5e.
Definition receipt_catalog_seed {F}(start first:state 64 F)bs pl rows n bo arr:=
exists pub rcs count,reached Qz1d.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
gas_cell first bo 32=Word rcs /\w2n bs+80<=w2n bo /\w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr /\
forall hp dst,w2n bo<=w2n dst ->misses_block_instances first hp bs pl rows n bo arr dst.
Theorem initialized_receipt_catalog_seed input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
receipt_catalog_seed start first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(beacon_receipt_request_order input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & rcs & req & count & Pub & Count & B' & _ & Space & End & Fields).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) B' At));subst b'.
pose proof C as((Bs & _ & _ & RL & RE & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
destruct Fields as(Bo' & _ & _ & F1).
assert(Blookup:forall k,FLOOKUP(globals first)k=FLOOKUP(globals b)k)by(intro nm;exact(f_equal(fun x=>FLOOKUP(globals x)nm)Frame)).
rewrite Blookup,Bo' in Bo;injection Bo as <-.
assert(Ceq:forall off,gas_cell first out off=gas_cell b out off)by(intro off;exact(f_equal(fun x=>gas_cell x out off)Frame)).
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(F1 56 req(or_introl eq_refl))as(_ & _ & Req).
rewrite Ceq,Req in Arr;injection Arr as <-.
destruct(F1 32 rcs(or_intror(or_introl eq_refl)))as(_ & _ & Rc).
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out0 & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(unique_beacon_call_state start b0 b (proj1 M) B0 At));subst b0.
destruct W as(_ & Owner & _);rewrite Blookup,Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(state_frame f0))(strlit "bo")=Some(ValWord out0))in Name;rewrite Fm in Name.
change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord out0))in Name;rewrite Bo' in Name;injection Name as <-.
assert(I:initial_block_tables first owner)by(change(initial_block_tables(state_frame first)owner);rewrite Frame,<-Fm;exact Initial).
exists pub,rcs,count;split;[exact Pub|split;[exact Count|split;[now rewrite Ceq|]]].
pose proof(proj1(proj2 I))as BsEnd.
split;[lia|split;[exact Space|split;[exact End|]]];intros hp dst Low.
apply(initial_block_instances_end first hp owner pl rows n out req dst);[lia|exact I|lia].
Qed.
End Qz184b.

Module Qz184c.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzcd1 Qzcd2 Qzc9a.
Import Qzcd3 Qzd20 Qzce3 Qz2ff Qz4c Qzdb.
Import Qzd25 Qz29d Qzcdb Qz6b0 Qz7f Qz4b Qz162 Qz684.
Import Qz159.
Import Qzd26 Qzc7e Qzc7d Qz10c0.
Import Qz1839 Qz1090 Qzcdc Qzd24 Qz46 Qz60f Qz31c.
Import Qz10d9 Qz183b.
Lemma from_encoded_array {F}(pub sys:state 64 F)bo txs lim:
mapped pub ->output_fields pub bo lim [(24,txs)] ->reached receipt_alloc pub sysbody sys ->
exists t rcs req count,has_word pub(strlit "ntx")count /\reached receipt_alloc pub after_request_publish t /\
reached after_request_publish t sysbody sys /\lim<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros M La Ar.
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(24,txs)] _
M ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof B as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(32,rcs);(24,txs)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair (strlit "reqs")req_args 56 after_request_publish c sys bo _ [(32,rcs);(24,txs)] _
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists t,rcs,req,n;exact(conj Ntx(conj(reached_trans _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))).
Qed.

Import Qzd28 Qzce4 Qz112e.
Theorem initialized_encoded_descriptor_arrays input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists pub b bo txs rcs req count,reached Qz1d.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz1d.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(receipt_request_allocation_order s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
assert(Tm:lower<=clock pub)by(pose proof(path_clock_bound _ _ _ _ Later);lia).
destruct(timed_transaction_array_publication start pub lower M (declaration_base _ _ _ D) U P Root Tm)
as(out & txs & c & top & C & G & Dom & Slot & Gap & Fit & H & Hi & Exact).
unfold has_word in C;rewrite Count in C;injection C as <-.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root Tm Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
assert(L:output_fields pub out(w2n top)[(24,txs)]).
{ split;[exact G|split;[lia|split;[exists top;exact(conj H(conj (N.le_refl _) Hi))|]]].
intros j x [E|[]];injection E as <- <-;split;[lia|exact(conj Dom Slot)]. }
destruct(from_encoded_array pub sys out txs _ (path_mapped _ _ _ _ M Root)L Later)
as(y & rc & reqs & c & C & Y & Next & Rc & Req & Fields2).
unfold has_word in C;rewrite Count in C;injection C as <-;rewrite Bytes in Fit,Req.
pose proof(reached_trans _ _ _ _ _ _ Root Y)as Yroot.
destruct(request_fields_reach_builder y sys out (w2n reqs+128) [(56,reqs);(32,rc);(24,txs)] (path_mapped _ _ _ _ M Yroot)
ltac:(intros off v [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia) Fields2 Next)as(b & B & LaterB & Fb).
pose proof(reached_trans _ _ _ _ _ _ Yroot B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ LaterB);lia))as Arena.
rewrite bal_site_shape in LaterB.
destruct(reach_first _ _ _ _ LaterB)as[(Bad & _)|(phrase & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ out _ _ Mb Arena Fb H)as AfterFields end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & EndPath)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl EndPath)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,out,_,rc,reqs,count;split;[exact Root|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|]]].
refine(conj EndPath(conj Gap(conj _ (conj _ AfterFields))));lia.
Qed.
End Qz184c.

Module Qz184d.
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

Import Qz112e Qz1306 Qz1827 Qz1837 Qz31c Qz46 Qz17e3 Qz1830.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1821 Qz183b Qz17f7 Qz10c0 Qzc7e Qzd24 Qzc2f Qzd5e.
Import Qz183d Qz184a Qz1849 Qz10a8 Qzd4b Qz14f7 Qz184b.
Import Qz184c Qz181d.
Definition encoded_descriptor_seed {F}(start first:state 64 F)bo arr:=
exists pub count txs rcs,reached Qz1d.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
output_fields first bo(w2n arr+128)[(56,arr);(32,rcs);(24,txs)] /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr.
Theorem first_encoded_descriptor_seed input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
encoded_descriptor_seed start first bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_encoded_descriptor_arrays input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & txs & rcs & req & cnt & Pub & Count & At' & _ & Space & Tx & Rc & Fields).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) At' At));subst b'.
assert(F:output_fields first out(w2n req+128)[(56,req);(32,rcs);(24,txs)]).
{ change(output_fields(state_frame first) out(w2n req+128)[(56,req);(32,rcs);(24,txs)]);rewrite Frame;exact Fields. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F)) 56 req (or_introl eq_refl))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
exists pub,cnt,txs,rcs;exact(conj Pub(conj Count(conj F(conj Space(conj Tx Rc))))).
Qed.
End Qz184d.

Module Qz184e.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qzcff Qz9b5 Qzd69 Qz1443 Qz1433 Qz14f7 Qz996.
Definition block_receipt_rows {F}(s:state 64 F)bs bo arr:=
forall hp items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->receipt_separated_items bo arr items.

Theorem ordinary_fresh_table_partition {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock pre ->
reached Qz1d.entry_call start Qz996.fresh_tx_call pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->
gas_cell m bo 24=gas_cell pre bo 24 /\
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
forall h os fs,List.Forall2(represents_block_row m bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row m tx)tx_rows fs ->
instance_group m h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(os++fs) ->
heap_ptr_at pre tx /\w2n arr+128<=w2n tx /\
List.Forall2(represents_block_row pre bs)(block_rows++[account_index_table])os /\
(forall r,List.In r os ->instance_ready pre tx r) /\
forall r,List.In r fs ->forall b bytes,instance_segments r b bytes ->w2n tx<=w2n b.
Proof.
intros M B U P Cut At Run ((Bs & PlLo & PlEnd & RowsMin & RowsEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _).
destruct Ix as(hp & journal & buf0 & items & r & H & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
destruct(fresh_call_block_frame start pre m lower M B At U P Cut Run)as(base & Ptr & T & Bg & Dom & Byte & Older).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
- intros tx log buf G h os fs Ob Tr Group.
pose proof G as(h' & _ & _ & _ & _ & _ & BsEnd & _ & _ & Ts & _);rewrite T in Ts;injection Ts as <-.
pose proof(block_bindings_older pre m bs hp items ltac:(lia) BsEnd Dom Older Bl)as Bm.
assert(Gm:instance_group m hp (buffer_block_regions bs pl rows n journal bo arr buf0)items).
{ refine(group_data_frame pre m hp hp _ items Gr (N.le_refl _) Dom Byte _).
intros item base len a I Seg [Left Right];pose proof(proj1(proj1 Gr item I))as Ready.
destruct(instance_span pre hp item base len Ready Seg);pose proof(proj1 Ready);unfold sourceBase in *;apply Older;lia. }
assert(Same:items=os).
{ apply(bound_instance_list_unique m hp h bs _ items os Bm Ob);intros item I.
- exact(proj1(proj1 Gm item I)).
- exact(proj1(proj1 Group item (in_or_app _ _ _ (or_introl I)))). }
subst os;split;[exact H|split;[lia|split;[exact Bl|split;[exact(fun item I=>proj1(proj1 Gr item I))|]]]].
destruct(fresh_record_geometry start pre m M B At Run)as(base & stop & Low & Next & Name & Top & Al & Size & Tables).
rewrite T in Name;injection Name as <-.
destruct(record_instances m hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)as(fresh & Bind & Ordered).
assert(Eq:fresh=fs).
{ apply(bound_instance_list_unique m stop h hp _ fresh fs Bind Tr);intros item I.
- destruct(ordered_instance_range m stop fresh _ item Ordered I)as(endp & _ & Max & Ready).
exact(instance_grow_floor m endp stop item Ready Max).
- exact(proj1(proj1 Group item (in_or_app _ _ _ (or_intror I)))). }
subst fs;intros item I b bytes Sg;destruct(ordered_instance_range m stop fresh _ item Ordered I)as(endp & Min & Max & Ready).
pose proof(proj1(instance_span m endp item b bytes Ready Sg));lia.
Qed.
Theorem ordinary_fresh_receipt_guards {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock pre ->
reached Qz1d.entry_call start Qz996.fresh_tx_call pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->block_receipt_rows pre bs bo arr ->
gas_cell m bo 24=gas_cell pre bo 24 /\
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros M B U P Cut At Run C Sep.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(Word & Partition).
split;[exact Word|]. intros tx log buf Group h os fs Bl Tr G.
destruct(Partition tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply combine_receipt_gap;[exact(Sep tx os Bind Ready)|].
intros r I b bytes Sg;pose proof(Fresh r I b bytes Sg);unfold segment_apart,receipt_region_size;left.
destruct C as(_ & (idx & hp & key & l & block & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _);lia.
Qed.
End Qz184e.

Module Qz184f.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qzcff Qz9b5 Qzd69 Qz1443 Qz1433 Qz14f7 Qz996.
Import Qz184e Qz3a6 Qz9c4.
Definition represented_rows {F}(s:state 64 F)bs (property:list table_instance->Prop):=
forall hp items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->property items.

Theorem older_block_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp (property:list table_instance->Prop):
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz9c4.older_words s t hp ->
represented_rows s bs property ->gas_cell t bo 24=gas_cell s bo 24 /\represented_rows t bs property.
Proof.
intros((_ & PlLo & PlEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _)
H Dom Byte Older Sep.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
- intros h' xs Bl' Ready.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bs.
pose proof(block_bindings_older s t bs hp items ltac:(lia) ltac:(lia) Dom Older Bl)as Bm.
assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) Dom Byte _).
intros item base len a I Seg [Left Right];pose proof(proj1(proj1 Gr item I))as R.
destruct(instance_span s hp item base len R Seg);pose proof(proj1 R);unfold sourceBase in *;apply Older;lia. }
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Sep hp items Bl (fun item I=>proj1(proj1 Gr item I))).
Qed.
Theorem older_receipt_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz9c4.older_words s t hp ->
block_receipt_rows s bs bo arr ->gas_cell t bo 24=gas_cell s bo 24 /\block_receipt_rows t bs bo arr.
Proof. exact(older_block_rows s t bs pl rows n bo arr c hp (receipt_separated_items bo arr)). Qed.

Definition segments_below (limit:word 64)(items:list table_instance):=
forall r,List.In r items ->forall b bytes,instance_segments r b bytes ->w2n b+bytes<=w2n limit.
Theorem decoder_block_floor {F}(s t:state 64 F) bs pl rows n bo arr c hp:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz9c4.older_words s t hp ->
represented_rows t bs (segments_below hp).
Proof.
intros Cat H D B Mem;refine(proj2(older_block_rows s t bs pl rows n bo arr c hp (segments_below hp) Cat H D B Mem _)).
Unshelve. intros top xs Bind Ready.
pose proof Cat as(_ & _ & (h & j & buf & items & tab & Ptr & _ & _ & _ & _ & _ & Bl & Gr & _) & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(X:xs=items).
{ apply(bound_instance_list_unique s top hp bs _ xs items Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r I)). }
subst xs;intros r I base len Seg;exact(proj2(instance_span s hp r base len (proj1(proj1 Gr r I)) Seg)).
Qed.

Theorem decoder_receipt_rows {F}(start s t:state 64 F) lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->block_receipt_rows s bs bo arr ->
gas_cell t bo 24=gas_cell s bo 24 /\block_receipt_rows t bs bo arr.
Proof.
intros M B U P Cut At Run C Sep.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(older_receipt_rows s t bs pl rows n bo arr c h C H Dom Byte Older Sep).
Qed.
End Qz184f.

Module Qz1850.
Import Base Classical.
Import words.
Import panSem.
Import Qzd6b Qz9fd Qzc2d Qz67b Qzc30 Qz183 Qz6b0.
Open Scope N_scope.

Lemma warm_pair_from_coverage {F}(s:state 64 F)hp msg first ak (stop:word 64) aa_row ak_row:
table_address aa_row=first ->table_address ak_row=ak ->w2n first+88<=w2n ak ->
table_bytes aa_row=20 ->table_stride aa_row=24 ->table_bytes ak_row=52 ->table_stride ak_row=56 ->
leaf_table_slot s msg 152 first ->leaf_table_slot s msg 160 ak ->
instance_ready s hp aa_row ->instance_ready s hp ak_row ->
apart_from(fun b len=>b=ak /\len=w2n stop-w2n ak)aa_row ->
(forall b len,instance_segments ak_row b len ->w2n b+len<=w2n stop) ->
List.Forall2(represents_block_row s msg)message_access_rows [aa_row;ak_row] /\
instance_group s hp(fun _ _=>False)[aa_row;ak_row] /\
List.NoDup(map table_address[aa_row;ak_row]) /\
forall r,List.In r[aa_row;ak_row] ->w2n first<=w2n(table_address r).
Proof.
intros Addr KeyAddr Order Width Sz KeyWidth KeySz AaSlot AkSlot A K Apart End.
assert(Ne:table_address aa_row<>table_address ak_row)by(rewrite Addr,KeyAddr;intros ->;lia).
assert(Cross:apart_from(instance_segments ak_row)aa_row).
{ intros b len d size Seg D;pose proof(proj1(instance_span s hp ak_row b len K Seg))as Begin.
rewrite KeyAddr in Begin;pose proof(End b len Seg).
destruct(Apart ak (w2n stop-w2n ak)d size (conj eq_refl eq_refl) D);unfold segment_apart;lia. }
split.
- unfold message_access_rows;constructor;[unfold represents_block_row;rewrite Addr;auto|].
constructor;[unfold represents_block_row;rewrite KeyAddr;auto|constructor].
- split.
+ split.
* intros r [<-|[<-|[]]];split;try assumption;intros b len d size [].
* intros r q [<-|[<-|[]]] [<-|[<-|[]]] N;try congruence;[exact Cross|exact(apart_instances _ _ Cross)].
+ split.
* cbn[map];constructor;[cbn[List.In];intuition congruence|constructor;[cbn[List.In];tauto|constructor]].
* intros r [<-|[<-|[]]];rewrite ?Addr,?KeyAddr;lia.
Qed.
End Qz1850.

Module Qz1851.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qz9fd Qzc2d Qz67b Qzd60 Qzd68 Qzc30 Qzd61.
Open Scope N_scope.

(* The last address insertion may allocate arrays beyond the key table.
   The two warm tables need pairwise separation, without an ordering of their arrays. *)
Lemma join_warmed_groups {F}(s:state 64 F) fence first top owns old warm:
instance_group s fence owns old ->List.NoDup(map table_address old) ->
(forall b len,owns b len ->w2n b+len<=w2n fence) ->w2n fence<=w2n first ->w2n first<=w2n top ->
instance_group s top (fun _ _=>False) warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
instance_group s top (add_interval owns fence first)(old++warm) /\List.NoDup(map table_address(old++warm)).
Proof.
intros (Old & OldPairs) NoOld Range Before After (Warm & WarmPairs) NoWarm WarmFloor.
assert(End:forall r b len,List.In r old ->instance_segments r b len ->w2n b+len<=w2n fence)
by(intros r b len I Seg;exact(proj2(instance_span s fence r b len(proj1(Old r I))Seg))).
assert(Begin:forall r b len,List.In r warm ->instance_segments r b len ->w2n first<=w2n b)
by(intros r b len I Seg;pose proof(WarmFloor r I);pose proof(proj1(instance_span s top r b len(proj1(Warm r I))Seg));lia).
assert(Cross:forall r q,List.In r old ->List.In q warm ->apart_from(instance_segments r)q).
{ intros r q I J b len d size R Q;left;pose proof(End r b len I R);pose proof(Begin q d size J Q);lia. }
split.
- split.
+ intros r Member;apply in_app_or in Member as[O|W].
* split;[exact(instance_grow_floor s fence top r(proj1(Old r O)) ltac:(lia))|].
intros b len d size [Reg|[-> ->]] Seg;[exact(proj2(Old r O)b len d size Reg Seg)|right;exact(End r d size O Seg)].
* split;[exact(proj1(Warm r W))|].
intros b len d size R Seg;left;pose proof(Begin r d size W Seg);destruct R as[R|(-> & ->)];[specialize(Range b len R)|];lia.
+ intros r q R Q Ne;apply in_app_or in R as[R|R];apply in_app_or in Q as[Q|Q].
* exact(OldPairs r q R Q Ne).
* exact(apart_instances _ _ (Cross r q R Q)).
* exact(Cross q r Q R).
* exact(WarmPairs r q R Q Ne).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr L R;apply in_map_iff in L as(r & <- & I);apply in_map_iff in R as(q & Eq & J).
specialize(End r (table_address r) 88 I ltac:(left;split;reflexivity)).
pose proof(WarmFloor q J);rewrite Eq in *;lia.
Qed.
End Qz1851.

Module Qz1852.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1851 Qzd6a Qz1822 Qz1823 Qzd77 Qzd6b Qz67b Qz9fd Qzd63 Qz889 Qzc30 Qzd62 Qzd68 Qzd64 Qz162 Qzc2d Qz14f0 Qzde7 Qzd60 Qz46 Qz6b5 Qz4b Qz6b0.
Open Scope N_scope.

Definition cold_message_rows {F}(s:state 64 F)bs tx fence:=
exists old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
forall r,List.In r(old++fresh) ->instance_ready s fence r.

Theorem own_warmed_interval_with_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm base:
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh)) ->heap_ptr_at e fence ->
heap_ptr_at site top ->aligned 3 top ->w2n top<=w2n heap_limit ->
88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
List.Forall2(represents_block_row site msg)message_access_rows warm ->
instance_group site top(fun _ _=>False)warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log builder fence first)base arr) /\ cold_message_rows site bs tx fence.
Proof.
intros builder (h & old & fresh & H & A & L & Before & End & B & T & Bl & Tr & ND & G & Bounds)
Gap Fence Top Al Hi Bo Arr Fits Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap h old fresh Bl Tr G)as ReceiptGap.
assert(Cells:forall item b len a,List.In item(old++fresh) ->instance_segments item b len ->
contained_word b len a ->memory site a=memory e a).
{ intros item b len a In Seg [Lo Up];destruct(proj1 G item In)as(Ready & Apart).
destruct(instance_span e h item b len Ready Seg)as(Begin & Stop).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len)
by(apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]).
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in *;destruct Prefix;apply Keep;lia. }
destruct(table_groups_data_frame e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G (N.le_refl _)
ltac:(pose proof(w2n_lt h);lia) ltac:(pose proof(w2n_lt h);lia) Dom Byte
ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia]) ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia])
Cells)as(BlS & TrS & Old).
assert(Range:forall b len,with_receipt_region reg base arr b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len [I|(-> & ->)];[exact(Bounds b len I)|unfold receipt_region_size;lia]. }
destruct(join_warmed_groups site h first top (with_receipt_region reg base arr)(old++fresh) warm
(extend_receipt_group site h reg _ base arr Old ReceiptGap) ND (fun b len O=>proj2(proj2(Range b len O)))
ltac:(lia) ltac:(lia) Warm Unique Low)as(Full & Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R & Apart);split;[exact R|].
intros b len d size [[O|New]|Rec] Sg;apply(Apart b len d size);try exact Sg;unfold add_interval,with_receipt_region;tauto.
- intros b len [[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len (or_intror Rec))];try lia.
Qed.








Definition warmed_message_tables {F}(site:state 64 F)(msg fence first:word 64):=
exists top warm,heap_ptr_at site top /\aligned 3 top /\w2n top<=w2n heap_limit /\
w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n top /\
List.Forall2(represents_block_row site msg)message_access_rows warm /\
instance_group site top(fun _ _=>False)warm /\List.NoDup(map table_address warm) /\
forall r,List.In r warm ->w2n first<=w2n(table_address r).
End Qz1852.

Module Qz1853.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qzd6b Qzc2d Qz66d Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qzdb Qz3 Qz2f5 Qz1 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz46 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz9fc Qz465 Qz400 Qz183 Qz191 Qz17 Qz63 Qz1290 Qzc30 Qz5f9 Qz2ff Qz3c Qz67e Qz5d4 Qz1565 Qz1b Qz60 Qz7e Qz6af Qz67a Qz19b Qz1a3 Qz5 Qz70 Qz67d Qz67b Qz9fd Qz634 Qz162 Qz9f7 Qz5c4 Qz1a2 Qz173e Qz8c Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Insertions into a table whose storage lies apart from one owned segment [lo,tab) below it. *)
Definition table_state {F}(s:state 64 F)(lo tab:word 64)size stride:=
exists hp a,heap_ptr_at s hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s hp tab size stride a /\
table_outside_segment lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride.
Definition below_owns(lo tab:word 64)(b:word 64)(len:N):=b=lo /\len=w2n tab-w2n lo.
Definition setter_family:=Eval vm_compute in fwd_iter 30(map strlit ["trap_with";"htab_set"]).
Definition setter_member f:=memb f setter_family.
Example setter_keys:writer_keys_ok setter_member decoder_catalog_globals(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma owned_to_state {F}(s:state 64 F)heap lo tab size stride:
owned_heap_table s heap tab size stride(separated_segments(below_owns lo tab)tab stride) ->heap_ptr_at s heap ->aligned 3 heap=true ->
w2n heap<=w2n heap_limit ->table_state s lo tab size stride.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Next & Two & Half & Ak & An & Ao & End)H Al Lim.
exists heap,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Lim|split]]].
- unfold table_contents;cbn[array_keys array_nodes array_order array_half array_capacity];unfold array_capacity;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;split;[exact Ready|split;[exact Next|exact Two]]]]]]].
- exact(Sep lo _ (conj eq_refl eq_refl)).
Qed.

Section Insert.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis State:table_state u lo tab size stride.

Theorem table_insert_step:
table_state t lo tab size stride /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\w2n hu<=w2n ht) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Out).
pose proof(table_contents_segments u hp tab size stride a Contents Base Str8)as Segs.
assert(Hend:w2n tab<=w2n hp)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
assert(Owns:forall b len,below_owns lo tab b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len(-> & ->);lia).
assert(Sep:forall ks ns ord cap,table_outside_segment lo(w2n tab-w2n lo)tab ks ns ord cap stride ->
separated_segments(below_owns lo tab)tab stride ks ns ord cap)by(intros ks ns ord cap O b len(-> & ->);exact O).
assert(He:heap_ptr_at e hp)by exact H.
destruct Contents as(Half & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Next & Two)]).
- destruct(first_owned_table_insert e z tab hp size stride(below_owns lo tab)kv(n2w 1)v
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a);
split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Sep _ _ _ _ Out)]]]]]]]])
Owns He Lim Me Ht Hk Hv Body)as(Hz & Own & Kept).
split;[exact(owned_to_state z hp lo tab size stride Own Hz Al Lim)|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,hp;split;[exact H|split;[exact Hz|lia]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
- destruct(insert_around_segments e z tab hp kv(n2w 1)v size stride lanes(below_owns lo tab)
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;
split;[exact(Sep _ _ _ _ Out)|split;[exact Ready|split;[exact Next|split;[exact Two|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|exact End]]]]]]]])
Owns ltac:(intros c Q;exists lo,(w2n tab-w2n lo);split;[split;reflexivity|exact(Cover c Q)])
Fit He Al Lim Base Width Str Me Ht Hk Hv Body)as((stop & Hz & Alz & Span & Own) & Kept).
split;[exact(owned_to_state z stop lo tab size stride Own Hz Alz(proj2 Span))|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,stop;split;[exact H|split;[exact Hz|exact(proj1 Span)]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
Qed.
End Insert.

(* A freshly created table: its arrays lie at or above tab, hence apart from [lo,tab). *)
Lemma created_state {F}(s:state 64 F)lo tab stop size stride:created_table s tab stop size stride ->w2n lo+24<=w2n tab ->
table_state s lo tab size stride.
Proof.
intros(H & Al & (Lo & Hi) & ks & ns & ord & half & Lay & Head & Empty & Half & Ak & An & Ao & End & _)Gap.
pose proof Lay as((R1 & R2 & R3) & K1 & K2 & _).
exists stop,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Hi|split]]].
- unfold table_contents;cbn[array_keys array_nodes array_order array_half];unfold array_capacity;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;split;[exact Lay|split;[exact Head|exact Empty]]]]]]].
- unfold table_outside_segment,segment_apart;cbn[array_keys array_nodes array_order];lia.
Qed.

(* The precompile warming loop over table_state: 18 insertions of precompile_addrs + i*20. *)
Definition warm_effect {F}(lo tab:word 64)(s t:state 64 F):=
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory t a=memory s a) /\
(exists hs ht,heap_ptr_at s hs /\heap_ptr_at t ht /\w2n hs<=w2n ht) /\
memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Lemma warm_effect_trans {F}lo tab(s u t:state 64 F):warm_effect lo tab s u ->warm_effect lo tab u t ->warm_effect lo tab s t.
Proof.
intros(M1 & (h1 & h2 & A1 & B1 & C1) & D1 & E1 & G1 & K1)(M2 & (h3 & h4 & A2 & B2 & C2) & D2 & E2 & G2 & K2).
split;[intros a I;rewrite(M2 a I);exact(M1 a I)|split;[|split;[congruence|split;[congruence|split;[congruence|intros k In;rewrite(K2 k In);exact(K1 k In)]]]]].
unfold heap_ptr_at in *;rewrite B1 in A2;injection A2 as <-;exists h1,h4;split;[exact A1|split;[exact B2|lia]].
Qed.

Section Precompiles.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->query_words(base+n2w(j*20))%w 20 a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.





End Precompiles.

(* A generic warming loop: while g { htab_set(x, K, 1); i = i + 1 } over table_state. *)
Definition warm_body(x i:varname)(key:exp 64):prog 64:=
Seq(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)])(Assign Local i(increment i(n2w 1))).
Section WarmLoop.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
(* the counter is the only local the loop changes, and the owned segment stays as at s0 *)
Definition warm_frame(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0 /\
FLOOKUP(globals s)precompile_global=FLOOKUP(globals s0)precompile_global.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frame s ->has_word s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frame s ->has_word s i(n2w j) ->j<bound ->
exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64 /\
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.






End WarmLoop.

Import alignment.
(* Query words of a key inside an aligned segment [lo,tab). *)
Lemma query_in_segment(lo tab kv:word 64)size:aligned 3 lo=true ->aligned 3 tab=true ->w2n lo<=w2n kv ->w2n kv+size<=w2n tab ->
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Proof.
intros Al At L R a(j & J & ->);unfold contained_word.
rewrite(query_cell_address kv size j)by(pose proof(w2n_lt tab);lia).
apply aligned_w2n in Al,At;change(N.pow 2 3)with 8 in Al,At.
pose proof(N.div_mod(w2n lo)8 ltac:(lia))as Dl;pose proof(N.div_mod(w2n tab)8 ltac:(lia))as Dt.
pose proof(N.div_mod(w2n kv+j)8 ltac:(lia))as Dk;pose proof(N.mod_lt(w2n kv+j)8 ltac:(lia))as Mk.
rewrite Al in Dl;rewrite At in Dt;lia.
Qed.

Local Abbreviation full:=(transaction_after_fresh false).
Definition sender_insert:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "aa");Var Local(strlit "sender");panLang.Const(n2w 1)].
Definition address_key:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Definition address_guard:exp 64:=Cmp Less(Var Local(strlit "i"))(Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)]).
Definition address_loop:=While address_guard(warm_body(strlit "aa")(strlit "i")address_key).
Definition reset_index:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition ak_node:=Eval vm_compute in match aa_cont with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r)))))))=>r|_=>panLang.Skip end.
Example aa_cont_shape:aa_cont=Seq panLang.Skip(Seq sender_insert(Seq panLang.Skip(Seq reset_index(Seq warm_loop(Seq reset_index
(Seq address_loop(Seq panLang.Skip ak_node))))))).
Proof. vm_compute;reflexivity. Qed.

Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_seq_r {F}root(st0:state 64 F)mk target(u:state 64 F)a b s:reached root st0(Seq a b)s ->caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid /\reached root st0 b mid.
Proof.
intros Q P Mk;destruct(path_seq mk target u a b s P Mk)as(mid & E & R).
exists mid;split;[exact E|split;[exact R|exact(reached_child _ _ _ _ _ _ Q(seq_right_run _ _ _ _ E))]].
Qed.

(* The level-2 walk: from the state after the aa constructor to the ak binding. *)
Section Level2.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation lo:=sponge_frontier.
Variables (tab:word 64).
Hypothesis Tlo:w2n h0<=w2n tab.



End Level2.

Lemma small_lt_warm i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Example warm_loop_body:warm_loop=While warm_guard(warm_body(strlit "aa")(strlit "i")precompile_key).
Proof. vm_compute;reflexivity. Qed.
Example warm_bodies_bytes:ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")precompile_key)=true /\
ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")address_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma skip_run {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intros E;injection E as <-;reflexivity. Qed.



(* the catalog block bs..bs+80 lies above sponge_frontier and below h0 *)
Lemma frontier_gap {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
w2n sponge_frontier+80<=w2n h0.
Proof.
intros H0 Lh Im(c0 & C0)Sp.
assert(R0:catalog_read_word m h0 bs pl rows n bo arr c0 bs)by(apply read_block;unfold contained_word;lia).
pose proof(Sp c0 _ C0 R0)as L0;pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R0)as B0.
pose proof(w2n_lt h0)as Th.
change(w2n heap_limit)with 2952790016 in Lh.
assert(W:w2n(n2w(w2n bs+72):word 64)=w2n bs+72)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(R1:catalog_read_word m h0 bs pl rows n bo arr c0(n2w(w2n bs+72)))by(apply read_block;unfold contained_word;rewrite W;lia).
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R1)as B1;rewrite W in B1;lia.
Qed.

Lemma eval_cmp_less {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp Less e1 e2)=Some(ValWord(if word_lt a b then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
(* frozen kept by a warming step over any segment [lo',tab') that contains the protected catalog words *)
Lemma frozen_warm_gen {F}(m:state 64 F)h0 bo arr pl rows n bs cells lo' tab'(u t:state 64 F):
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo'<=w2n a) ->w2n h0<=w2n tab' ->
frozen bo arr pl rows n bs cells m h0 u ->mapped u ->be u=be m ->warm_effect lo' tab' u t ->mapped t ->
(exists ht,heap_ptr_at t ht /\w2n ht<=w2n heap_limit) ->frozen bo arr pl rows n bs cells m h0 t.
Proof.
intros H0 Im Sp Tlo Pu Mu Bu(Keep & (hu & ht & Hu & Ht & Le) & Dom & Byte & Code & Keys)Mt(ht' & Ht' & Lim).
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu' & Hu' & Lo' & _) & _).
unfold heap_ptr_at in Hu,Hu',Ht,Ht';rewrite Hu in Hu';injection Hu' as <-;rewrite Ht in Ht';injection Ht' as <-.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu Mt ltac:(rewrite Byte;exact Bu)).
- exists ht;split;[exact Ht|lia].
- intros c(cc & Hc & Rd);apply Keep;unfold contained_word.
pose proof(Sp cc c Hc Rd);pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd);lia.
- exact Keys.
Qed.
Lemma aligned_88:aligned 3(n2w 88:word 64)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation lo:=(n2w 88:word 64).
(* LEVEL2 walk: sender insert, precompile loop, address loop, up to the ak binding. *)



(* The ak binding and its continuation up to the empty allocation. *)
Definition ak_cont:=match ak_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition key_entry:exp 64:=Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 52)]].
Definition key_guard:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nkeys")).
Definition key_loop:=While key_guard(warm_body(strlit "ak")(strlit "i")key_entry).
Definition empty_node:=Eval vm_compute in match ak_cont with Seq _(Seq _(Seq _ r))=>r|_=>panLang.Skip end.
Example ak_node_shape:ak_node=DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 8)ak_cont.
Proof. vm_compute;reflexivity. Qed.
Example ak_cont_shape:ak_cont=Seq reset_index(Seq key_loop(Seq panLang.Skip empty_node)).
Proof. vm_compute;reflexivity. Qed.
Example key_body_bytes:ordinary_with_bytes(warm_body(strlit "ak")(strlit "i")key_entry)=true.
Proof. vm_compute;reflexivity. Qed.

(* A table state whose storage ends below a fixed address B. *)
Definition table_state_in {F}(s:state 64 F)(lo tab:word 64)size stride(B:word 64):=
exists hp a,heap_ptr_at s hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s hp tab size stride a /\
table_outside_segment lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride /\
forall b len,array_segments tab stride a b len ->w2n b+len<=w2n B.
Lemma state_in_of {F}(s:state 64 F)lo tab size stride B:table_state s lo tab size stride ->sourceBase<=w2n tab ->8<=stride ->
heap_ptr_at s B ->table_state_in s lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out)Base Str Hb.
unfold heap_ptr_at in H,Hb;rewrite H in Hb;injection Hb as <-.
exists hp,a;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact Ct|split;[exact Out|]]]]].
intros b len S;exact(proj2(proj2(table_contents_segments s hp tab size stride a Ct Base Str b len S))).
Qed.


Lemma state_in_frame {F}(s t:state 64 F)lo tab size stride lanes B:table_state_in s lo tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->table_key_width size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,heap_ptr_at s hs ->exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n heap_limit) ->
(forall c,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->table_state_in t lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(table_contents_frame s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(table_contents_segments s hp tab size stride a Ct Base Str b n S)as(B88 & _ & _).
pose proof(End b n S);apply Keep;lia.
Qed.

(* LEVEL3, first part: the ak constructor and the key loop, up to the empty allocation. *)






(* An insertion with an arbitrary family of owned segments apart from the table storage. *)
Section InsertOwns.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(tab kv:word 64)(size stride lanes:N)(owns:word 64->N->Prop).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis State:exists hp a,heap_ptr_at u hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents u hp tab size stride a /\
forall b len,owns b len ->table_outside_segment b len tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Hypothesis Cover:forall a,query_words kv size a ->exists b len,owns b len /\contained_word b len a.

Theorem table_insert_owns_contents:
(exists stop new,heap_ptr_at t stop /\table_contents t stop tab size stride new /\segments_avoid owns tab stride new) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Ow).
assert(Owns:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)by(intros b len O;exact(proj2(Ow b len O))).
assert(Sep:separated_segments owns tab stride(array_keys a)(array_nodes a)(array_order a)(array_capacity a))
by(intros b len O;exact(proj1(Ow b len O))).
assert(He:heap_ptr_at e hp)by exact H.
destruct(insert_table_contents e z hp tab size stride lanes a owns kv(n2w 1)v Contents Sep Owns Cover Fit He Al Lim Base Width Str Me Ht Hk Hv Body)
as(stop & new & Hz & Alz & Span & New & Apart & Kept).
split;[exists stop,new;exact(conj Hz(conj New Apart))|].
split;[exact Kept|split;[exists hp,stop;exact(conj H(conj Hz(conj Alz Span)))|]].
split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]].
Qed.

Theorem table_insert_owns:
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof using All. exact(proj2 table_insert_owns_contents). Qed.
End InsertOwns.

(* LEVEL4 helpers: alloc calls keep memory and give an aligned frontier; word stores change one word. *)
Lemma aligned_heap_next p n:aligned 3(heap_next p n)=true.
Proof. unfold heap_next;apply aligned_align. Qed.
Lemma alloc_call_frame {F}(u t:state 64 F)args b ls rt v:code u=guest_table ->
Qz7e.entry_call u(strlit "alloc")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->
exists p nb,heap_ptr_at u p /\extra.OPT_MMAP(eval u)args=Some[ValWord nb] /\v=ValWord p /\memory t=memory u /\
memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) /\heap_ptr_at t(heap_next p nb) /\
(w2n p<=w2n heap_limit ->w2n p+w2n nb<=w2n(heap_next p nb)) /\w2n(heap_next p nb)<=w2n heap_limit.
Proof.
intros C(vs & Av & L & _)Run.
pose proof L as L';rewrite C in L'.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L')as(nb & -> & Ln & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock u))t nb v C ltac:(unfold has_word;exact Ln)Run)as(p & Hp & Room & Lim & -> & Mem & Glob).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists p,nb;split;[exact Hp|split;[exact Av|split;[reflexivity|split;[exact Mem|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Run)|]]]]]]].
split;[intros k K;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]|].
split;[unfold heap_ptr_at;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact Room|exact Lim].
Qed.
Lemma word_store {F}(u t:state 64 F)a e dst w:evaluate(panLang.Store a e,u)=(None,t) ->
eval u a=Some(ValWord dst) ->eval u e=Some(ValWord w) ->
(forall c,c<>dst ->memory t c=memory u c) /\memory t dst=panSem.Word w /\pred_set.IN dst(memaddrs u) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run A E;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,E in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)))as[In|];[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
split;[intros c Nc;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact In|repeat split].
Qed.

Definition empty_cont:=match empty_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition if_piece:=Eval vm_compute in match empty_cont with Seq a _=>a|_=>panLang.Skip end.
Definition creation_branch:=Eval vm_compute in match if_piece with If _ a _=>a|_=>panLang.Skip end.
Definition call_branch:=Eval vm_compute in match if_piece with If _ _ b=>b|_=>panLang.Skip end.
Definition recipient_guard:exp 64:=Cmp asm.Equal(panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 152)]))(panLang.Const(n2w 0)).
Definition m_store(off:N)(e:exp 64):prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])e.
Definition final_set:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "aa");panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]);panLang.Const(n2w 1)].
Definition invoke_tail:=Eval vm_compute in match empty_cont with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r))))))=>r|_=>panLang.Skip end.
Example empty_node_shape:empty_node=DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]empty_cont.
Proof. vm_compute;reflexivity. Qed.
Example empty_cont_shape:empty_cont=Seq if_piece(Seq panLang.Skip(Seq(m_store 136(panLang.Const(n2w 1)))(Seq final_set(Seq panLang.Skip
(Seq(m_store 152(Var Local(strlit "aa")))(Seq(m_store 160(Var Local(strlit "ak")))invoke_tail)))))).
Proof. vm_compute;reflexivity. Qed.
Example if_piece_shape:if_piece=If recipient_guard creation_branch call_branch.
Proof. vm_compute;reflexivity. Qed.
Example invoke_tail_marked:process_message_binding invoke_tail=true.
Proof. vm_compute;reflexivity. Qed.

Lemma load_value {F}(s:state 64 F)e a w:eval s e=Some(ValWord a) ->pred_set.IN a(memaddrs s) ->memory s a=panSem.Word w ->
eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros E D M;cbn[eval];rewrite E;cbn[mem_load mem_load_f is_wf_shape ValWord].
destruct(classical_dec(pred_set.IN a(memaddrs s)))as[_|N0];[rewrite M;reflexivity|contradiction].
Qed.
Example heap_not_catalog:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))decoder_catalog_globals=false.
Proof. vm_compute;reflexivity. Qed.
Lemma catalog_not_heap k:List.In k decoder_catalog_globals ->k<>strlit "heap_ptr".
Proof.
intros In E;subst k;pose proof heap_not_catalog as H.
assert(B:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))decoder_catalog_globals=true)
by(apply existsb_exists;exists(strlit "heap_ptr");split;[exact In|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
(* a store into the m record at offset off changes exactly one word *)
Lemma m_store_frame {F}(u t:state 64 F)off e mv:evaluate(m_store off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall v,eval u e=Some v ->exists w,v=ValWord w) ->
exists w,eval u e=Some(ValWord w) /\(forall c,c<>(mv+n2w off)%w ->memory t c=memory u c) /\memory t(mv+n2w off)%w=panSem.Word w /\
pred_set.IN(mv+n2w off)%w(memaddrs u) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run Lm Wd.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(increment_eval u(strlit "m")mv(n2w off)Lm).
pose proof Run as Run';unfold m_store in Run';rewrite evaluate_eqn in Run';cbn[evaluate_body]in Run';rewrite A in Run'.
destruct(eval u e)as[v|]eqn:E;[|discriminate Run'].
destruct(Wd v eq_refl)as(w & ->).
exists w;split;[reflexivity|exact(word_store u t _ e _ w Run A E)].
Qed.

(* chains of stores into the m record *)
Fixpoint m_chain(l:list(N*exp 64)):prog 64:=match l with
|[]=>panLang.Skip |[(o,e)]=>m_store o e |(o,e)::r=>Seq(m_store o e)(m_chain r) end.
Definition word_exp(e:exp 64):=match e with panLang.Const _|panLang.Load One _|Var Local _=>true|_=>false end.
Definition tx_load(k:N):exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w k)]).
Definition call_stores:=[(32,tx_load 152);(88,tx_load 192);(96,tx_load 200);(112,Var Local(strlit "empty"));(120,panLang.Const(n2w 0));(104,tx_load 152)].
Definition creation_stores:=[(32,Var Local(strlit "ct"));(88,Var Local(strlit "empty"));(96,panLang.Const(n2w 0));(112,tx_load 192);(120,tx_load 200);(104,panLang.Const(n2w 0))].
Example call_branch_shape:call_branch=m_chain call_stores.
Proof. vm_compute;reflexivity. Qed.
Definition creation_call:prog 64:=panLang.Call(Some(None,None))(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")].
Example creation_branch_shape:creation_branch=DecCall(strlit "sa")One(strlit "get_account")[Var Local(strlit "sender")]
(DecCall(strlit "ct")One(strlit "alloc")[panLang.Const(n2w 24)](Seq creation_call(m_chain creation_stores))).
Proof. vm_compute;reflexivity. Qed.

Lemma m_chain_frame {F}l(u t:state 64 F)mv:evaluate(m_chain l,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)l ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
(forall c,(forall o e,List.In(o,e)l ->c<>(mv+n2w o)%w) ->memory t c=memory u c) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
revert u;induction l as[|[o e]r IH];intros u Run Lm Wd.
- cbn[m_chain]in Run;apply skip_run in Run;subst t;repeat split;intros;reflexivity.
- destruct r as[|p r'].
+ cbn[m_chain]in Run;destruct(m_store_frame u t o e mv Run Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
split;[intros c N;apply K;exact(N o e(or_introl eq_refl))|exact(conj L(conj G(conj D(conj B C))))].
+ change(m_chain((o,e)::p::r'))with(Seq(m_store o e)(m_chain(p::r')))in Run.
destruct(seq_done _ _ _ _ Run)as(x & E1 & E2).
destruct(m_store_frame u x o e mv E1 Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
destruct(IH x E2 ltac:(rewrite L;exact Lm)ltac:(intros o' e' In s v Ls;rewrite L in Ls;exact(Wd o' e'(or_intror In)s v Ls)))as(K' & L' & G' & D' & B' & C').
split;[intros c N;rewrite(K' c ltac:(intros o' e' In;exact(N o' e'(or_intror In))));apply K;exact(N o e(or_introl eq_refl))|].
split;[congruence|split;[congruence|split;[congruence|split;congruence]]].
Qed.
Lemma m_chain_last_literal {F}prefix off literal (u t:state 64 F)mv:
let stores:=prefix++[(off,panLang.Const literal)] in
evaluate(m_chain stores,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)stores ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
memory t(mv+n2w off)%w=panSem.Word literal.
Proof.
revert u;induction prefix as[|[o e] rest IH];intros u stores Run Name Wd.
- destruct(m_store_frame u t off (panLang.Const literal) mv Run Name (fun v E=>Wd _ _ (or_introl eq_refl) u v eq_refl E))
as(w & E & _ & Put & _);cbn[eval]in E;injection E as <-;exact Put.
- assert(Shape:m_chain stores=Seq(m_store o e)(m_chain(rest++[(off,panLang.Const literal)])))by(destruct rest;reflexivity).
rewrite Shape in Run.
destruct(seq_done _ _ _ _ Run)as(x & Put & Tail).
destruct(m_store_frame u x o e mv Put Name(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & _ & _ & _ & L & _).
apply(IH x Tail);[rewrite L;exact Name|].
intros o' e' In y v Ly E;apply(Wd o' e'(or_intror In)y v);[now rewrite <-L|exact E].
Qed.
(* the first store of a chain at offset 32 fixes the word m+32 *)
Lemma m_chain_head {F}e r(u t:state 64 F)mv:evaluate(m_chain((32,e)::r),u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e',List.In(o,e')((32,e)::r) ->forall(s:state 64 F)v,locals s=locals u ->eval s e'=Some v ->exists w,v=ValWord w) ->
(forall o e',List.In(o,e')r ->(mv+n2w 32)%w<>(mv+n2w o)%w) ->
exists w,eval u e=Some(ValWord w) /\memory t(mv+n2w 32)%w=panSem.Word w /\pred_set.IN(mv+n2w 32)%w(memaddrs u).
Proof.
intros Run Lm Wd Ne;destruct r as[|p r'].
- cbn[m_chain]in Run;destruct(m_store_frame u t 32 e mv Run Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & _).
exists w;exact(conj Ew(conj M D)).
- change(m_chain((32,e)::p::r'))with(Seq(m_store 32 e)(m_chain(p::r')))in Run.
destruct(seq_done _ _ _ _ Run)as(x & E1 & E2).
destruct(m_store_frame u x 32 e mv E1 Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & L & _).
destruct(m_chain_frame(p::r')x t mv E2 ltac:(rewrite L;exact Lm)
ltac:(intros o e' In s v Ls;rewrite L in Ls;exact(Wd o e'(or_intror In)s v Ls)))as(K & _).
exists w;split;[exact Ew|split;[rewrite(K _ Ne);exact M|exact D]].
Qed.

(* with the owned segment starting at 88, the table storage lies at or above tab *)
Lemma state_in_frame_above {F}(s t:state 64 F)tab size stride lanes B:table_state_in s(n2w 88)tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->table_key_width size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,heap_ptr_at s hs ->exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n heap_limit) ->
(forall c,w2n tab<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->table_state_in t(n2w 88)tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(table_contents_frame s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(table_contents_segments s hp tab size stride a Ct Base Str b n S)as(B88 & N24 & _).
pose proof(End b n S)as Eb.
assert(Tb:w2n tab<=w2n b).
{ unfold table_outside_segment,segment_apart in Out;rewrite W88 in Out.
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
destruct Out as(O1 & O2 & O3 & O4);[lia|destruct O2;lia|destruct O3;lia|destruct O4;lia]. }
apply Keep;lia.
Qed.
Lemma off_word(mv:word 64)o:w2n mv+o<dimword 64 ->w2n(mv+n2w o)%w=w2n mv+o.
Proof. intros B;exact(frame_slot_offset mv o B). Qed.

(* the call branch: six stores into m, the first writes the tx+152 pointer to m+32 *)
Lemma call_branch_run {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)r ev:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->eval s6(tx_load 152)=Some(ValWord r) ->
evaluate(call_branch,s6)=(None,s7) ->
(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell s7 mv field=gas_cell s6 mv field) /\(forall x,w2n x<w2n mv ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\locals s7=locals s6 /\globals s7=globals s6 /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->memory s7 c=memory s6 c) /\memory s7(mv+n2w 32)%w=panSem.Word r /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im M6 B6 P6 Lm Le Hm Mt Er Run;rewrite call_branch_shape in Run.
pose proof(w2n_lt tab)as Tt.
assert(Wd:forall o e,List.In(o,e)call_stores ->forall(s:state 64 F)v,locals s=locals s6 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[call_stores List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(scalar_load_word s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Le in Ev;injection Ev as <-;eauto|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(m_chain_frame call_stores s6 s7 mv Run Lm Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl call_stores) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[call_stores List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
destruct(m_chain_head(tx_load 152)(List.tl call_stores)s6 s7 mv Run Lm Wd Ne)as(w & Ew & Mw & Dw).
rewrite Er in Ew;injection Ew as <-.
assert(Far:forall c,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)call_stores ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[call_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite off_word in Out by lia;lia. }
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as C6.
assert(M7:mapped s7)by(split;[rewrite C;exact(proj1 M6)|rewrite D;exact(proj2 M6)]).
assert(B7:be s7=be m)by(rewrite B;exact B6).
split.
{ intros field Small;unfold gas_cell;apply K;intros o e In E;cbn[call_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
split;[intros x X;apply K,Far;left;exact X|].
split;[apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s6 s7 C6 M7 B7 G);
intros a A;apply K,Far;left;lia|].
split;[exact M7|split;[exact B7|split;[exact L|split;[exact G|split;[exact D|split;[|split;[exact Mw|exact Dw]]]]]]].
intros c Tc;apply K,Far;right;lia.
Qed.

Lemma bind_run {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,Qz7e.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var k v(set_locals(locals s)z))=(None,last) /\t=leave_local s last k.
Proof.
intros Run;destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & last & Edge & Body & ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[eassumption|reflexivity]]].
Qed.
Lemma leave_local_other {F}(s t:state 64 F)k y:k<>y ->FLOOKUP(locals(leave_local s t k))y=FLOOKUP(locals t)y.
Proof. intros N;unfold leave_local;cbn[set_locals locals];rewrite res_var_lookup;destruct(decide(k=y));[contradiction|reflexivity]. Qed.
Definition creation_call_at {F}(m:state 64 F)h0 bo arr pl rows n bs cells (u:state 64 F)(minimum:N):=
forall(t:state 64 F)b ls rt v,Qz7e.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->minimum<=clock t ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,heap_ptr_at u hu ->aligned 3 hu=true ->w2n hu<=w2n heap_limit ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").

Definition creation_frame {F}(m:state 64 F)h0 bo arr pl rows n bs cells:=
forall(u t:state 64 F)b ls rt v,Qz7e.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,heap_ptr_at u hu ->aligned 3 hu=true ->w2n hu<=w2n heap_limit ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").




(* the creation branch: get_account (explicit frame), ct = alloc(24), compute_contract_address, six stores with m+32 := ct *)
Definition creation_lookup_word {F}(s:state 64 F) minimum (x:word 64):=
forall(t:state 64 F)b ls rt v,Qz7e.entry_call s(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->minimum<=clock t ->
forall hp,heap_ptr_at s hp ->aligned 3 hp=true ->w2n hp<=w2n heap_limit ->w2n x+8<=w2n hp ->memory t x=memory s x.

Lemma creation_branch_words {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)ev H6 st pad minimum:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
creation_call_at m h0 bo arr pl rows n bs cells s6 minimum ->minimum<=clock s7 ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->w2n sponge_frontier<=w2n h0 ->
heap_ptr_at s6 H6 ->aligned 3 H6=true ->w2n H6<=w2n heap_limit ->keccak_scratch_layout s6 st pad sponge_frontier ->
evaluate(creation_branch,s6)=(None,s7) ->
gas_cell s7 mv 104=panSem.Word(n2w 0) /\
(forall field,(field<=24 \/ field=40 \/ field=48) ->w2n mv+56<=w2n H6 ->gas_cell s7 mv field=gas_cell s6 mv field) /\
(forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h0 ->creation_lookup_word s6 minimum x ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\
(forall y,y<>strlit "sa" ->y<>strlit "ct" ->FLOOKUP(locals s7)y=FLOOKUP(locals s6)y) /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
(exists H7 ctv,heap_ptr_at s7 H7 /\aligned 3 H7=true /\aligned 3 ctv=true /\w2n H6<=w2n ctv /\w2n ctv+24<=w2n H7 /\w2n H7<=w2n heap_limit /\
memory s7(mv+n2w 32)%w=panSem.Word ctv) /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im Sp GA Cut M6 B6 P6 Lm Le Hm Mt Fh Hs6 Al6 Li6 Lay Run.
pose proof(w2n_lt tab)as Tt.
assert(H6lo:w2n h0<=w2n H6).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as(_ & _ & (q & Q & Ql & _) & _).
unfold heap_ptr_at in Q,Hs6;rewrite Hs6 in Q;injection Q as <-;exact Ql. }
rewrite creation_branch_shape in Run.
destruct(bind_run _ _ _ _ _ s6 s7 Run)as(b1 & ls1 & rt1 & v1 & u1 & last & En1 & Ev1 & Inner & ->).
destruct(GA u1 b1 ls1 rt1 v1 En1 Ev1 ltac:(pose proof(evaluate_clock _ _ _ _ Inner) as Time;change(clock last<=clock u1)in Time;exact(N.le_trans _ _ _ Cut Time)) M6 B6 P6 H6 Hs6 Al6 Li6)as(Pu1 & Ku1 & (h1 & Hh1 & Ah1 & Lo1 & Hi1) & Du1 & Bu1 & Ks1 & Kp1).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in *.
assert(Men:mapped en)by exact(mapped_preserved _ _ _ _ Ev1(M6:mapped(set_locals ls1(dec_clock s6)))).
assert(Ben:be en=be m)by(unfold en;cbn[set_var set_locals be];rewrite Bu1;exact B6).
assert(Pen:frozen bo arr pl rows n bs cells m h0 en)by(apply(frozen_same bo arr pl rows n bs cells m h0 u1 en);[reflexivity|exact Pu1]).
assert(Hen:heap_ptr_at en h1)by exact Hh1.
destruct(bind_run _ _ _ _ _ en last Inner)as(b2 & ls2 & rt2 & v2 & u2 & last2 & En2 & Ev2 & Tail & ->).
destruct(alloc_call_frame en u2 _ b2 ls2 rt2 v2(proj1 Men)En2 Ev2)as(p & nb & Hp & Av & -> & Mu2 & Du2 & Bu2 & Cu2 & Gu2 & Hn2 & Room & Lim2).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp,Hen;rewrite Hen in Hp;injection Hp as <-.
set(en2:=set_var(strlit "ct")(ValWord h1)(set_locals(locals en)u2))in *.
assert(Men2:mapped en2)by(split;[exact(eq_trans Cu2(proj1 Men))|exact(eq_trans Du2(proj2 Men))]).
assert(Ben2:be en2=be m)by(unfold en2;cbn[set_var set_locals be];rewrite Bu2;exact Ben).
assert(Ghk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en2)k=FLOOKUP(globals en)k)by exact Gu2.
assert(He2:heap_ptr_at en2(heap_next h1(n2w 24)))by exact Hn2.
assert(Pen2:frozen bo arr pl rows n bs cells m h0 en2).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 en Men Ben Pen)as Cen.
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 en en2 h1 Cen Hen Men2 Ben2).
- exists(heap_next h1(n2w 24));split;[exact He2|split;[change(w2n heap_limit)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia|exact Lim2]].
- intros a _;unfold en2;cbn[set_var set_locals memory];rewrite Mu2;reflexivity.
- intros k In;exact(Ghk k(catalog_not_heap k In)). }
destruct(seq_done _ _ _ _ Tail)as(y1 & Ec & Es).
assert(Lct:FLOOKUP(locals en2)(strlit "ct")=Some(ValWord h1))
by(unfold en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lay2:keccak_scratch_layout en2 st pad sponge_frontier).
{ destruct Lay as(Ks & Kp & Rest);split;[|split;[|exact Rest]].
- rewrite(Ghk(strlit "keccak_st")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_st")=Some(ValWord st));rewrite Ks1;exact Ks.
- rewrite(Ghk(strlit "keccak_pad")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_pad")=Some(ValWord pad));rewrite Kp1;exact Kp. }
pose proof(call_clock_nonzero _ _ _ _ _ Ec)as Ck.
destruct(ordinary_call_exit _ _ _ _ _ Ec Logic.I)as(vs3 & b3 & ls3 & rt3 & v3 & z3 & Args3 & L3 & Body3 & _ & Ey1).
assert(Ent3:Qz7e.entry_call en2(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")]b3 ls3 rt3)
by(exists vs3;exact(conj Args3(conj L3 Ck))).
assert(H2lim:w2n h1+24<=w2n(heap_next h1(n2w 24)))
by(change(w2n heap_limit)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia).
destruct(contract_keep en2 z3 _ b3 ls3 rt3 v3 st pad(heap_next h1(n2w 24))(fun a=>w2n sponge_frontier<=w2n a /\w2n a+8<=w2n h1)
(proj1 Men2)Ent3 Lay2 He2 Lim2 ltac:(intros a(A & _);exact A)ltac:(intros a(_ & A);lia)
ltac:(intros vs o Av No;rewrite(out_dest en2(strlit "ct")_ _ h1 vs o Lct Av No);
split;[change(w2n heap_limit)with 2952790016 in Hi1;change(dimword 64)with 18446744073709551616;lia|intros a(_ & A);exact A])
Body3)as(Kept3 & Hz3).
assert(Fn3:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men2)Fn3 L3)in Body3.
pose proof(writer_keys writer_member _ guestFn_compute_contract_address en2 z3 ls3 _(proj1 Men2)contract_keys Body3)as K3.
destruct(evaluate_invariants _ _ _ _ Body3)as(D3 & _ & B3 & _).
subst y1.
set(y1:=set_locals(locals en2)z3)in *.
assert(My1:mapped y1)by exact(mapped_preserved _ _ _ _ Body3(Men2:mapped(set_locals ls3(dec_clock en2)))).
assert(By1:be y1=be m)by(unfold y1;cbn[set_locals be];rewrite B3;exact Ben2).
assert(Py1:frozen bo arr pl rows n bs cells m h0 y1).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 en2 Men2 Ben2 Pen2)as Ce2.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells en2 y1 Ce2 My1 By1).
- exists(heap_next h1(n2w 24));split;[exact Hz3|].
pose proof Ce2 as(_ & _ & (q & Q & Ql & _) & _);unfold heap_ptr_at in Q,He2;rewrite He2 in Q;injection Q as <-;split;[exact Ql|exact Lim2].
- intros a(c & Hc & Rd);unfold y1;cbn[set_locals memory];apply Kept3;split;[exact(Sp c a Hc Rd)|].
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd);lia.
- exact K3. }
assert(Ly1:locals y1=locals en2)by reflexivity.
assert(Lmy:FLOOKUP(locals y1)(strlit "m")=Some(ValWord mv))
by(rewrite Ly1;unfold en2;rewrite set_var_key by discriminate;unfold en;cbn[set_locals locals];rewrite set_var_key by discriminate;exact Lm).
assert(Ley:FLOOKUP(locals y1)(strlit "empty")=Some(ValWord ev))
by(rewrite Ly1;unfold en2;rewrite set_var_key by discriminate;unfold en;cbn[set_locals locals];rewrite set_var_key by discriminate;exact Le).
assert(Wd:forall o e,List.In(o,e)creation_stores ->forall(s:state 64 F)v,locals s=locals y1 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[creation_stores List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(scalar_load_word s _ v Ev)
|cbn[eval]in Ev;rewrite Ls,Ly1,Lct in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;rewrite Ls,Ley in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(m_chain_frame creation_stores y1 last2 mv Es Lmy Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl creation_stores) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[creation_stores List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
destruct(m_chain_head(Var Local(strlit "ct"))(List.tl creation_stores)y1 last2 mv Es Lmy Wd Ne)as(w & Ew & Mw & Dw).
cbn[eval]in Ew;rewrite Ly1,Lct in Ew;injection Ew as <-.
assert(Far:forall c:word 64,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)creation_stores ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[creation_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite off_word in Out by lia;lia. }
assert(Mlast:mapped last2)by(split;[rewrite C;exact(proj1 My1)|rewrite D;exact(proj2 My1)]).
assert(Blast:be last2=be m)by(rewrite B;exact By1).
assert(Plast:frozen bo arr pl rows n bs cells m h0 last2).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 y1 My1 By1 Py1)as Cy.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 y1 last2 Cy Mlast Blast G).
intros a A;apply K,Far;left;lia. }
assert(Dy:memaddrs y1=memaddrs s6)by(transitivity(memaddrs en2);[exact D3|transitivity(memaddrs en);[exact Du2|exact Du1]]).
split.
{ exact(m_chain_last_literal (List.firstn 5 creation_stores) 104 (n2w 0) y1 last2 mv Es Lmy Wd). }
split.
{ intros field Small Fit;unfold gas_cell;cbn[leave_local set_locals memory].
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply off_word;lia).
rewrite K by(intros o e In E;cbn[creation_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
unfold y1;cbn[set_locals memory];rewrite(Kept3 (mv+n2w field)%w ltac:(split;lia)).
unfold en2;cbn[set_var set_locals memory];rewrite Mu2;apply Ku1;lia. }
split.
{ intros x Floor Below Lookup;cbn[leave_local set_locals memory].
rewrite(K x(Far x ltac:(left;lia)));unfold y1;cbn[set_locals memory].
rewrite(Kept3 x ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2.
refine(Lookup u1 b1 ls1 rt1 v1 En1 Ev1 _ H6 Hs6 Al6 Li6 ltac:(lia));pose proof(evaluate_clock _ _ _ _ Inner) as Time;
change(clock last2<=clock u1)in Time;change(minimum<=clock last2)in Cut;lia. }
split;[apply(frozen_same bo arr pl rows n bs cells m h0 last2);[reflexivity|exact Plast]|].
split;[split;[exact(proj1 Mlast)|exact(proj2 Mlast)]|].
split;[exact Blast|].
split;[intros y Na Nc;rewrite(leave_local_other s6 _ _ y ltac:(intros E;exact(Na(eq_sym E))));
rewrite(leave_local_other en _ _ y ltac:(intros E;exact(Nc(eq_sym E))));rewrite L,Ly1;unfold en2;
rewrite set_var_key by(intros E;exact(Nc(eq_sym E)));unfold en;cbn[set_locals locals];rewrite set_var_key by(intros E;exact(Na(eq_sym E)));reflexivity|].
split;[cbn[leave_local set_locals memaddrs];rewrite D;exact Dy|].
split;[intros c C1 C2;cbn[leave_local set_locals memory];rewrite(K c(Far c ltac:(right;lia)));unfold y1;cbn[set_locals memory];
rewrite(Kept3 c ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2;unfold en;cbn[set_var set_locals memory];exact(Ku1 c ltac:(lia)C2)|].
split;[exists(heap_next h1(n2w 24)),h1;split;[unfold heap_ptr_at;cbn[leave_local set_locals globals];rewrite G;exact Hz3|]|rewrite<-Dy;exact Dw].
split;[exact(aligned_heap_next h1(n2w 24))|split;[exact Ah1|]];split;[lia|split;[lia|split;[exact Lim2|cbn[leave_local set_locals memory];exact Mw]]].
Qed.





Lemma eval_cmp_eq {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp asm.Equal e1 e2)=Some(ValWord(if bool_decide(a=b)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma caller_path_marked {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->mk p=true ->u=s.
Proof. intros P M;destruct P;[reflexivity|congruence|congruence|congruence]. Qed.

(* LEVEL4: from the empty allocation to invoke_message. *)
Definition created_warm_key_range {F}(s:state 64 F) (msg fence:word 64):=
gas_cell s msg 104=panSem.Word(n2w 0) /\
exists (key lo hi hp:word 64) warm,gas_cell s msg 32=panSem.Word key /\heap_ptr_at s hp /\
aligned 3 key=true /\w2n msg+176<=w2n key /\w2n fence<=w2n lo /\24<=w2n hi-w2n lo /\w2n hi<=w2n hp /\
owned_query 20 (fun b len=>b=lo /\len=w2n hi-w2n lo) key /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
(forall r,List.In r warm ->instance_ready s hp r /\
forall b len,instance_segments r b len ->segment_apart lo(w2n hi-w2n lo)b len).










Example memzero_heap_keys:writer_keys_ok hash_member[strlit "heap_ptr"](function_body guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
(* msg_new returns the heap pointer p and leaves heap_next p 176 *)
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=guest_table ->heap_ptr_at s p ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t(heap_next p(n2w 176)) /\ret=ValWord p.
Proof.
intros C Hp E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u(n2w 176)val C eq_refl B)as(m & Hm & Space & Lim & -> & Mem & G) end.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:has_word entry(strlit "m")p)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body)as(args & p2 & ls2 & rt2 & val2 & z & A2 & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as <-.
pose proof(returned_expression _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last.
assert(Ce:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof memzero_heap_keys as K;unfold writer_keys_ok in K;cbn[forallb]in K;rewrite Bool.andb_true_r in K;apply Bool.andb_true_iff in K as(Cl & Sf).
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(run_keeps_key _ _ Cl(function_body guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
split;[|reflexivity].
unfold heap_ptr_at;cbn[leave_local empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
(* any store into the m record keeps the words below m *)
Lemma m_store_low {F}(u t:state 64 F)off e mv:mapped u ->evaluate(m_store off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
w2n mv+off<dimword 64 ->
(forall c,w2n c<w2n mv ->memory t c=memory u c) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Mu Run Lm Fit.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(increment_eval u(strlit "m")mv(n2w off)Lm).
unfold m_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e)as[v|];[|discriminate Run].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
assert(Fl:w2n mv<=w2n(mv+n2w off)%w)by(rewrite off_word by lia;lia).
split;[intros c Lc;exact(stores_above _ _ _ _(w2n mv)Fl W c Lc)|repeat split].
Qed.

Lemma heap_next_ge(p n:word 64):w2n p+w2n n+7<dimword 64 ->w2n p+w2n n<=w2n(heap_next p n).
Proof.
intros B;unfold heap_next;rewrite w2n_align;change(N.pow 2 3)with 8.
assert(W:w2n(p+(n+n2w 7))%w=w2n p+w2n n+7).
{ unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7.
rewrite(N.mod_small(w2n n+7))by lia;rewrite N.mod_small by lia;lia. }
rewrite W;pose proof(N.div_mod(w2n p+w2n n+7)8 ltac:(lia))as D;pose proof(N.mod_lt(w2n p+w2n n+7)8 ltac:(lia));lia.
Qed.

(* the msg_new binding and the m field stores up to the aa binding *)
Definition mark_msg(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(k=strlit "m") && bool_decide(f=strlit "msg_new")|_=>false end.
Definition msg_node:=Eval vm_compute in match first_mark mark_msg(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition msg_cont:=match msg_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Fixpoint stores_of(p:prog 64):list(N*exp 64):=match p with
|Seq(panLang.Store(Op asm.Add[Var Local x;panLang.Const c])e)r=>if bool_decide(x=strlit "m") then(w2n c,e)::stores_of r else[]
|_=>[] end.
Fixpoint seq_stores(l:list(N*exp 64))(k:prog 64):prog 64:=match l with[]=>k|(o,e)::r=>Seq(m_store o e)(seq_stores r k)end.
Definition msg_store_list:=Eval vm_compute in stores_of msg_cont.
Example msg_node_shape:msg_node=DecCall(strlit "m")One(strlit "msg_new")[]msg_cont.
Proof. vm_compute;reflexivity. Qed.
Example msg_cont_shape:msg_cont=seq_stores msg_store_list aa_node.
Proof. vm_compute;reflexivity. Qed.
Example msg_store_offsets:forallb(fun x=>fst x<?176)msg_store_list=true.
Proof. vm_compute;reflexivity. Qed.
Example msg_sponge_keys:forallb(fun k=>keeps_key k sponge_allow msg_node)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma seq_stores_walk {F}l k root(st0 s:state 64 F)site mv:
caller_path process_message_binding invoke_message site(seq_stores l k)s ->reached root st0(seq_stores l k)s ->mapped s ->
FLOOKUP(locals s)(strlit "m")=Some(ValWord mv) ->(forall o e,List.In(o,e)l ->w2n mv+o<dimword 64) ->
exists t,caller_path process_message_binding invoke_message site k t /\reached root st0 k t /\
(forall c,w2n c<w2n mv ->memory t c=memory s c) /\locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
revert s;induction l as[|[o e]r IH];intros s P Q Ms Lm Fit.
- exists s;split;[exact P|split;[exact Q|repeat split]].
- cbn[seq_stores]in P,Q.
destruct(path_seq_r _ _ _ _ _ _ _ _ Q P eq_refl)as(x & E & P' & Q').
destruct(m_store_low s x o e mv Ms E Lm(Fit o e(or_introl eq_refl)))as(K & L & G & D & B & C).
destruct(IH x P' Q' ltac:(split;[rewrite C;exact(proj1 Ms)|rewrite D;exact(proj2 Ms)])ltac:(rewrite L;exact Lm)
ltac:(intros o' e' In;exact(Fit o' e'(or_intror In))))as(t & Pt & Qt & Kt & Lt & Gt & Dt & Bt & Ct).
exists t;split;[exact Pt|split;[exact Qt|split;[intros c Lc;rewrite(Kt c Lc);exact(K c Lc)|repeat split;congruence]]].
Qed.

(* the aa constructor from any frozen state at the aa binding *)
Lemma aa_constructor_at {F}(m sn:state 64 F)h0 bo arr pl rows n bs cells site:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
mapped sn ->be sn=be m ->frozen bo arr pl rows n bs cells m h0 sn ->(forall hp,heap_ptr_at sn hp ->aligned 3 hp=true) ->
(forall hp,heap_ptr_at sn hp ->sourceBase<=w2n hp) ->
caller_path process_message_binding invoke_message site aa_node sn ->
exists s1 tab stop,caller_path process_message_binding invoke_message site aa_cont s1 /\child_run aa_node sn aa_cont s1 /\
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) /\created_table s1 tab stop 20 24 /\heap_ptr_at sn tab /\
frozen bo arr pl rows n bs cells m h0 s1 /\mapped s1 /\be s1=be m /\
(forall y,y<>strlit "aa" ->FLOOKUP(locals s1)y=FLOOKUP(locals sn)y) /\
(forall x,w2n x+8<=w2n tab ->memory s1 x=memory sn x).
Proof.
intros H0 Im Ms Bs Ps Al Base R.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 sn Ms Bs Ps)as Cs.
pose proof Cs as(_ & _ & (tab & Tab & Lo & Hi) & _).
rewrite aa_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 Ms),Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>
destruct(returned_record_constructor ent mid tab 20 24 32 _ Ms Tab(Base tab Tab)Hi(Al tab Tab)ltac:(vm_compute;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> & stop & Created) end.
assert(Af:allocator_site(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(allocator_effect sn mid _ _ _ _ _ _ tab Af Ms Enter Ev Tab Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(_ & _ & Byte & _).
assert(Pm:frozen bo arr pl rows n bs cells m h0 mid).
{ apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 sn mid tab Cs Tab);[| |exact Grow|exact Low|exact Keys].
- exact(mapped_preserved _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
- rewrite Byte;exact Bs. }
exists(set_var(strlit "aa")(ValWord tab)(set_locals(locals sn)mid)),tab,stop.
split;[exact Path|split;[rewrite aa_node_shape;eapply continuation_run;eassumption|split;[|split;[|split;[exact Tab|]]]]].
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
- exact Created.
- split;[apply(frozen_frame bo arr pl rows n bs cells m h0 mid);[reflexivity|exact Pm]|split].
+ exact(mapped_preserved _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
+ split;[cbn[set_var set_locals be];rewrite Byte;exact Bs|].
split;[|exact Low];intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.

(* The warming tail composed from the msg_new binding: the frozen anchor is the state a at that binding (h0 = mv),
   sn is the later aa binding, and level2_walk, level3_keys and level4_suffix run from there. *)



(* warming_from_msg with KS and KK stated at the anchor a, transported to s1 *)


Definition seeded_recipient {F}(s:state 64 F)mv (valid:word 64->Prop):=
exists key,gas_cell s mv 24=panSem.Word key /\eval s(tx_load 152)=Some(ValWord key) /\valid key.
Definition warmed_recipient {F}(s:state 64 F)mv (valid:word 64->Prop):=
exists key,gas_cell s mv 24=panSem.Word key /\((key<>n2w 0 ->gas_cell s mv 32=panSem.Word key) /\(key=n2w 0 ->created_warm_key_range s mv mv)) /\valid key.



Definition warming_header_transfer {F}(a site:state 64 F)mv:=
forall field value,(field<=24 \/ field=40 \/ field=48) ->
(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
gas_cell s1 mv field=value) ->gas_cell site mv field=value.
Definition warming_word_transfer {F}(a site:state 64 F)(mv:word 64):=
forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n mv ->memory u y=memory a y) ->
creation_lookup_word u (clock site)x) ->memory site x=memory a x.














(* KS and KK on the actual allocation path: the sender and al_keys blocks end below the heap pointer at the msg_new binding. *)
Definition mark_bind(x f:string)(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit x) && bool_decide(g=strlit f)|_=>false end.
Definition sender_node:=Eval vm_compute in match first_mark(mark_bind "sender" "alloc")(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition keys_node:=Eval vm_compute in match first_mark(mark_bind "al_keys" "alloc")(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition bind_cont(p:prog 64):=match p with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition keys_size:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nkeys");panLang.Const(n2w 52)];panLang.Const(n2w 8)].
Fixpoint spine_keeps(x:mlstring)(mk:prog 64->bool)(p:prog 64):bool:=if mk p then true else match p with
|Seq a b=>keeps_local x a && spine_keeps x mk b |Dec k _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b
|DecCall k _ _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b |_=>true end.
Example sender_node_shape:sender_node=DecCall(strlit "sender")One(strlit "alloc")[panLang.Const(n2w 24)](bind_cont sender_node).
Proof. vm_compute;reflexivity. Qed.
Example keys_node_shape:keys_node=DecCall(strlit "al_keys")One(strlit "alloc")[keys_size](bind_cont keys_node).
Proof. vm_compute;reflexivity. Qed.
Example alloc_observers:
forallb(excluded_entry mark_msg Qz5da.writer_family)(functions guestAst)=true /\
forallb(excluded_entry(mark_bind "sender" "alloc")Qz5da.writer_family)(functions guestAst)=true /\
forallb(excluded_entry(mark_bind "al_keys" "alloc")Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_floor_checks:output_tail_floor_check(transaction_after_fresh false)=true /\
output_tail_floor_check(bind_cont sender_node)=true /\output_tail_floor_check(bind_cont keys_node)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_locals_kept:spine_keeps(strlit "sender")mark_msg(bind_cont sender_node)=true /\
spine_keeps(strlit "al_keys")mark_msg(bind_cont keys_node)=true /\spine_keeps(strlit "nkeys")mark_msg(bind_cont keys_node)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_first_marks:
first_mark(fun p=>mark_msg p || mark_bind "sender" "alloc" p)(transaction_after_fresh false)=Some sender_node /\
first_mark(fun p=>mark_msg p || mark_bind "al_keys" "alloc" p)(bind_cont sender_node)=Some keys_node.
Proof. vm_compute;split;reflexivity. Qed.
Example alloc_nodes_differ:mark_msg sender_node=false /\mark_msg keys_node=false /\mark_bind "sender" "alloc" msg_node=false /\
mark_bind "al_keys" "alloc" msg_node=false /\mark_msg msg_node=true /\mark_bind "sender" "alloc" sender_node=true /\mark_bind "al_keys" "alloc" keys_node=true.
Proof. vm_compute;repeat split. Qed.

Lemma caller_path_keeps {F}x mk target(u:state 64 F)p s:caller_path mk target u p s ->spine_keeps x mk p=true ->
FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros K;[reflexivity| | |];cbn[spine_keeps]in K;rewrite Mk in K;apply andb_true_iff in K as(K1 & K2).
- rewrite(IH K2);apply set_var_key;intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1.
- rewrite(IH K2);exact(keeps_local_sound x(a,s)K1 None mid Ev(or_introl eq_refl)).
- rewrite(IH K2);rewrite set_var_key;[reflexivity|intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1].
Qed.
Lemma caller_path_split_gen {F}mk m2 target(u:state 64 F)p s:caller_path mk target u p s ->
caller_path(fun q=>mk q || m2 q)target u p s \/
exists nd sn,m2 nd=true /\caller_path(fun q=>mk q || m2 q)nd sn p s /\caller_path mk target u nd sn.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- left;apply at_mark;rewrite Mk;reflexivity.
- destruct(m2(Dec k sh e b))eqn:M2.
+ right;exists(Dec k sh e b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_dec;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_dec;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(Seq a b))eqn:M2.
+ right;exists(Seq a b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_seq;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_seq;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(DecCall k sh f args q))eqn:M2.
+ right;exists(DecCall k sh f args q),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_bind;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_bind;try eassumption;rewrite Mk,M2;reflexivity.
Qed.

Theorem alloc_bounds_at_anchor {F}(mid a:state 64 F)h0 mv nk:
mapped mid ->heap_ptr_at mid h0 ->88<=w2n h0 ->w2n h0<=w2n heap_limit ->
caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->heap_ptr_at a mv ->
FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) ->52*w2n nk+8<dimword 64 ->w2n nk<9223372036854775808 ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv /\w2n kv+20<=w2n mv) /\
(exists akv nk',FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk') /\
w2n nk'<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk'<=w2n mv).
Proof.
intros Mmid H0 G88 Lh P Ha Lnk Nfit Nb.
destruct alloc_observers as(Om & Os & Ok);destruct alloc_floor_checks as(Ff & Fs & Fk);destruct alloc_locals_kept as(Ks & Kk & Kn).
destruct alloc_first_marks as(F1 & F2);destruct alloc_nodes_differ as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
assert(Init:pointer_property(above_floor(w2n h0))mid)by(exists h0;split;[exact H0|lia]).
change(w2n heap_limit)with 2952790016 in Lh.
(* the sender allocation *)
destruct(caller_path_split_gen mark_msg(mark_bind "sender" "alloc")msg_node a _ mid P)as[L|(nd & ss & An & Pss & Rest)].
{ exfalso;pose proof(caller_path_first _ _ _ _ _ L)as Fm;rewrite F1 in Fm.
pose proof(f_equal(option_map mark_msg)Fm)as G;vm_compute in G;discriminate G. }
pose proof(caller_path_first _ _ _ _ _ Pss)as Fm;rewrite F1 in Fm;injection Fm as <-.
pose proof(cut_path_reaches _ _ _ _ _ Pss)as Rss.
pose proof(path_mapped _ _ _ _ Mmid Rss)as Mss.
destruct(observed_output_floor(mark_bind "sender" "alloc")_ mid ss sender_node(w2n h0)Os(proj1 Mmid)Ff Init Rss D6)as(hs & Hs & Ls & Us).
rewrite sender_node_shape in Rest,Rss.
inversion Rest as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v ms Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(alloc_call_frame ss ms _ _ _ _ _(proj1 Mss)Enter Ev)as(p & nb & Hp & Av & -> & _ & _ & _ & Csd & _ & Hn & Room & Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp;rewrite Hs in Hp;injection Hp as <-.
pose proof(Room Us)as Room';change(w2n(n2w 24:word 64))with 24 in Room';change(w2n heap_limit)with 2952790016 in Us.
change(w2n heap_limit)with 2952790016 in Lim.
set(ss':=set_var(strlit "sender")(ValWord hs)(set_locals(locals ss)ms))in *.
assert(Rss':reached(transaction_after_fresh false)mid(bind_cont sender_node)ss')
by(rewrite sender_node_shape;eapply reached_child;[exact Rss|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Cs':code ss'=guest_table)by(unfold ss';cbn[set_var set_locals code];rewrite Csd;exact(proj1 Mss)).
assert(Init1:pointer_property(above_floor(w2n(heap_next hs(n2w 24))))ss')by(exists(heap_next hs(n2w 24));split;[exact Hn|change(w2n heap_limit)with 2952790016;lia]).
destruct(observed_output_floor mark_msg(bind_cont sender_node)ss' a msg_node _ Om Cs' Fs Init1(cut_path_reaches _ _ _ _ _ Path)D5)
as(ha & Ha1 & La1 & _).
unfold heap_ptr_at in Ha;rewrite Ha in Ha1;injection Ha1 as <-.
pose proof(caller_path_keeps _ _ _ _ _ _ Path Ks)as Lsa.
assert(Lss:FLOOKUP(locals ss')(strlit "sender")=Some(ValWord hs))
by(unfold ss';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
split;[exists hs;split;[rewrite Lsa;exact Lss|split;lia]|].
(* the al_keys allocation *)
destruct(caller_path_split_gen mark_msg(mark_bind "al_keys" "alloc")msg_node a _ ss' Path)as[L2|(nd2 & sk & An2 & Pk & Rest2)].
{ exfalso;pose proof(caller_path_first _ _ _ _ _ L2)as Fm2;
change(first_mark(fun q=>mark_msg q || mark_bind "al_keys" "alloc" q)(bind_cont sender_node)=Some msg_node)in Fm2;rewrite F2 in Fm2.
pose proof(f_equal(option_map mark_msg)Fm2)as G;vm_compute in G;discriminate G. }
pose proof(caller_path_first _ _ _ _ _ Pk)as Fm2;
change(first_mark(fun q=>mark_msg q || mark_bind "al_keys" "alloc" q)(bind_cont sender_node)=Some nd2)in Fm2;rewrite F2 in Fm2;injection Fm2 as <-.
assert(Rk:reached(transaction_after_fresh false)mid keys_node sk)by exact(reached_trans _ _ _ _ _ _ Rss'(cut_path_reaches _ _ _ _ _ Pk)).
pose proof(path_mapped _ _ _ _ Mmid Rk)as Msk.
destruct(observed_output_floor(mark_bind "al_keys" "alloc")_ mid sk keys_node(w2n h0)Ok(proj1 Mmid)Ff Init Rk D7)as(hk & Hk & Lk & Uk).
rewrite keys_node_shape in Rest2.
inversion Rest2 as[Mk2|? ? ? ? ? ? Mk2|? ? ? ? Mk2|k2 sh2 f2 args2 q2 s2 pc2 ls2 rt2 v2 mk Mk2 Enter2 Ev2 S12 S22 Path2];subst;
try(vm_compute in Mk2;discriminate Mk2).
destruct(alloc_call_frame sk mk _ _ _ _ _(proj1 Msk)Enter2 Ev2)as(p2 & nb & Hp2 & Av2 & -> & _ & _ & _ & Cd2 & _ & Hn2 & Room2 & Lim2).
unfold heap_ptr_at in Hp2;rewrite Hk in Hp2;injection Hp2 as <-.
set(sk':=set_var(strlit "al_keys")(ValWord hk)(set_locals(locals sk)mk))in *.
pose proof(caller_path_keeps _ _ _ _ _ _ Path2 Kn)as Lnk2.
assert(Lnks:FLOOKUP(locals sk)(strlit "nkeys")=Some(ValWord nk)).
{ rewrite<-Lnk;rewrite Lnk2;unfold sk';rewrite set_var_key by discriminate;reflexivity. }
assert(Ek:eval sk keys_size=Some(ValWord(nk*n2w 52+(n2w 8+n2w 0))%w))by(cbn[keys_size eval extra.OPT_MMAP];rewrite Lnks;reflexivity).
cbn[extra.OPT_MMAP]in Av2;rewrite Ek in Av2;injection Av2 as Enb.
assert(Wn:w2n nb=w2n nk*52+8).
{ rewrite<-Enb,(proj1 WORD_ADD_0);rewrite<-(n2w_w2n nk)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;reflexivity. }
pose proof(Room2 Uk)as Room2';change(w2n heap_limit)with 2952790016 in Uk.
change(w2n heap_limit)with 2952790016 in Lim2.
assert(Cs2:code sk'=guest_table)by(unfold sk';cbn[set_var set_locals code];rewrite Cd2;exact(proj1 Msk)).
assert(Init2:pointer_property(above_floor(w2n(heap_next hk nb)))sk')by(exists(heap_next hk nb);split;[exact Hn2|change(w2n heap_limit)with 2952790016;lia]).
destruct(observed_output_floor mark_msg(bind_cont keys_node)sk' a msg_node _ Om Cs2 Fk Init2(cut_path_reaches _ _ _ _ _ Path2)D5)
as(ha2 & Ha2 & La2 & _).
rewrite Ha in Ha2;injection Ha2 as <-.
pose proof(caller_path_keeps _ _ _ _ _ _ Path2 Kk)as Lak.
assert(Lks:FLOOKUP(locals sk')(strlit "al_keys")=Some(ValWord hk))
by(unfold sk';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
exists hk,nk;split;[rewrite Lak;exact Lks|split;[exact Lnk|split;[exact Nb|split;lia]]].
Qed.


(* the warming tail with KS and KK derived on the transaction allocation path from the post-state_fresh_tx state mid *)
End Qz1853.

Module Qz1854.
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
Import SourceSemantics.
Import Qz12 Qz46 Qz17.
Open Scope N_scope.
Local Opaque evaluate.
(** Each step of a successful multiword store has a mapped address. Its
    successor therefore fits in a machine word, even for an unknown shape. *)
Lemma mapped_stores_before (vs:list(word_lab 64)) dst mem mem' a:
mem_stores dst vs ordinaryDomain mem=Some mem' ->w2n a<w2n dst ->mem' a=mem a.
Proof.
revert dst mem;induction vs as[|v vs IH];intros dst mem Write Before;cbn [mem_stores]in Write;[injection Write as <-;reflexivity|].
unfold mem_store in Write;destruct(classical_dec _)as[Domain|]in Write;[|discriminate Write].
pose proof(ordinary_cell dst Domain)as(_ & Limit).
assert(Next:w2n(dst+byte.bytes_in_word)%w=w2n dst+8)by(change(w2n(dst+n2w 8)%w=w2n dst+8);apply frame_slot_offset;change(w2n dst+8<=33806089704)in Limit;change(w2n dst+8<18446744073709551616);lia).
rewrite(IH _ _ Write ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM.
destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Theorem mapped_store_effect_before {F}(s t:state 64 F) address rhs dst a r:
mapped s ->eval s address=Some(ValWord dst) ->w2n a<w2n dst ->
evaluate(Store address rhs,s)=(r,t) ->locals t=locals s /\globals t=globals s /\memory t a=memory s a.
Proof.
intros(_ & Dom) D Before Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite D in Run.
destruct(eval s rhs)as[v|]in Run;[|injection Run as _ <-;repeat split;reflexivity].
cbn [ValWord]in Run;rewrite Dom in Run;destruct(mem_stores dst (flatten v) ordinaryDomain (memory s))as[mem|]eqn:Write in Run;injection Run as _ <-;repeat split;try reflexivity.
exact(mapped_stores_before _ _ _ _ a Write Before).
Qed.
End Qz1854.

Module Qz1855.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz3e.
Import SourceSemantics Parameters.
Import Qz17 Qz1854 Qz12 Qz159 Qz746.
Local Opaque evaluate.
Lemma scalar_copy_destination {F}(s t:state 64 F) address source dst:
mapped s ->eval s address=Some(ValWord dst) ->
evaluate(panLang.Store address (panLang.Load One source),s)=(None,t) ->ordinaryDomain dst.
Proof.
intros [_ Dom] A Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite A in Run.
destruct(eval s(panLang.Load One source))as[v|]eqn:R in Run;[|discriminate].
destruct(scalar_load_word _ _ _ R)as[w ->];cbn [flatten ValWord mem_stores]in Run.
unfold mem_store in Run;rewrite Dom in Run;destruct(classical_dec _)as[D|]in Run;[exact D|discriminate].
Qed.
Theorem mapped_address_row {F}(s t:state 64 F) array j a:
mapped s ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->
evaluate(address_row_body,s)=(None,t) ->
memory t a=memory s a /\w2n array+(j+2)*8<dimword 64 /\has_word t warm_index(n2w(j+1)).
Proof.
intros M A I Before Fit Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & last & V & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body)as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail)as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump)as(w & _ & ->);destruct(assignment_state _ _ _ _ Next)as(w2 & _ & ->).
assert(Ae:has_word en(strlit "al_addrs")array)by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j))by(apply bind_other;[discriminate|exact I]).
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(array_slot_number array (j+1) Fit)as Offset.
pose proof(scalar_copy_destination en u _ _ _ M Dst Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);rewrite Offset in Limit.
destruct(mapped_store_effect_before en u _ _ _ a None M Dst ltac:(rewrite Offset;lia) Put)as(_ & _ & Keep).
split;[exact Keep|split].
- change(w2n array+(j+1)*8+8<=33806089704)in Limit;change(w2n array+(j+2)*8<18446744073709551616);lia.
- pose proof(nested_stride_sound warm_index address_row_body 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
Theorem mapped_address_loop {F} array a:forall j(s t:state 64 F),
mapped s ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->
evaluate(listed_address_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I Before Fit Run.
change(evaluate(While listed_address_guard address_row_body,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s listed_address_guard)as[[[w]| | ]|]in Run;try discriminate.
destruct(negb _)in Run;[|injection Run as <-;reflexivity].
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
destruct(evaluate(address_row_body,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row)as Exit;destruct r;try discriminate;contradiction. }
destruct(mapped_address_row (dec_clock s) u array j a M A I Before Fit Row)as(Keep & Next & Iu).
assert(Au:has_word u(strlit "al_addrs")array)by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
rewrite(IH(clock u) ltac:(lia) (j+1) u eq_refl t (mapped_preserved _ _ _ _ Row M) Au Iu Before ltac:(replace(j+1+1)with(j+2)by lia;exact Next) Run);exact Keep.
Qed.
Import Qz74a Qz4be.
Theorem mapped_address_builder {F}(s t:state 64 F)array a:
mapped s ->has_word s(strlit "al_addrs")array ->w2n a<w2n array ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->
memory t a=memory s a.
Proof.
intros M A Before Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
destruct(mapped_store_effect_before s u (Var Local(strlit "al_addrs")) _ array a None M A Before Put)as(Lu & _ & Keep).
pose proof(ordinary_cell _ (scalar_copy_destination s u (Var Local(strlit "al_addrs")) _ array M A Put))as(_ & Limit).
pose proof(mapped_preserved _ _ _ _ Put M)as Mu.
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
assert(Ptr:has_word st(strlit "al_addrs")array)by(apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]);
rewrite(mapped_address_loop array a 0 st last Mu Ptr (bind_same _ _ _) Before ltac:(change(w2n array+8<18446744073709551616);change(w2n array+8<=33806089704)in Limit;lia) E);exact Keep end.
Qed.
End Qz1855.

Module Qz1856.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz3e.
Import SourceSemantics Parameters.
Import Qz17 Qz1854 Qz12 Qz159 Qz746.
Local Opaque evaluate.

Import Qz1855 Qz101a Qz1017 Qz100e Qz100d Qz7e.
Definition listed_cursor {F}(s:state 64 F)array:=
mapped s /\ has_word s(strlit "al_addrs")array /\ exists j,has_word s warm_index(n2w j) /\
w2n array+(j+1)*8<dimword 64.
Lemma listed_cursor_progress {F}(s t:state 64 F)array (a:word 64):
w2n a<w2n array ->listed_cursor s array ->evaluate(address_row_body,s)=(None,t) ->listed_cursor t array.
Proof.
intros Low(M & A & j & I & Fit) Row.
destruct(mapped_address_row s t array j a M A I Low Fit Row)as(_ & Next & J).
split;[exact(mapped_preserved _ _ _ _ Row M)|split].
- unfold has_word;rewrite(Qz3e.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A.
- exists(j+1);split;[exact J|replace(j+1+1)with(j+2)by lia;exact Next].
Qed.
Local Lemma no_store_after_copy {F}(s u:state 64 F):
~lreach(Seq address_count_bump bump_index)s listed_address_store u.
Proof.
intro At;destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & _ & Right)]];[discriminate Bad| |].
all:match goal with P:lreach _ _ _ _ |- _=>destruct(lreach_first _ _ _ _ P)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]end.
Qed.
Theorem listed_store_cursor {F}(s u:state 64 F)array (a:word 64):
w2n a<w2n array ->listed_cursor s array ->lreach listed_address_loop s listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros Low Init At.
change(lreach(While listed_address_guard address_row_body)s listed_address_store u)in At.
assert(Step:forall(x y:state 64 F) r w,listed_cursor x array ->eval x listed_address_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(address_row_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->listed_cursor y array).
{ intros x y r w Cur _ _ _ Row [->| ->].
- exact(listed_cursor_progress (dec_clock x)y array a Low Cur Row).
- exfalso;exact(byte_flow_sound address_row_body eq_refl _ _ _ Row). }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (M & A & j & I & Fit) & G & Nz & Row)];[discriminate Bad|].
rewrite address_row_code in Row.
destruct(lreach_dec _ _ _ _ _ _ _ Row)as[(Bad & _)|(acc & _ & Body)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Here|(z & _ & After)]];[discriminate Bad| |exfalso;exact(no_store_after_copy _ _ After)].
destruct(lreach_first _ _ _ _ Here)as[(_ & ->)|(q & y & Edge & _)];[|inversion Edge].
set(en:=set_var (strlit "acc")acc(dec_clock x)).
assert(Ae:has_word en(strlit "al_addrs")array)by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j))by(apply bind_other;[discriminate|exact I]).
exists(indexed_word array(n2w(j+1))8);split.
- change(eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8)));cbn[listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite(array_slot_number _ _ Fit);lia.
Qed.
End Qz1856.

Module Qz1857.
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
Import Qz7e Qz19d Qz100d Qz17 Qz5 Qz4b Qz1 Qz159 Qz1a3 Qz31f Qz100e Qz12 Qz1855 Qz1856 Qz74a Qz162 Qz2ff Qzc7e Qz1738 Qz46b Qz191 Qz10c6 Qz634 Qz196 Qz4d Qz63 Qz1017 Qz70 Qz73c Qz746 Qz3e Qz4bf Qz19b Qz1741.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz17f8 Qz17e9 Qz17e8 Qz17dd Qzfe2 Qz2c8 Qz19b Qz1741 Qz1565 Qz5dd Qz320 Qz34f Qz2f4 Qzdf8 Qz14f6 Qz461 Qz5da Qz5db Qz40a Qzfe4 Qz73c Qz2b7 Qz5df Qz5d4 Qz248 Qz2f9 Qz5f9 Qz17f7 Qz173e.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition listed_write(p:prog 64):=match p with
|Store(Op _ [Var Local k;_])_=>bool_decide(k=strlit "al_addrs")|_=>false end.
Definition cut_builder:=before_mark process_message_binding address_output_builder.
Definition after_rows:=before_mark process_message_binding after_listed_rows.
Local Example cut_builder_code:cut_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites listed_write after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(bind_key(strlit "al_addrs"))listed_write body=
Some(DecCall(strlit "al_addrs") One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(excluded_entry listed_write Qz17e9.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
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
- pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ listed_write Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=guest_table ->
reached body m listed_address_store u ->lreach body m listed_address_store u.
Proof.
intros Cm R;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body listed_write clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach listed_write clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0 (a:word 64):
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->w2n a<w2n h0 ->
reached body m listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u (proj1 M) Site)as Lex.
destruct cut_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia]) At eq_refl)as(hp & Heap & Lo & Hi).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val hp (proj1 Mm) eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply bind_same) ltac:(lia) Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->
transaction_request_invariant bo arr pl rows n bs cells m ->
preserves_phrase (before_mark mark_aa(transaction_after_fresh false)) m
(frozen bo arr pl rows n bs cells m h0)listed_address_store.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qzdf8.reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof(reached_aa_store m _ _ u At)as Site.
unfold listed_address_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u listed_address_slot)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u (panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u listed_address_slot=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(Qz70.stores_above _ _ _ _ _ Range W a Low).
Qed.
End Qz1857.

Module Qz1858.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import Qz751 Qz17dd Qz1853 Qz17e9 Qz19d Qz17e8 Qz17f8 Qz2c8 Qz31f Qz17de Qz1741 Qz1857 Qz461 Qz464 Qz191 Qz1569 Qz17dc Qz17f9 Qzdf8 Qz1425 Qz248.
Definition environment_message_cut:=Eval vm_compute in before_mark mark_msg environment_allocation.
Definition environment_message_sites:=Eval vm_compute in spine_sites prefix_leaf mark_msg environment_message_cut.
Definition environment_store q:=match q with panLang.Store a _=>fresh_target a || listed_write q|_=>false end.
Definition environment_writer f:=allocator_site f || bool_decide(f=strlit "memcpy") || bool_decide(f=strlit "keccak256").
Example checked_environment_message_spine:
forallb(piece_ok prefix_leaf (fun f=>prefix_reader f || environment_writer f))(spine_pieces mark_msg environment_message_cut)=true /\
forallb(fun q=>negb(residual_leaf q) || environment_store q)environment_message_sites=true /\
first_mark mark_msg environment_allocation=Some msg_node.
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Environment.
Context {F:Type}(start e:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Variable h:word 64.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells e h).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Theorem environment_message_frozen a:
mapped start ->(exists c,cells c) ->reached Qz1d.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->inv e ->heap_ptr_at e h ->w2n h<=w2n heap_limit ->
(forall q,List.In q environment_message_sites ->environment_store q=true ->preserves_phrase environment_message_cut e P q) ->
(forall q f args,List.In q environment_message_sites ->(f=strlit "memcpy" \/ f=strlit "keccak256") ->
calls_here q f args ->preserves_invocation environment_message_cut e P q f args) ->P a.
Proof.
intros M Cells At Path Ie H0 Limit Stores Writers.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct checked_environment_message_spine as(Check & Only & _).
assert(Ok:spine_ok environment_message_cut e P mark_msg environment_message_cut).
{ apply(spine_check_sound environment_message_cut e P (frozen_same bo arr pl rows n bs cells e h)
prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mm)_ _ A)E).
+ apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.
pose proof(reached_byte_order _ _ _ _ Rloc)as Bu.
assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
pose proof(frozen_core_at bo arr pl rows n bs cells e h u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu & Hu & _ & Hi) & _).
destruct(allocator_effect u t f args b ls rt ret hu Alloc Mu Enter Run Hu Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells e h Ie H0 u t hu Cu Hu);[| |exact Grow|exact Low|exact Keys].
-- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
-- rewrite Byte;exact Bu.
* apply(Writers q f args In);[|exact Here];cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;exact Cal. }
apply(cut_path_preserves_head environment_message_cut e P mark_msg (frozen_frame bo arr pl rows n bs cells e h)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ e Path (reached_root _ _) Ok).
apply frozen_of_core;split;[exact Mm|split;[reflexivity|split;[exists h;split;[exact H0|lia]|split]]];intros;reflexivity.
Qed.


End Environment.
End Qz1858.

Module Qz1859.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import Qz751 Qz17dd Qz1853 Qz17e9 Qz19d Qz17e8 Qz17f8 Qz2c8 Qz31f Qz17de Qz1741 Qz1857 Qz461 Qz464 Qz191 Qz1569 Qz17dc Qz17f9 Qzdf8 Qz1425 Qz248.
Import alignment.
Import Qz1858 Qz46 Qz100d Qz93e Qz634 Qz5da Qz5db Qz5d9 Qz5f9 Qz2f4 Qz248 Qz70 Qz19f Qz4b Qz63 Qz2f9 Qze6d Qz73d Qz461 Qz4b2 Qz466.
Local Abbreviation body:=environment_message_cut.
Example environment_clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_floor_checked:output_tail_floor_check body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_fresh_checked:fr [] body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body fresh_mark clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach fresh_mark clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
cbn[fresh_mark]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f args tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA [] _ u environment_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(fresh_addr_inv env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:fixed_offset x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[fixed_offset];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(fixed_address x _ _ u p Off Lp)|].
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->transaction_request_invariant bo arr pl rows n bs cells m ->
fresh_target a=true ->preserves_phrase body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
End Qz1859.

Module Qz185a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import Qz751 Qz17dd Qz1853 Qz17e9 Qz19d Qz17e8 Qz17f8 Qz2c8 Qz31f Qz17de Qz1741 Qz1857 Qz461 Qz464 Qz191 Qz1569 Qz17dc Qz17f9 Qzdf8 Qz1425 Qz248.
Import alignment.
Import Qz1858 Qz46.
Import Qz17e8 Qz17e9 Qz17dd Qz17de Qz1741 Qz17e7 Qz100d Qz93e Qz634 Qz5da Qz5db Qz5d9 Qz5f9 Qz2f4 Qz248 Qz70 Qz19f Qz4b Qz63 Qz2f9 Qze6d Qz73d Qz461 Qz4b2 Qz466 Qz2f5 Qz1097 Qz149d Qz39b Qz3fa Qz3fc Qz6a2 Qz400 Qz17f4 Qz14f Qza4 Qz436 Qz7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz17f5 Qz1859 Qz17e7 Qz14f7.
Local Abbreviation body:=environment_message_cut.
Example sponge_keys_kept:forallb(fun k=>forallb(Qz2f5.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow body)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark call_clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_writers_tracked:fw [] body=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->calls_here q f args ->dest_base f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n heap_limit.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body m(w2n h0)Cm HA [] q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Variables (st pad:word 64).
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n sponge_frontier<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

(* The sponge globals at every state reached from the cut body are those of m. *)
Lemma reached_sponge q u:reached body m q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* The memcpy destinations into al_keys: the access-list index premise, kept explicit. *)
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->exp_base d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma frozen_memcpy_site q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->memcpy_index_ok q args ->
preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma frozen_keccak_site q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n sponge_frontier)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

End FrozenWriters.
End Qz185a.

Module Qz185b.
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
Import Qz7e Qz19d Qz100d Qz17 Qz5 Qz4b Qz1 Qz159 Qz1a3 Qz31f Qz100e Qz12 Qz1855 Qz1856 Qz74a Qz162 Qz2ff Qzc7e Qz1738 Qz46b Qz191 Qz10c6 Qz634 Qz196 Qz4d Qz63 Qz1017 Qz70 Qz73c Qz746 Qz3e Qz4bf Qz19b Qz1741.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz17f8 Qz17e9 Qz17e8 Qz17dd Qzfe2 Qz2c8 Qz19b Qz1741 Qz1565 Qz5dd Qz320 Qz34f Qz2f4 Qzdf8 Qz14f6 Qz461 Qz5da Qz5db Qz40a Qzfe4 Qz73c Qz2b7 Qz5df Qz5d4 Qz248 Qz2f9 Qz5f9 Qz17f7 Qz173e.
Import Qz1858 Qz1859 Qz1853 Qz751 Qz1857.
Local Abbreviation body:=environment_message_cut.
Definition cut_builder:=before_mark mark_msg address_output_builder.
Definition after_rows:=before_mark mark_msg after_listed_rows.
Local Example cut_builder_code:cut_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites listed_write after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(bind_key(strlit "al_addrs"))listed_write body=
Some(DecCall(strlit "al_addrs") One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(excluded_entry listed_write Qz17e9.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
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
- pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ listed_write Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=guest_table ->
reached body m listed_address_store u ->lreach body m listed_address_store u.
Proof.
intros Cm R;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body listed_write clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach listed_write clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0 (a:word 64):
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->w2n a<w2n h0 ->
reached body m listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u (proj1 M) Site)as Lex.
destruct cut_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia]) At eq_refl)as(hp & Heap & Lo & Hi).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val hp (proj1 Mm) eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply bind_same) ltac:(lia) Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->
transaction_request_invariant bo arr pl rows n bs cells m ->
preserves_phrase body m
(frozen bo arr pl rows n bs cells m h0)listed_address_store.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qzdf8.reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof At as Site.
unfold listed_address_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u listed_address_slot)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u (panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u listed_address_slot=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(Qz70.stores_above _ _ _ _ _ Range W a Low).
Qed.

Example remaining_environment_store:
filter(fun q=>environment_store q && negb(fresh_mark q)) environment_message_sites=[listed_address_store].
Proof. vm_compute;reflexivity. Qed.
Theorem environment_stores {F}(m:state 64 F)h bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h ->w2n h<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->
forall q,List.In q environment_message_sites ->environment_store q=true ->
preserves_phrase body m(frozen bo arr pl rows n bs cells m h)q.
Proof.
intros M H L I q Member Store;destruct(fresh_mark q)eqn:Fresh.
- destruct q;try discriminate Fresh;exact(Qz1859.frozen_fresh_store m h (proj1 M) H L bo arr pl rows n bs cells _ _ M I Fresh).
- assert(Only:List.In q (filter(fun q=>environment_store q && negb(fresh_mark q))environment_message_sites)).
{ apply filter_In;split;[exact Member|rewrite Store,Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[<-|[]];exact(ordinary_listed_store m h bo arr pl rows n bs cells M H L I).
Qed.
End Qz185b.

Module Qz185c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e Qz74f Qz100d Qz465 Qz101a Qz100e Qz1017 Qz46b Qz1738 Qz17f5 Qz17e9 Qz1569 Qz17f6 Qz17f7 Qzfe2 Qz3e Qz159.
Import Qz1565 Qz19b Qz17f8 Qz17dd Qz1741 Qz1d Qz14f7 Qz173e Qz634 Qz162 Qz10c6 Qzc7e Qz17f9 Qz461.
Import Qz17fa Qz1858 Qz1859 Qz185a Qz185b Qz1853 Qz751.
Local Abbreviation body:=environment_message_cut.
Definition cut_key_tail:=before_mark mark_msg key_allocation_tail.
Definition cut_key_fields:=before_mark mark_msg fields_after_key_copies.
Example copy_binding:exists args,binding_before_sites(bind_key(strlit "al_keys"))key_copy_leaf body=
Some(DecCall(strlit "al_keys") One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While key_outer_guard key_outer_body)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites key_copy_leaf cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->has_word en(strlit "al_keys")keys ->w2n keys<=w2n heap_limit ->lreach cut_key_tail en(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(copy_leaf_in _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(assignment_state _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(copy_outer_site en _ u keys high);[|exact Loop].
split;[exact M|split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]|split]].
+ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|unfold key_cursor_room;change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->reached body m(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia]) Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val keys (proj1 Mm) eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site (set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(mapped_preserved _ _ _ _ Run Mm)|apply bind_same|exact Fit|exact Tail].
Qed.

Example ordinary_copy_sites:filter memcpy_site environment_message_sites=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->List.In q environment_message_sites ->calls_here q(strlit "memcpy")args ->
Qz185a.memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site environment_message_sites))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room V A N).
Qed.

Import Qz17e7 Qz173f Qz173e Qz17dd Qz17e8 Qz17dc Qzdf8.
Example environment_shapes:forallb site_shape environment_message_sites=true.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_message_frozen_frame {F}(start e a:state 64 F)h bo arr pl rows n bs cells st pad:
mapped start ->reached Qz1d.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
heap_ptr_at e h ->w2n h<=w2n heap_limit ->(exists c,cells c) ->
transaction_request_invariant bo arr pl rows n bs cells e ->
(forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) ->
keccak_scratch_layout e st pad sponge_frontier ->frozen bo arr pl rows n bs cells e h a.
Proof.
intros M At Path H L Cells Ie Sp Lay;pose proof(path_mapped _ _ _ _ M At)as Me.
apply(environment_message_frozen start e bo arr pl rows n bs cells h a M Cells At Path Ie H L).
- exact(environment_stores e h bo arr pl rows n bs cells Me H L Ie).
- intros q f args Member [->| ->] Here;pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q) in Good;try exact Member.
+ exact(Qz185a.frozen_memcpy_site e h bo arr pl rows n bs cells Me H L Ie q args Good Here
(ordinary_copy_indices e h q args Me H L Member Here)).
+ exact(Qz185a.frozen_keccak_site e h bo arr pl rows n bs cells Me H L Ie Sp st pad Lay q args Good Here).
Qed.
End Qz185c.

Module Qz185d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Import Qz17e4 Qzc2d Qz9f7 Qz9fd Qz1441 Qz1433 Qzd63 Qzd69 Qz6b0 Qzc30 Qz6b5 Qz14f3 Qz13e7.
Import Qz17e6 Qzd66 Qz1444 Qzefa Qz14e9.
Import Qz17e7 Qz17f7.
Import Qz184a Qz1443 Qz14f4 Qz6b1.
Definition block_header_floor {F}(s:state 64 F)bs low:=
forall row tab,List.In row(block_rows++[account_index_table]) ->
gas_cell s bs(record_offset row)=Word tab ->low<=w2n tab.
Lemma bound_row_header {F}(s:state 64 F)bs rows items low:
List.Forall2(represents_block_row s bs)rows items ->
(forall row tab,List.In row rows ->gas_cell s bs(record_offset row)=Word tab ->low<=w2n tab) ->
forall item,List.In item items ->low<=w2n(table_address item).
Proof.
intros P;induction P as[|row item more rest (Slot & _) Rel IH];intros Bound q In;[contradiction|].
destruct In as[<-|Next];[apply(Bound row _ (or_introl eq_refl)(proj2 Slot))|].
apply IH;[intros r t Member;apply(Bound r t (or_intror Member))|exact Next].
Qed.
Theorem prefix_catalog_read_floor {F}(s:state 64 F)hp bs pl rows n bo arr cell low:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
low<=w2n pl ->w2n bs<=w2n bo ->block_header_floor s bs low ->
forall dst,catalog_read_word s hp bs pl rows n bo arr cell dst ->low<=w2n dst.
Proof.
intros Hp C Pl Bs Headers dst Read.
pose proof C as((_ & _ & PEnd & _) & (idx & h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & Gap & Out & _) & Idx & _).
pose proof Idx as(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
destruct Out as(_ & BoEnd & _).
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia.
- destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia.
- unfold contained_word in Inside;lia.
- pose proof(instance_segment_after_header s hp q R b len Seg)as Bound;unfold contained_word in Inside.
assert(L:low<=w2n(table_address q));[|lia].
destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(bound_row_header s bs _ _ low Rw Headers q In).
+ rewrite Key in Name;injection Name as E;rewrite <-E;lia.
+ apply(Headers account_index_table tab);[apply in_or_app;right;now left|exact Slot].
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory))))) Address b len Piece);unfold contained_word in Inside;lia.
Qed.
Import Qz6b3 Qzc2f Qzd5e Qz112e Qz1d Qzce4 Qz60f Qz31c Qz2ff Qz1a3 Qz22 Qz431 Qz19d Qz184d.




Lemma header_floor_frame {F}(s t:state 64 F)bs low:
(forall off,off+8<=80 ->gas_cell t bs off=gas_cell s bs off) ->
block_header_floor s bs low ->block_header_floor t bs low.
Proof.
intros Keep Floor r tab In Slot;apply(Floor r tab In);rewrite <-Keep;[exact Slot|].
apply in_app_or in In as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
Qed.
End Qz185d.

Module Qz185e.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1737 Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz751.
Example ordinary_init_exclusion:
forallb(excluded_entry environment_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b (s dest:state 64 F) p:
code s=guest_table ->environment_mark(Seq a b)=false ->excludes_site environment_mark before_digit_output_calls a=true ->environment_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import Qz891 Qz890 Qz162.

Import Qz1a3.
Theorem initialized_environment_sponge_after {F}(s u:state 64 F)(target:prog 64)(last:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1d.entry_call s environment_allocation u ->reached environment_allocation u target last ->
keccak_scratch_layout last sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path More;set(p:=environment_allocation)in *.
assert(Mark:environment_mark p=true)by reflexivity.
destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_ordinary_workspaces first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge target last (reached_trans _ _ _ _ _ _ T3 More))as Layout.
exact Layout.
Qed.
Theorem initialized_environment_sponge {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1d.entry_call s environment_allocation u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof. intros M B R;exact(initialized_environment_sponge_after s u environment_allocation u M B R(reached_root _ _)). Qed.

Import Qz185c Qz1853 Qz1858 Qz1820 Qz19b Qz191 Qz185d Qz173e Qz17e7 Qz14f7 Qz17e8.





Import Qz46 Qz67b Qzdb Qzdf8 Qz17dc.
Theorem environment_anchor_geometry {F}(start e a:state 64 F)bo arr pl rows n bs cells:
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=F) in
mapped start ->base_addr start=n2w sourceBase ->(exists c,cells c) ->
reached Qz1d.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
w2n sponge_frontier<=w2n pl ->w2n bs<=w2n bo ->block_header_floor e bs (w2n sponge_frontier) ->inv e ->
exists mv,heap_ptr_at a mv /\w2n mv<=w2n heap_limit /\inv a /\
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) /\
keccak_scratch_layout a sponge_state_address sponge_pad_address sponge_frontier /\
(forall h,heap_ptr_at e h ->w2n h<=w2n mv).
Proof.
intros inv M B Cells At Path Pl Bs Fl Ie.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(path_mapped _ _ _ _ Me R)as Ma;pose proof(reached_byte_order _ _ _ _ R)as Ba.
destruct(transaction_environment_heap start e environment_allocation M B eq_refl At)as(h & H & _ & L & _).
assert(Flo:forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x).
{ intros c x C Read;exact(prefix_catalog_read_floor e h bs pl rows n bo arr c _ H (proj2 Ie c C) Pl Bs Fl x Read). }
pose proof(environment_message_frozen_frame start e a h bo arr pl rows n bs cells _ _ M At Path H L Cells Ie Flo
(initialized_environment_sponge start e M B At))as Fa.
pose proof(frozen_inv bo arr pl rows n bs cells e h Cells Me Ie H a Ma Ba Fa)as Ia.
destruct(frozen_core_at bo arr pl rows n bs cells e h a Ma Ba Fa)as(_ & _ & (mv & Top & Grows & Lim) & Reads & _).
exists mv;split;[exact Top|split;[exact Lim|split;[exact Ia|split;[|split;[exact(initialized_environment_sponge_after start e msg_node a M B At R)|]]]]].
2:{ intros hh HH;unfold heap_ptr_at in HH,H;rewrite H in HH;injection HH as <-;exact Grows. }
assert(FaH:block_header_floor a bs (w2n sponge_frontier)).
{ apply(header_floor_frame e a bs _);[|exact Fl].
destruct Cells as(c & C);pose proof(proj2 Ie c C)as(_ & _ &(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
intros off Fit;unfold gas_cell;apply(Reads c _ C);apply read_block;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hh);lia);lia. }
intros c x C Read;exact(prefix_catalog_read_floor a mv bs pl rows n bo arr c _ Top (proj2 Ia c C) Pl Bs FaH x Read).
Qed.
End Qz185e.

Module Qz185f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz13e7 Qz319 Qz2f5 Qz436 Qz1ad Qz43d Qz17 Qz2ff Qz50 Qz31f Qz7e Qz684 Qz5 Qzae9 Qz1d Qz162 Qzde9 Qz510 Qz4b.

Open Scope N_scope.

Local Definition empty_account_family (f:mlstring):=
existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].

Example empty_catalog_globals:
forallb(fun k=>forallb(Qz2f5.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n hp ->
evaluate(empty_sender_call,s)=(None,t) ->
exists top,table_heap_frame s t hp top /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:heap_in_range s).
{ exists hp;split;[exact Ptr|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Limit;
assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) B (source_release_marks start M B)
(empty_sender_call,s)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & P & _ & _ & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")_ Run)
as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look.
destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms
ltac:(exists hp;split;[exact Ptr|lia]) Body)as(other & Q & Size & Upper).
assert(Q':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Q).
unfold heap_ptr_at in Q',P;rewrite Q' in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(empty_sender_call_frame s t hp Ms Ptr Limit Run);lia.
Qed.
End Qz185f.

Module Qz1860.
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
Import alignment.
Import Qz50 Qz357 Qz657 Qz72 Qz684 Qz185f Qzde9.
Theorem optional_return_table_frame {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,heap_ptr_at z hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
exists stop,table_heap_frame z t hp stop.
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Align Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_empty")_ Call)
as(pc & ls' & rt & rv & z' & (vs & Args & Look & Nz) & Body & Frame & Local).
rewrite(proj1 M)in Look.
assert(Empty:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Empty in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate Look].
assert(Ali:@credit_effect aligned_heap_global F (function_body guestFn_acct_empty)).
{ set(fns:=add_arena_routine allocator_only (strlit "acct_new")).
refine(credit_check_sound _ unrelated_heap_alignment fns _ (function_body guestFn_acct_empty) ltac:(vm_compute;reflexivity)).
exact(@extend_credit_env aligned_heap_global unrelated_heap_alignment F allocator_only(strlit "acct_new")allocator_aligned_heap). }
destruct(Ali (set_locals ls'(dec_clock b)) z' _ M (ex_intro _ hp(conj Hp Align))Body Logic.I)as(h & P & Al).
assert(P':heap_ptr_at u h)by(change(heap_ptr_at(state_frame u)h);rewrite Frame;exact P).
unfold heap_ptr_at in H,P';rewrite H in P';injection P' as <-.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exists stop;constructor;try assumption;try reflexivity.
+ pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys.
specialize(Keys (strlit "bs") (or_introl eq_refl));apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,b)(proj1 M)Key _ _ Call).
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call).
+ intros a Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia.
- exists hp;constructor;try assumption;try reflexivity;lia.
Qed.
End Qz1860.

Module Qz1861.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748 Qz305.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Import Qz17f1 Qz3b5 Qz3b1.
Import Qz17f2 Qz3b0.
Import Qz17f3 Qz401.
Import Qz17f4.


Definition preceding_journal_words (aa top:word 64) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n aa<=w2n a /\w2n a+8<=w2n top;
holds:=fun m=>forall a,w2n aa<=w2n a ->w2n a+8<=w2n top ->m a=old a|}.
intros m m' Same H a Lower Upper;rewrite(Same a(conj Lower Upper));exact(H a Lower Upper).
Defined.


Import Qz3c Qz4ef.
End Qz1861.

Module Qz1862.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Import Qz17f1 Qz3b5 Qz3b1.
Import Qz17f2 Qz3b0.
Import Qz17f3 Qz401.
Import Qz17f4.
Import Qz1861 Qz3c Qz305.
Import Qz436.



Definition creation_sender_frame {F}(start:state 64 F):=forall s aa ak hp,
reached Qz1d.entry_call start create_branch s ->has_word s(strlit "aa")aa ->has_word s(strlit "ak")ak ->
heap_ptr_at s hp ->destination_tables s aa ak hp ->forall vs pc ls rt result z,
extra.OPT_MMAP(eval s)[loc "sender"]=Some vs ->lookup_code(code s)(strlit "get_account")vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->
forall a,w2n aa<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory s a.
End Qz1862.

Module Qz1863.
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

Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz356 Qz40a.
Import Qz464 Qz51 Qz8c.
Definition sender_tx_table (off:N):exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition sender_record_read:=panLang.Call(Some(None,None))(strlit "htab_set")[sender_tx_table 8;loc "addr";Const(n2w 1)]:prog 64.
Definition sender_overlay_args:=[sender_tx_table 16;loc "addr"].
Example sender_lookup_reads:arithmetic_reader 8(strlit "htab_get")=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1863.

Module Qz1864.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Import Qz17f1 Qz3b5 Qz3b1.
Import Qz17f2 Qz3b0.
Import Qz17f3 Qz401.
Import Qz17f4.
Import Qz1861 Qz3c Qz305.
Import Qz436.

Import Qz1862 Qz1863 Qzae9.
Import Qz183 Qz157 Qz956 Qz959 Qz149d.


Lemma sender_tx_table_read {F}(s:state 64 F) ts off tab:FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
leaf_table_slot s ts off tab ->eval s(sender_tx_table off)=Some(ValWord tab).
Proof.
intros Ptr [Dom W];unfold gas_cell in W;change(eval s(panLang.Load One(gas_addr(strlit "ts")off))=Some(ValWord tab)).
cbn [eval];rewrite(gas_address_eval s _ ts off Ptr);cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _) as[Yes|No];[rewrite W;reflexivity|contradiction].
Qed.
End Qz1864.

Module Qz1865.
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

Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz356 Qz40a.
Import Qz55f Qz558 Qz176 Qz153 Qz55d Qz154 Qz4c Qz64 Qz3e Qz7e.
Import Qz50 Qz955 Qz5a8 Qz586 Qz15a Qz183 Qz16f Qz15b Qz49 Qz187 Qz55b.
Import Qz956 Qz52b Qz186.
Import Qz39b Qz54c Qz157 Qzdb.
Import alignment byte.
Import Qz149d Qz535 Qz560 Qz549.
Definition sender_search_cells (tab keys stride nodes key:word 64)(live:word 64->Prop)(a:word 64):Prop:=
(exists i,In i [0;8;32;40;56] /\a=(tab+n2w i)%w) \/
(exists j off,live j /\In off [8;16;24] /\a=node_field_word nodes j(n2w off)) \/
(exists i,i<20 /\a=byte_align(key+n2w i)%w) \/
(exists j i,live j /\i<20 /\a=byte_align(sender_leaf_key keys stride j+n2w i)%w).
Definition sender_search_view {F}(s:state 64 F) tab keys stride nodes root key live tag (accept:word 64->word 64->Prop):=
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 root /\ordered_nodes s nodes(n2w 160)live tag /\live root /\
forall leaf,live leaf ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=n2w 160)root leaf ->
leaf<>n2w 0 /\~different_keys s(sender_leaf_key keys stride leaf)key 20 /\accept nodes leaf.
Lemma sender_search_view_index {F}(s:state 64 F) tab keys stride nodes root key live tag accept:
sender_search_view s tab keys stride nodes root key live tag accept ->resident_sender_index s tab key accept.
Proof. intros V;exists keys,stride,nodes,root,live,tag;exact V. Qed.
Lemma sender_search_frame {F}(s t:state 64 F) tab keys stride nodes root key live tag accept:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,sender_search_cells tab keys stride nodes key live a ->memory t a=memory s a) ->
sender_search_view s tab keys stride nodes root key live tag accept ->sender_search_view t tab keys stride nodes root key live tag accept.
Proof.
intros Dom Endian Keep (Size & Stride & Keys & Ns & Root & Order & Top & Member).
assert(Header:forall i v,In i [0;8;32;40;56] ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v Listed [D W];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|left;exists i;auto]]. }
assert(Nodes:forall j off,live j ->In off [8;16;24] ->memory t(node_field_word nodes j(n2w off))=memory s(node_field_word nodes j(n2w off))).
{ intros j off J O;apply Keep;right;left;exists j,off;auto. }
assert(Field:forall j off val,live j ->In off [8;16;24] ->valid_field s nodes j off val ->valid_field t nodes j off val).
{ intros j off val Live L [W D];split;[unfold node_link;rewrite Nodes by assumption;exact W|rewrite Dom;exact D]. }
assert(Tree:ordered_nodes t nodes(n2w 160)live tag).
{ intros j Live;destruct(Order j Live)as(V & B & Kids);split;[apply Field;[exact Live|cbn;tauto|exact V]|split;[exact B|]].
intros Diff;destruct(Kids Diff)as(l & h & L & H & Rest);exists l,h;split;[apply Field;[exact Live|cbn;tauto|exact L]|split;[apply Field;[exact Live|cbn;tauto|exact H]|exact Rest]]. }
assert(Query:forall i,i<20 ->loaded_byte t(key+n2w i)%w=loaded_byte s(key+n2w i)%w).
{ intros i Small;unfold loaded_byte,mem_load_byte;rewrite Dom,Endian,Keep;[reflexivity|right;right;left;exists i;auto]. }
assert(Walk:forall j leaf,lookup_path(lookup_next t nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf ->live j ->
lookup_path(lookup_next s nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf).
{ intros j leaf Path;induction Path as[j Stop|j c leaf Go Step Path IH];intros J;[constructor;exact Stop|].
destruct(Order j J)as(_ & Bound & Kids).
assert(Branch:tag j<>n2w 160)by(intro Eq;apply Go;right;exact Eq).
destruct(Kids Branch)as(l & h & [L _] & [H _] & Ll & Lh & _).
assert(Bits:w2n(tag j)/8<20).
{ change(w2n(tag j)<=160)in Bound;assert(w2n(tag j)<>160)by(intro Eq;apply Branch;rewrite <-(n2w_w2n(tag j)),Eq;reflexivity);lia. }
unfold lookup_next,key_bit in Step;rewrite Query in Step by exact Bits.
destruct(loaded_byte s(key+n2w(w2n(tag j)/8))%w)as[x|]eqn:X in Step;[|discriminate].
cbn[option_map]in Step;destruct(byte_hit (w2n x) (w2n(tag j) mod 8))eqn:Bit in Step;
unfold node_word in Step;rewrite Nodes in Step by(exact J||cbn;tauto);unfold node_link in L,H;rewrite ?L,?H in Step;injection Step as <-.
all: eapply path_edge;[exact Go|unfold lookup_next,key_bit;rewrite X;cbn[option_map];rewrite Bit;unfold node_word;rewrite L||rewrite H;reflexivity|apply IH;assumption]. }
unfold sender_search_view;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split;[exact Tree|split;[exact Top|]]]]]]].
intros j J Path;destruct(Member j J (Walk root j Path Top))as(NZ & Equal & Perm);split;[exact NZ|split;[|exact Perm]].
intros(i & x & y & Bound & X & Y & Diff);apply Equal;exists i,x,y;rewrite Query in Y by exact Bound.
unfold loaded_byte,mem_load_byte in X;rewrite Dom,Endian,Keep in X by(right;right;right;exists j,i;auto);auto.
Qed.
End Qz1865.

Module Qz1866.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Import Qz17f1 Qz3b5 Qz3b1.
Import Qz17f2 Qz3b0.
Import Qz17f3 Qz401.
Import Qz17f4.
Import Qz1861 Qz3c Qz305.
Import Qz436.

Import Qz1862 Qz1863.
Import Qz183 Qz157 Qz956 Qz959 Qz149d.
Import Qz1864 Qzae9.
Import Qz1865.
Import Qz958.
Definition sender_protected_pair {F}(s:state 64 F) (key:word 64)(protect:word 64->Prop):=
exists ts readtab overlay rk rs rn rr rl rt ok os on_ oroot ol ot,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\leaf_table_slot s ts 8 readtab /\leaf_table_slot s ts 16 overlay /\
sender_search_view s readtab rk rs rn rr key rl rt
(fun n i=>let lane:=node_field_word n i(n2w 8) in memory s lane=Word(n2w 1) \/ ~protect lane /\lane<>(ts+n2w 16)%w /\~sender_search_cells overlay ok os on_ key ol lane) /\
sender_search_view s overlay ok os on_ oroot key ol ot (fun _ _=>True).
Lemma sender_protected_read_hit {F}(s en u:state 64 F) key (protect:word 64->Prop):
mapped s ->mapped en ->has_word en(strlit "addr")key ->memory en=memory s ->globals en=globals s ->be en=be s ->
sender_protected_pair s key protect ->evaluate(sender_record_read,en)=(None,u) ->
globals u=globals en /\(forall a,protect a ->memory u a=memory en a) /\
(forall args ls result z,extra.OPT_MMAP(eval u)sender_overlay_args=Some args ->
lookup_code guest_table(strlit "htab_get")args=Some(function_body guestFn_htab_get,(ls,Comb[One;One])) ->
evaluate(function_body guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return result),z) ->
exists value,result=panSem.RStruct[ValWord(n2w 1);value]).
Proof.
intros M Me Key Mem Globals Endian Pair Write.
destruct Pair as(ts & readtab & overlay & rk & rs & rn & rr & rl & rt_ & ok & os & on_ & oroot & ol & ot &
Ts & [D8 W8] & [D16 W16] & Read & Overlay).
assert(Dom:memaddrs en=memaddrs s).
{ rewrite(proj2 Me);symmetry;exact(proj2 M). }
assert(Gts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord ts)) by(rewrite Globals;exact Ts).
assert(R8:eval en(sender_tx_table 8)=Some(ValWord readtab)).
{ apply(sender_tx_table_read en ts 8 readtab Gts);split;[rewrite Dom;exact D8|unfold gas_cell;rewrite Mem;exact W8]. }
destruct(evaluate_invariants _ _ _ _ Write) as(DomU & _ & EndU & _).
destruct(ordinary_call_exit _ _ _ _ _ Write Logic.I) as(args & pc & ls & rt & val & z & A & L & SetRun & _ & ->).
change(extra.OPT_MMAP(eval en)[sender_tx_table 8;loc "addr";Const(n2w 1)]=Some args) in A;cbn [extra.OPT_MMAP] in A.
change(eval en(loc "addr")=Some(ValWord key)) in Key;rewrite R8,Key in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetRun with evaluate(_,?st)=_=>set(entry:=st) in * end.
lazymatch type of Read with sender_search_view _ _ _ _ _ _ _ _ _ ?accept =>
assert(View:sender_search_view entry readtab rk rs rn rr key rl rt_ accept)
by(apply(sender_search_frame s entry _ _ _ _ _ _ _ _ _ Dom Endian);[intros a _;exact(f_equal(fun m=>m a)Mem)|exact Read]) end.
pose proof(sender_search_view_index _ _ _ _ _ _ _ _ _ _ View)as Index.
destruct(resident_sender_set_exact entry z readtab key (Word(n2w 1)) val _ Me eq_refl eq_refl eq_refl Index SetRun)
as(G & nodes & leaf & Lane & New & Keep).
assert(Stable:forall a,protect a \/ a=(ts+n2w 16)%w \/sender_search_cells overlay ok os on_ key ol a ->memory z a=memory s a).
{ intros a Watched;destruct(classical_dec(a=node_field_word nodes leaf(n2w 8)))as[->|Apart].
- destruct Lane as[Old|(Low & Miss & Sep)];[exact(eq_trans New(eq_sym Old))|].
destruct Watched as[Pr|[E|Cell]];contradiction.
- rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem). }
split;[exact G|split].
- intros a Pr;rewrite Mem;apply Stable;left;exact Pr.
- intros qs qls result done_ QA QL Query.
set(after:=set_locals(locals en)z) in *.
assert(Over:sender_search_view after overlay ok os on_ oroot key ol ot (fun _ _=>True)).
{ apply(sender_search_frame s after _ _ _ _ _ _ _ _ _ (eq_trans DomU Dom)(eq_trans EndU Endian));[|exact Overlay].
intros a Cell;apply Stable;right;right;exact Cell. }
assert(R16:eval after(sender_tx_table 16)=Some(ValWord overlay)).
{ apply(sender_tx_table_read after ts);[change(globals after) with(globals z);rewrite G;exact Gts|].
split;[rewrite DomU,Dom;exact D16|change(memory z(ts+n2w 16)%w=Word overlay);rewrite Stable by (right;left;reflexivity);exact W16]. }
change(extra.OPT_MMAP(eval after)[sender_tx_table 16;loc "addr"]=Some qs) in QA;cbn [extra.OPT_MMAP] in QA.
change(eval after(loc "addr")=Some(ValWord key)) in Key;rewrite R16,Key in QA;injection QA as <-.
assert(Fg:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in QL;rewrite Fg in QL;destruct(_ && _)%bool in QL;[injection QL as <-|discriminate QL].
lazymatch type of Query with evaluate(_,?st)=_=>apply(resident_sender_lookup st done_ overlay key result (mapped_preserved _ entry _ _ SetRun Me) eq_refl eq_refl (sender_search_view_index after _ _ _ _ _ _ _ _ _ Over) Query) end.
Qed.
Import Qz1863 Qz464.
Theorem optional_sender_hit_full {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
exists u vs ls rv z,evaluate(sender_record_read,s)=(None,u) /\extra.OPT_MMAP(eval u)sender_overlay_args=Some vs /\
lookup_code guest_table(strlit "htab_get")vs=Some(function_body guestFn_htab_get,(ls,Comb[One;One])) /\
evaluate(function_body guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
(forall value,rv=panSem.RStruct[ValWord(n2w 1);value] ->ret=value /\memory_globals t=memory_globals u).
Proof.
intros C Run;destruct(returning_sequence sender_record_read _ _ _ _ eq_refl Run) as(u & Write & Read).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Read) as(vs & pc & ls & rt & rv & z & last & A & L & Get & Tail & ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Write) C) as Cu;rewrite Cu in L.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists u,vs,ls,rv,z;split;[exact Write|split;[exact A|split;[exact L|split;[exact Get|]]]].
intros value ->.
pose proof(arithmetic_reader_sound 8 (strlit "htab_get") sender_lookup_reads vs _ ls _ L (set_locals ls(dec_clock u)) z _ Cu Get) as Data.
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail.
cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;rewrite(evaluate_eqn(panLang.Return _)) in Tail;cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;destruct(_<=?_) in Tail;[injection Tail as -> <-|discriminate Tail];split;[reflexivity|exact Data].
Qed.
End Qz1866.

Module Qz1867.
Import finite_map alist.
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
Import alignment.
Import Qz50 Qz357 Qz657 Qz72 Qz684 Qz185f Qzde9.
Import Qz1471 Qz1860 Qz1866 Qz14f7 Qz1863 Qz1865 Qzdf8 Qz17e8 Qz1853 Qz1565.
Definition creation_globals:=strlit "keccak_st"::strlit "keccak_pad"::decoder_catalog_globals.
Example empty_keeps_creation_globals:forallb(fun k=>forallb(Qz2f5.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)creation_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem optional_return_globals {F}(s t:state 64 F)ret args ls result z:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)[loc "addr"]=Some args ->lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) ->
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->
forall k,List.In k creation_globals ->FLOOKUP(globals t)k=FLOOKUP(globals z)k.
Proof.
intros M Run A L Get k Member;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls' & rt & val & mid & last & Args & Look & Call & Tail & ->).
assert(vs=args)by congruence;subst vs;rewrite(proj1 M),L in Look;inversion Look;subst pc ls' rt.
change(evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid)) in Call;rewrite Get in Call;inversion Call;subst val mid.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Ec)| ->];[|reflexivity].
pose proof empty_keeps_creation_globals as Keys;apply List.forallb_forall with(x:=k) in Keys;[|exact Member];apply Bool.andb_true_iff in Keys as(C & Good).
exact(run_keeps_key _ _ C (empty_sender_call,b)(proj1(mapped_preserved _ _ _ _ Get M))Good _ _ Ec).
Qed.
Theorem account_overlay_frame {F}(s t:state 64 F)ret key hp protect:
mapped s ->has_word s(strlit "addr")key ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sender_protected_pair s key protect ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) /\
(forall a,protect a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall k,List.In k creation_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Key Hp Al Fit Pair Run.
destruct(optional_return_table_frame s t ret M Run)as(args & ls & r & z & A & L & Get & Post).
pose proof(optional_return_globals s t ret args ls r z M Run A L Get)as G.
cbn [extra.OPT_MMAP]in A;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in A;injection A as <-.
assert(Fo:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fo in L;destruct(_ && _)%bool in L;[injection L as <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(optional_sender_hit_full en z r(proj1 M)Get)as(u & qs & qls & rv & zq & Mark & QA & QL & Query & Hit).
destruct(sender_protected_read_hit s en u key protect M M Addr eq_refl eq_refl eq_refl Pair Mark)as(Gu & Older & Found).
destruct(Found qs qls rv zq QA QL Query)as(value & ->).
destruct(Hit value eq_refl)as(_ & Ez).
assert(Gz:globals z=globals s)by(exact(eq_trans(f_equal snd Ez)Gu)).
destruct(Post hp ltac:(unfold heap_ptr_at;rewrite Gz;exact Hp)Al Fit)as(stop & [_ Top Al' Span _ _ _ _ End]).
split;[exists stop;auto|split].
- intros a Pr Lo;rewrite End by exact Lo;rewrite(f_equal fst Ez : memory z=memory u);exact(Older a Pr).
- intros k In;rewrite(G k In),Gz;reflexivity.
Qed.

Import Qz17e7 Qz17f5 Qz173e Qz7e.
Definition creation_watched {F}(m:state 64 F)h0 bs pl rows n bo arr(cells:word 64->Prop)(a:word 64):=
w2n h0<=w2n a \/exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a.
Theorem creation_call_from_sender_pair {F}(m u:state 64 F)h0 bo arr pl rows n bs cells minimum key:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
has_word u(strlit "sender")key ->sender_protected_pair u key(creation_watched m h0 bs pl rows n bo arr cells) ->
creation_call_at m h0 bo arr pl rows n bs cells u minimum.
Proof.
intros H0 Im Name Pair t b ls rt val(vs & Args & Look & Tick)Run Cut Mu Bu Pu hu Hu Au Lu.
cbn [extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key)) in Name;rewrite Name in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(account_overlay_frame en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top & Top & Al & Span) & W & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Core.
assert(Low:w2n h0<=w2n hu).
{ destruct Core as(_ & _ & (h & Old & Range) & _);unfold heap_ptr_at in Hu,Old;rewrite Hu in Old;injection Old as <-;lia. }
split.
- apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Core).
+ exact(mapped_preserved _ _ _ _ Run Mu).
+ exact(eq_trans Bt Bu).
+ exists top;split;[exact Top|lia].
+ intros a Rd;destruct Rd as(c & C & R);apply(W a (or_intror(ex_intro _ c(conj C R)))).
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a C R);lia.
+ intros k K;exact(G k (or_intror(or_intror K))).
- split;[intros a Lo;apply(W a (or_introl Lo))|split;[exists top;auto|]].
exact(conj D(conj Bt(conj(G _ (or_introl eq_refl))(G _ (or_intror(or_introl eq_refl)))))).
Qed.

Lemma resident_lookup_word {F}(u:state 64 F) key minimum x:
mapped u ->has_word u(strlit "sender")key ->sender_protected_pair u key (fun a=>a=x) ->
creation_lookup_word u minimum x.
Proof.
intros Mu Name Pair t b ls rt val(vs & Args & Look & Tick)Run Cut hu Hu Au Lu Below.
cbn [extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key)) in Name;rewrite Name in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(account_overlay_frame en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top & Top & Al & Span) & W & G).
exact(W x eq_refl Below).
Qed.
End Qz1867.

Module Qz1868.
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
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.
Import Qz5d7 Qz5de Qz17f9 Qz5d2.
Definition precompile_install_mark(p:prog 64):=match p with
|panLang.Call(Some(Some(Global,k),None)) f _=>bool_decide(k=precompile_global) && bool_decide(f=strlit "alloc")
|_=>false end.
Example precompile_floor_checks:
forallb(excluded_entry precompile_install_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry precompile_install_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_array_install {F} a b (s dest:state 64 F) p:
code s=guest_table ->precompile_install_mark(Seq a b)=false ->excludes_site precompile_install_mark early_calls a=true ->precompile_install_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 precompile_floor_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem precompile_install_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
precompile_install_mark p=true ->reached Qz1d.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_array_install first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_array_install sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_array_install sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ precompile_install_mark (proj2 precompile_floor_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.

Lemma warming_allocation_origin:aa_node=bind_addresses.
Proof. reflexivity. Qed.
Theorem precompile_below_aa {F}(start sn:state 64 F) tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start aa_node sn ->heap_ptr_at sn tab ->
exists base,FLOOKUP(globals sn)precompile_global=Some(ValWord base) /\w2n base+360<=w2n tab.
Proof.
intros M B At H;rewrite warming_allocation_origin in At.
destruct(source_address_allocation start sn M B At)as(base & P & hp & Top & R).
unfold heap_ptr_at in H;rewrite H in Top;injection Top as <-;exists base;split;[exact P|lia].
Qed.
End Qz1868.

Module Qz1869.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz431 Qz4 Qz7e Qz19d Qz3 Qz5 Qz1a3 Qz5d7 Qz5d6 Qz5d8 Qz2f4 Qz1d Qz437 Qz17 Qz1a2 Qz684 Qz50 Qz2a3 Qz1ce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz9bf Qz1868 Qz17f9 Qz5d2 Qz5d7 Qz5d8 Qz5de Qz5dd Qz2f5 Qz436 Qz400 Qz5d3 Qz2a0 Qz17 Qz40a Qz162 Qz2f9 Qz2ff Qz1113 ProtectedGlobal Qz523.
Example before_aa_fork:forallb(excluded_entry address_mark fork_startup)(functions guestAst)=true /\
init_spine address_mark fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\address_mark aa_node=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem aa_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start aa_node s ->
exists u v ret last,reached Qz1d.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last aa_node s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_aa_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main aa_node s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz1d.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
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

Lemma returned_precompile_floor {F}(start u v:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start fork_code u ->
evaluate(fork_code,u)=(Some(panSem.Return ret),v) ->
exists base,FLOOKUP(globals v)precompile_global=Some(ValWord base) /\w2n sponge_frontier<=w2n base.
Proof.
intros M B At Run;pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite(split_sequence_evaluate 2 fork_code u)in Run;change(evaluate(Seq fork_prefix(snd(split_sequence 2 fork_code)),u)=(Some(panSem.Return ret),v))in Run.
destruct fork_effects as(P & Suf & Safe & Flow & Shape);rewrite Shape in Run.
destruct(returning_sequence _ _ _ _ _ Flow Run)as(mid & Before & Rest).
destruct(returning_sequence array_install fork_suffix mid v ret eq_refl Rest)as(last & Alloc & Tail).
pose proof(split_sequence_tail 2 fork_code u mid Before)as Into;rewrite Shape in Into.
assert(Site:reached Qz1d.entry_call start array_install mid).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ At Into)|apply seq_left_run]. }
destruct(precompile_install_floor start mid array_install M B eq_refl Site)as(base & Hp & Low & High).
assert(A:evaluate(allocate_global_bytes precompile_global 360,mid)=(None,last))by(rewrite evaluate_eqn in Alloc|-*;exact Alloc).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(allocate_global_layout mid last precompile_global 360 base (proj1 Mm) Hp High eq_refl A)as(_ & _ & _ & G).
assert(Ptr:FLOOKUP(globals last)precompile_global=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
exists base;split;[|exact Low].
rewrite(run_keeps_key _ _ (proj1(proj2(proj2 fork_site_checked)))(fork_suffix,last) (proj1(mapped_preserved _ _ _ _ Alloc Mm)) Safe _ _ Tail);exact Ptr.
Qed.
Theorem ordinary_precompile_seed {F}(start sn:state 64 F)tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start aa_node sn ->heap_ptr_at sn tab ->
exists base,FLOOKUP(globals sn)precompile_global=Some(ValWord base) /\w2n sponge_frontier<=w2n base /\w2n base+360<=w2n tab.
Proof.
intros M B Site Hp.
destruct(aa_after_fork start sn(proj1 M)Site)as(u & v & ret & last & At & Run & G & Path & Cl).
destruct(returned_precompile_floor start u v ret M B At Run)as(base & Ptr & Low).
destruct fork_site_checked as(_ & _ & Safe & Post).
assert(P:FLOOKUP(globals sn)precompile_global=Some(ValWord base))by(rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ Cl Post Path)),G;exact Ptr).
destruct(precompile_below_aa start sn tab M B Site Hp)as(b & Pb & Hi);rewrite P in Pb;injection Pb as <-.
exists base;auto.
Qed.

Theorem precompile_warming_region {F}(start sn s1:state 64 F)tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start aa_node sn ->heap_ptr_at sn tab ->
reached aa_node sn aa_cont s1 ->
exists base,FLOOKUP(globals s1)precompile_global=Some(ValWord base) /\w2n sponge_frontier<=w2n base /\w2n base+360<=w2n tab.
Proof.
intros M B At Hp To;destruct(ordinary_precompile_seed start sn tab M B At Hp)as(base & P & Bounds).
destruct(aa_after_fork start sn(proj1 M)At)as(u & v & ret & last & _ & _ & _ & Path & C).
destruct fork_site_checked as(_ & _ & Safe & Post).
exists base;split;[|exact Bounds].
rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ C Post (reached_trans _ _ _ _ _ _ Path To))).
rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ C Post Path))in P;exact P.
Qed.
End Qz1869.

Module Qz186a.
Import Base Classical.
Import words.
Import panSem.
Import Qz184e Qz17e7 Qz17e8 Qz14f7 Qz9fd Qzd60 Qz162 Qz7e Qz4b Qzc30 Qz1444 Qz17e0 Qz1433 Qz6b0 Qz6b5 Qz67b Qz1822 Qz173e Qz17.
Open Scope N_scope.

Theorem frozen_receipt_rows {F}(s t:state 64 F)hp bs pl rows n bo arr ws (cells:word 64->Prop):
mapped s ->mapped t ->be t=be s ->heap_ptr_at s hp ->cells ws ->
prior_withdrawal_catalog s bo arr pl rows n bs ws ->block_receipt_rows s bs bo arr ->
frozen bo arr pl rows n bs cells s hp t ->block_receipt_rows t bs bo arr.
Proof.
intros M Mt Byte H Ws Cat Sep Fr.
destruct(frozen_core_at bo arr pl rows n bs cells s hp t Mt Byte Fr)as(_ & _ & _ & Reads & _).
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Mt),(proj2 M);reflexivity).
destruct Cat as(_ & _ & (h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _) & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
pose proof(ProofBatch0074.Qz17e0.append_block_slots s t bs hp items ltac:(lia) Dom
(fun a Inside=>Reads ws a Ws (read_block s hp bs pl rows n bo arr ws a Inside)) Bind)as Bt.
assert(G:instance_group t hp(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp hp _ items Group (N.le_refl _) Dom Byte).
intros item b len a I Seg Cell;apply(Reads ws a Ws);eapply read_table;
[exact(proj1(proj1 Group item I))|exact Seg|exact Cell|left;exists log,buf,items;auto]. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(bound_instance_list_unique t top hp bs _ xs items Slots Bt Ready (fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind (fun q I=>proj1(proj1 Group q I))).
Qed.
End Qz186a.

Module Qz186b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import Qz751 Qz17dd Qz1853 Qz17e9 Qz19d Qz17e8 Qz17f8 Qz2c8 Qz31f Qz17de Qz1741 Qz1857 Qz461 Qz464 Qz191 Qz1569 Qz17dc Qz17f9 Qzdf8 Qz1425 Qz248.
Import alignment.
Import Qz1858 Qz46.
Import Qz17e8 Qz17e9 Qz17dd Qz17de Qz1741 Qz17e7 Qz100d Qz93e Qz634 Qz5da Qz5db Qz5d9 Qz5f9 Qz2f4 Qz248 Qz70 Qz19f Qz4b Qz63 Qz2f9 Qze6d Qz73d Qz461 Qz4b2 Qz466 Qz2f5 Qz1097 Qz149d Qz39b Qz3fa Qz3fc Qz6a2 Qz400 Qz17f4 Qz14f Qza4 Qz436 Qz7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz17f5 Qz1859 Qz17e7 Qz14f7.
Local Abbreviation body:=environment_message_cut.
Import Qz185c Qz185a Qz185b Qz51 Qzdf8 Qz17e8 Qz17dc Qz17dd Qz1857.
Section Words.
Context {F:Type}(m:state 64 F)(h st pad word:word 64).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h.
Hypothesis L0:w2n h<=w2n heap_limit.
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Hypothesis Above:w2n sponge_frontier<=w2n word.
Hypothesis Below:w2n word+8<=w2n h.
Local Abbreviation P:=(fun t=>memory t word=memory m word).
Lemma word_same (u t:state 64 F):memory_globals t=memory_globals u ->P u ->P t.
Proof. intros E;cbv beta;rewrite(f_equal fst E:memory t=memory u);auto. Qed.
Lemma word_memcpy q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->
Qz185a.memcpy_index_ok m q args ->preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
cbv beta;rewrite(Keep word Below);exact Pu.
Qed.
Lemma word_keccak q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(Qz185a.reached_sponge m Mm st pad Layout q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad (fun a=>a=word)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a ->;change(w2n sponge_frontier)with 2701132496 in Above;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])
Run)as Keep.
cbv beta;rewrite(Keep word eq_refl);exact Pu.
Qed.
Lemma word_stores q:List.In q environment_message_sites ->environment_store q=true ->preserves_phrase body m P q.
Proof.
intros Member Store;destruct q;try discriminate Store.
intros u r t At Pu Run Flow;pose proof(path_mapped _ _ _ _ Mm At)as Mu.
assert(Dest:exists dst,eval u e=Some(ValWord dst) /\w2n h<=w2n dst).
{ destruct(fresh_target e)eqn:Fresh.
- exact(fresh_store_base m h (proj1 Mm) H0 L0 e e0 u At Fresh).
- assert(Only:List.In (panLang.Store e e0)(filter(fun q=>environment_store q && negb(fresh_mark q))environment_message_sites)).
{ apply filter_In;split;[exact Member|rewrite Store;cbn[fresh_mark];rewrite Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[Eq|[]];injection Eq as <- <-.
exact(Qz185b.listed_store_above m u h word Mm H0 L0 ltac:(lia) At). }
destruct Dest as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e0)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
cbn[memory set_memory];rewrite(Qz70.stores_above _ _ _ _ _ Lo W word ltac:(lia));exact Pu.
Qed.
End Words.

Import Qz464 Qz248 Qz1741 Qz17de Qz17e9 Qz17f9 Qz17f8 Qz2c8 Qz191 Qz634 Qz5da Qz751.
Definition tracked_allocator_site q:=match q with
|DecCall _ _ f _ _|Call _ f _=>negb(allocator_site f) || tracked_observer q|_=>true end.
Example environment_allocators_tracked:forallb tracked_allocator_site environment_message_sites=true.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_message_word {F}(m a:state 64 F)h st pad x:
mapped m ->heap_ptr_at m h ->w2n h<=w2n heap_limit ->keccak_scratch_layout m st pad sponge_frontier ->
caller_path mark_msg msg_node a environment_allocation m ->
w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory a x=memory m x.
Proof.
intros Mm H0 L0 Layout Path Above Below.
set(P:=fun t:state 64 F=>memory t x=memory m x).
destruct checked_environment_message_spine as(Check & Only & _).
assert(Ok:spine_ok environment_message_cut m P mark_msg environment_message_cut).
{ apply(spine_check_sound environment_message_cut m P (word_same m x)
prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(word_same m x u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mm)_ _ A)E).
+ apply(word_stores m h x Mm H0 L0 Above Below q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(word_same m x u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.

assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
assert(Tracked:tracked_observer q=true).
{ pose proof environment_allocators_tracked as E;apply List.forallb_forall with(x:=q)in E;[|exact In].
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
cbn[tracked_allocator_site]in E;rewrite Alloc in E;exact E. }
destruct(observed_output_floor tracked_observer body m u q(w2n h)tracked_observer_checked(proj1 Mm)
environment_floor_checked ltac:(exists h;split;[exact H0|lia]) Rloc Tracked)as(hu & Hu & Low & High).
destruct(allocator_effect u t f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_ & Keep & _).
unfold P in *;rewrite(Keep x ltac:(lia));exact Pu.
* pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q) in Good;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(word_memcpy m h x Mm H0 L0 Above Below q args Good Here(ordinary_copy_indices m h q args Mm H0 L0 In Here)).
-- exact(word_keccak m h st pad x Mm H0 L0 Layout Above Below q args Good Here). }
apply(cut_path_preserves_head body m P mark_msg
ltac:(intros s t E;unfold P;rewrite(f_equal(@memory _ _)E:memory t=memory s);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ m Path (reached_root _ _) Ok);reflexivity.
Qed.
End Qz186b.

Module Qz186c.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz2a5 ProtectedGlobal Qz5ea Qz437 Qz1817 Qz13e7 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51 Qz1557.

Lemma ordinary_lookup_data {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra cell directory floor:
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Data Dom Byte L C;pose proof L as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
assert(Stop:heap_ptr_at t h)by(unfold heap_ptr_at;now rewrite Gl).
destruct(active_catalog_older_frame s t h h bs pl rows n bo arr tx log buf cell directory floor M Group C H Stop A
ltac:(lia) Dom Byte (fun a _ _=>f_equal(fun m=>m a)Mem) ltac:(intros;rewrite Gl;reflexivity))as(Gt & Ct).
split;[|exact Ct].
exact(ordinary_mark_layout_older s t bs pl rows n bo arr tx log buf extra h h L Gt H Stop (N.le_refl _) Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qz186c.

Module Qz186d.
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
Theorem ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut.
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
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
forall base len a,extra base len ->contained_word base len a ->memory mid a=memory b a).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(fun _ _ _ _ _=>eq_refl)))].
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
intros base len a Own [_ EndA];specialize(Ext hp Hp base len Own);apply Keep;lia. }
destruct Transition as(Lm & Cm & Words);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
split;[exact Lt|split;[exact Ct|]];intros base len a Own A.
change(memory(state_frame t)a=memory s a);rewrite Result.
exact(eq_trans(Words base len a Own A)(Saved base len a Own A)).
Qed.
End Qz186d.

Module Qz186e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz516 Qz511 Qz4be Qz4bf Qz191 Qz17 Qz4da Qz2ff Qz51 Qz7e Qz1d Qz1012.

Open Scope N_scope.

Local Abbreviation check_body:=(function_body guestFn_check_transaction).
Local Definition get_sender_mark(p:prog 64):bool:=
match p with DecCall name One f [Var Local addr] (Dec next _ _ _)=>
bool_decide(name=strlit "acct")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "sender")&&
bool_decide(next=strlit "base_fee")
|_=>false end.

Definition first_sender_account_site:prog 64:=
match prefix_target get_sender_mark[strlit "sender"]check_body with
|Some p=>p
|None=>panLang.Skip
end.









Import extra.
Import Qz2f4 Qz46b Qz31c Qz320 Qz31f Qz34f Qz5 Qz162 Qz4b.
Import alignment.




Local Definition check_name:=strlit "check_transaction".
















Local Opaque guest_table.
End Qz186e.

Module Qz186f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzcec Qz9b7 Qz3 Qz2f5 Qz46b Qz99a Qzd18 Qz99b Qz9e3 Qz942 Qz19d Qz7e Qz890 Qz5 Qz1d Qzc97 Qzaea.

Open Scope N_scope.

Local Fixpoint preceding_calls(p:prog 64):list funname:=
if tail_marker p then [] else
match p with
| Seq a b|If _ a b=>preceding_calls a++preceding_calls b
| While _ b|Dec _ _ _ b=>preceding_calls b
| DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
| Call _ f _=>[f]
| _=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
| S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(body_named f)++tail)
| _,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000 [](preceding_calls Qz1d.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.

Local Example witness_after_initialization:
forallb(cut_entry tail_marker witness_read_suffix before_name)(functions guestAst)=true /\
before_cut tail_marker witness_read_suffix before_name Qz1d.entry_call=true /\
before_cut tail_marker witness_read_suffix before_name after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example nibble_stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque functions keeps_key Qz2f5.entry_ok forallb.

Theorem indexed_witness_nibble_order input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start after_block_read s ->
allocated_before_block s nibble_key 64.
Proof.
intros D start Visit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & st & K & Before & After).
pose proof(reached_selected tail_marker _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt initial k st D Before)as(bs & ptr & B & P & Fit).
pose proof(path_code _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Code
(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Code nibble_stable After));exact P.
Qed.

Import Qz186e.
Local Definition sender_read(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.
Local Example sender_read_after_initialization:
forallb(cut_entry tail_marker sender_read before_name)(functions guestAst)=true /\
before_cut tail_marker sender_read before_name Qz1d.entry_call=true /\
before_cut tail_marker sender_read before_name first_sender_account_site=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem sender_read_nibble_order input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start first_sender_account_site s ->
allocated_before_block s nibble_key 64.
Proof.
intros D start Visit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_read_after_initialization as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & st & K & Before & After).
pose proof(reached_selected tail_marker _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt initial k st D Before)as(bs & ptr & B & P & Fit).
pose proof(path_code _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Code
(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Code nibble_stable After));exact P.
Qed.
End Qz186f.

Module Qz1870.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz2a5 ProtectedGlobal Qz5ea Qz437 Qz1817 Qz13e7 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51 Qz1557.

Import extra.
Import Qz186c Qz186d Qz186e Qz186f Qz2f9.
Local Abbreviation account := (function_body guestFn_get_account).
Local Definition read_tail := match first_sender_account_site with DecCall _ _ _ _ body=>body|_=>Skip end.
Local Example first_read_shape:first_sender_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]read_tail.
Proof. reflexivity. Qed.
Definition high_account_regions bs pl rows n bo arr tx log buf b len :=
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx b len /\w2n bs<=w2n b.
Lemma high_account_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (high_account_regions bs pl rows n bo arr tx log buf) s.
Proof.
intros Group;split;[exact Group|].
destruct Group as(h & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Gr & Range).
split.
- intros hp H b len [Owned Low];unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Range b len Owned).
- intros hp os fs H Bl Tr G q I b len c k [Owned Low] Seg;exact(proj2(proj1 G q I)b len c k Owned Seg).
Qed.
Local Example account_name:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(account,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1870.

Module Qz1871.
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

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).

Lemma ordinary_key_scratch_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra:
let key:=block_key_address bs in
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t.
Proof.
intros key (Group & Bounds & Apart) Low End Gl Dom Byte Around.
split;[exact(active_storage_key_frame s t bs pl rows n bo arr tx log _ Group Low End Gl Dom Byte Around)|].
split;[intros hp H;apply(Bounds hp);unfold heap_ptr_at in *;now rewrite Gl in H|].
destruct Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf)tx)tx)in *.
assert(Bl':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Around;left;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Around;right;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(G:instance_group t hp owns(old++fresh)).
{ apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(_ & Away).
specialize(Away key 64 b len (active_key_region bs pl rows n bo arr tx log _) Sg).
unfold segment_apart in Away;apply Around;lia. }
intros h os fs H B T Items.
destruct(record_groups_agree t hp h bs tx _ _ old fresh os fs owns owns Bl' Tr' G B T Items)as(<- & <-).
exact(Apart hp old fresh Ptr Bl Tr Gr).
Qed.

Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma ordinary_code_mark (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
layout t /\forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Layout Own Bound Addr Run.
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
destruct(ordinary_record_set bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le Member Se Me T K V Fit Query Body)as(Lf & Keep).
split;[change(layout(state_frame t));rewrite Exit;exact Lf|].
intros b len a R W;change(memory(state_frame t)a=memory(state_frame s)a).
rewrite Exit,<-Entry;exact(Keep b len a R W).
Qed.

Theorem ordinary_code_lookup (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
layout t /\forall b len a,extra b len ->contained_word b len a ->
(w2n a+8<=w2n addr \/w2n addr+52<=w2n a) ->memory t a=memory s a.
Proof.
intros M Layout Own Key Low Bound Run.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- split;[|intros;exact(f_equal(fun m=>m a)(f_equal fst Data))].
exact(ordinary_key_scratch_layout s t bs pl rows n bo arr tx log buf extra Layout Low Bound (f_equal snd Data) Dom Byte
(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(ordinary_code_mark u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark)as(Lm & Keep).
split;[|intros b len a R W E;rewrite(f_equal fst Final:memory t=memory mid), (Keep b len a R W);exact(Around a E)].
exact(ordinary_key_scratch_layout mid t bs pl rows n bo arr tx log buf extra Lm Low Bound (f_equal snd Final) Df Bf
(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Code.

Import Qz1819 Qz1870 Qz147d Qz29d Qz99a Qzced.
Theorem admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory t a=memory s a.
Proof.
intros D start Out Site Cell Buf Early End Own Layout Scan Run.
pose proof Layout as(Group & _).
destruct(output_storage_key_binding input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & Bs & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) Layout (Own ltac:(lia)) Key ltac:(lia) ltac:(lia) Run)as(L & Keep).
destruct(output_active_catalog_get_code bs pl rows n bo arr tx log buf cell dir floor Cell Buf Early End
input ctxt s0 k out s t rv D Out Site (conj Group Scan) Run)as(_ & S).
exact(conj L(conj S Keep)).
Qed.
Theorem admission_get_code input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory t a=memory s a.
Proof.
intros regions D start Out Site Cell Buf Early End.
apply(admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Cell Buf Early End).
intro Low;left;split;[apply active_key_region|exact Low].
Qed.
End Qz1871.

Module Qz1872.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.

Import Qz1736 Qz176c Qz161 Qzd70.
Section StorageHeader.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma ordinary_record_peer_header (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a) /\
forall peer p a,List.In peer tx_rows ->gas_cell s tx(record_offset peer)=Word p ->p<>tab ->
contained_word p 88 a ->memory t a=memory s a.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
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
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp combined pre item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
split.
- intros b len x R W;apply(Keep b len x);[left;left;exact R|exact W].
- intros peer p x Mem Cell Diff InWord.
destruct(row_binding_member s tx _ _ peer Tx Mem)as(xs & q & ys & Eq & (_ & Sl) & _).
change(gas_cell s tx(record_offset peer)=Word(table_address q))in Sl.
rewrite Sl in Cell;injection Cell as <-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite <-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep (table_address q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto].
Qed.
Lemma ordinary_storage_root_set (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall storage,gas_cell s tx 32=Word storage ->
(if in_block then True else record_offset row<>32) ->
gas_cell t tx 32=Word storage /\ gas_cell t storage 56=gas_cell s storage 56.
Proof.
intros Layout Member Slot M T K V Fit Covered Run storage Storage Other.
set(peer:=Build_record_table 32 20 24 8).
assert(Index:List.nth_error tx_rows 3=Some peer)by reflexivity.
pose proof(List.nth_error_In _ _ Index)as InPeer.
pose proof(proj1 Layout)as Group.
assert(Diff:storage<>tab).
{ destruct in_block.
- intros E;exact(active_block_transaction_slots_apart s bs pl rows count bo arr tx log builder row peer tab storage Group Member InPeer Slot Storage (eq_sym E)).
- destruct(List.In_nth_error _ _ Member)as(i & I).
apply(active_distinct_transaction_slots s bs pl rows count bo arr tx log builder 3 i peer row storage tab Group Index I);[intro E;subst i;rewrite Index in I;injection I as <-;contradiction Other;reflexivity|exact Storage|exact Slot]. }
destruct Group as(h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & U & Gr & B).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell s tx 32=Word(table_address q))in Field;rewrite Storage in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s h q (table_address q) 88 (proj1(proj1 Gr q I)) ltac:(left;auto))as(_ & Limit).
destruct(ordinary_record_peer_header s t in_block row tab key value ret Layout Member Slot M T K V Fit Covered Run)as(Regular & Peer).
split.
- unfold gas_cell;rewrite(Regular tx 72 (tx+n2w 32)%w);[exact Storage|right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- apply(Peer peer storage _ InPeer Storage Diff).
rewrite Addr;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End StorageHeader.
End Qz1872.

Module Qz1873.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.

Import Qz1736 Qz1872 Qz17fc Qz161.
Section StorageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf storage:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation layout := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Definition storage_root_cells (s:state 64 F):=gas_cell s tx 32=Word storage /\root_known_empty s storage.
Lemma storage_root_above (s t:state 64 F) hp floor:
layout s ->heap_ptr_at s hp ->floor<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells s ->
(forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->storage_root_cells t.
Proof.
intros ((h & os & fs & Hp & _ & _ & _ & TxFit & _ & _ & _ & Tr & _ & Gr & _) & _) H Low Above (Sl & Rt) Old.
unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell s tx 32=Word(table_address q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s hp q (table_address q) 88 (proj1(proj1 Gr q I)) ltac:(left;auto))as(_ & Bound).
rewrite <-Addr in Bound. unfold storage_root_cells,root_known_empty,gas_cell.
split;rewrite Old;first[exact Sl|exact Rt|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
Lemma storage_root_older (s t:state 64 F) hp:
layout s ->heap_ptr_at s hp ->w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->storage_root_cells t.
Proof. exact(storage_root_above s t hp (w2n bs)). Qed.
Lemma ordinary_record_mark_storage (s t:state 64 F) addr ret :
mapped s ->layout s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
storage_root_cells s ->storage_root_cells t.
Proof.
intros M Layout Addr [Fit Query] Run (Sl & Rt).
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:layout ent)by(change(layout(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
assert(SlE:gas_cell ent tx 32=Word storage)by(change(gas_cell(state_frame ent)tx 32=Word storage);rewrite En;exact Sl).
destruct(ordinary_storage_root_set bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L In SlotE Me T K V Fit Query Body storage SlE ltac:(first[exact Logic.I|discriminate]))as(SlF & Root).
change(storage_root_cells(state_frame t));unfold storage_root_cells,root_known_empty;rewrite Exit;split;[exact SlF|].
change(gas_cell fin storage 56=Word(n2w 0));rewrite Root;change(gas_cell(state_frame ent)storage 56=Word(n2w 0));rewrite En;exact Rt.
Qed.
Lemma ordinary_transaction_mark_storage (s t:state 64 F) addr :
mapped s ->layout s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
storage_root_cells s ->storage_root_cells t.
Proof.
intros M Layout Addr [Fit Query] Run (Sl & Rt).
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:layout ent)by(change(layout(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
assert(SlE:gas_cell ent tx 32=Word storage)by(change(gas_cell(state_frame ent)tx 32=Word storage);rewrite En;exact Sl).
destruct(ordinary_storage_root_set bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L In SlotE Me T K V Fit Query Body storage SlE ltac:(first[exact Logic.I|discriminate]))as(SlF & Root).
change(storage_root_cells(state_frame t));unfold storage_root_cells,root_known_empty;rewrite Exit;split;[exact SlF|].
change(gas_cell fin storage 56=Word(n2w 0));rewrite Root;change(gas_cell(state_frame ent)storage 56=Word(n2w 0));rewrite En;exact Rt.
Qed.
End StorageMarks.
End Qz1873.

Module Qz1874.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz2f9 Qzdb Qz561 Qz31c Qz4be Qz4bf Qz17 Qz7e Qz16ce Qzf11 Qz1163 Qz9fa Qzd6c Qz9fd Qz1d Qz162 Qz1012 Qz8c.

Import Qz1 Qz63 Qz2ff Qz4b.

Open Scope N_scope.

Lemma sender_key_binding {F}(s z:state 64 F):
mapped s ->child_run sender_allocation s sender_body z ->
(forall hp,heap_ptr_at s hp ->aligned 3 hp /\w2n hp<=w2n heap_limit) ->
exists key stop,heap_ptr_at s key /\heap_ptr_at z stop /\has_word z(strlit "sender")key /\
aligned 3 key /\aligned 3 stop /\w2n key+24<=w2n stop<=w2n heap_limit /\
memory z=memory s /\globals z=globals s |+ (strlit "heap_ptr",ValWord stop).
Proof.
intros Ms Edge Bounds.
destruct(installed_binding_edge [] recovery_prefix_mark _ _ _ _ _ sender_body s z
recovery_sender_route (proj1 Ms)Edge)as(pc & ls & rt & v & t & (vs & A & L & _) & Run & ->).
change(Some[ValWord(n2w 24)]=Some vs)in A;injection A as <-.
rewrite(proj1 Ms)in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)
as(size & Val & Argument & ->);injection Val as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t(n2w 24)v
(proj1 Ms)Argument Run)as(key & Ptr & Room & Cap & -> & Mem & Glob).
change(heap_ptr_at s key)in Ptr.
destruct(Bounds key Ptr)as(Align & Limit).
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
exists key,(heap_next key(n2w 24));split;[exact Ptr|].
split.
- unfold heap_ptr_at;change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(heap_next key(n2w 24)))).
rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- split.
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact Align|split].
* unfold heap_next;apply aligned_align.
* exact(conj(conj Room Cap)(conj Mem Glob)).
Qed.
End Qz1874.

Module Qz1875.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Local Definition receipt_gap_region (bo arr b:word 64)(len:N):=b=bo /\len=receipt_region_size bo arr.
Lemma receipt_gap_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n bo<=w2n arr ->active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (receipt_gap_region bo arr) s.
Proof.
intros Group Order Sep;split;[exact Group|split].
- destruct Group as(h & _ & _ & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
intros hp H b len [-> ->];unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof(Bounds bo 72 ltac:(left;right;right;right;left;left;right;left;auto)).
pose proof(Bounds arr 128 ltac:(left;right;right;right;left;left;right;right;auto)).
unfold receipt_region_size;lia.
- intros h os fs H B T G item I b len c k [-> ->] Seg;exact(Sep h os fs B T G item I c k Seg).
Qed.
Lemma layout_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
ordinary_mark_layout bs pl rows n bo arr tx log buf (receipt_gap_region bo arr) s ->
active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros ((hp & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & B & T & _ & G & _) & _ & Apart)
h os fs Bl Tr Group.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs _ _ B T G Bl Tr Group)as(<- & <-).
intros item I c k Seg;exact(Apart hp old fresh Ptr B T G item I bo (receipt_region_size bo arr) c k (conj eq_refl eq_refl) Seg).
Qed.

Theorem ordinary_sender_allocation_layout {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
(forall hp a,heap_ptr_at m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a) /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra m ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B U P At Path Cut Mf (pub & count & txs & rcs & Pub & Count & Fields & Lo & Sz & Hi)
(Out & _) Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st & Tail & St & Ms & BoName & After).
destruct(proj2(proj2(proj2 Fields))24 txs (or_intror(or_intror(or_introl eq_refl))))as(_ & Dom & W).
destruct Out as(h & sk & hdr & tab & Heap & _ & _ & Order & (Bo & _ & (endhp & EndHp & Bound & Cap) & _) & _).
unfold heap_ptr_at in EndHp;rewrite Heap in EndHp;injection EndHp as <-.
destruct(After h Heap)as(Older & Transfer).
pose proof(path_mapped _ _ _ _ M At)as Mm.
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:gas_cell st bo 24=Word txs).
{ unfold gas_cell;rewrite Older;[exact(eq_trans Slot W)|rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia]. }
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor Group Scan)as(Gs & Cs & Layout).
pose proof(layout_receipt_gap st bs pl rows n bo arr tx log buf
(Layout _ (receipt_gap_layout m bs pl rows n bo arr tx log buf Group ltac:(lia)(Gap tx log buf Group))))as GapS.
destruct(descriptor_path_to_sender_layout start st alloc pub count txs bs pl rows n bo arr tx log buf c dir floor
M B St Tail Pub Count Lo ltac:(lia) (eq_trans BoName Bo) DomS SlotS Bs ltac:(lia) ltac:(lia) GapS Gs Cs)as(Ga & Ca & Keep & Lift).
split;[exact Ga|split;[exact Ca|]]. split;[|intros extra L;exact(Lift _ (Layout _ L))]. intros hp a Hp Above End.
unfold heap_ptr_at in Hp;rewrite Heap in Hp;injection Hp as <-.
exact(eq_trans(Keep a Above)(Older a End)).
Qed.
Theorem ordinary_sender_allocation_frame {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
forall hp a,heap_ptr_at m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words & _);exact(conj G(conj C Words)).
Qed.

Theorem ordinary_sender_allocation_witness {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
forall hp a,heap_ptr_at m hp ->w2n arr<=w2n a ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words).
split;[exact G|split;[exact C|]]. intros hp a H Lo Hi;exact(Words hp a H (or_intror Lo) Hi).
Qed.

Theorem ordinary_sender_allocation_cells {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
cells c ->
(forall off,List.In off [48;56] ->gas_cell alloc pl off=gas_cell m pl off) /\
(forall off,List.In off [56;64] ->gas_cell alloc bo off=gas_cell m bo off).
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap. intros C.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_ & _ & Keep).
destruct Inv as((h & sk & hdr & tab & Hp & _ & _ & Order & (_ & _ & (endhp & EndHp & Bound & Cap) & _) & _) & Cats).
destruct(Cats c C)as((_ & _ & Pl & _) & _).
unfold heap_ptr_at in EndHp;rewrite Hp in EndHp;injection EndHp as <-.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold gas_cell;
apply(Keep h _ Hp);rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qz1875.

Module Qz1876.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz29d Qz630 Qzfea Qz1a3 Qz2f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qz10b9 Qzd59 Qz10ba.
Import Qz3a8 Qz399 Qz684 Qz62f Qz5f Qz5da Qz29d Qz46.
Definition block_fresh_site(p:prog 64):=match p with panLang.Call _ f []=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Definition block_fresh_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Example fresh_after_block_record:
forallb(cut_entry alloc_output_mark block_fresh_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark block_fresh_site before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark block_fresh_site before_block_output block_fresh_call=false /\
forallb(excluded_entry block_fresh_site Qz5da.writer_family)(functions guestAst)=true /\
excludes_site block_fresh_site Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry block_fresh_site clear_family)(functions guestAst)=true /\excludes_site block_fresh_site clear_family clear_output=true /\
block_fresh_site output_init=false /\block_fresh_site(Seq clear_output output_tail)=false /\block_fresh_site block_fresh_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_fresh_preserves_record {F}(start s t:state 64 F) lower bo off:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start block_fresh_call s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->
evaluate(block_fresh_call,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(block_record_at_observer block_fresh_site block_fresh_call start s lower fresh_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:guest_arenas s).
{ eapply(paired_source_arena block_fresh_site start s block_fresh_call lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(fresh_transaction_preserves en z v (bo+n2w off)%w Ms Exec hp fp sp Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia))as(next & P & O & Grow & Keep);exact Keep end.
Qed.
End Qz1876.

Module Qz1877.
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
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ad Qzbe7.
Import Qz31c Qz181c Qz181b Qz248 Qz19b Qz4da Qz191 Qz16cc Qz10f2 Qz1876 Qz2f5 Qz2c8 Qz51.
Lemma cut_path_reaches {F} mark target(u:state 64 F) p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply reached_trans;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];
eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
Lemma after_seq_path {F} mark target(u s:state 64 F)p q:mark(Seq p q)=false ->caller_path mark target u (Seq p q)s ->
exists t,evaluate(p,s)=(None,t) /\caller_path mark target u q t.
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.


Import Qz249.
End Qz1877.

Module Qz1878.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qzd95 Qz2c8 Qz248 Qz630.
Import Qz1820 Qz751 Qz1740 Qz173f Qz173e Qz1a2 Qzfe2 Qz1565 Qz19b Qz1741 Qz1877 Qz31c.
Local Abbreviation full:=(transaction_after_fresh false).
Local Abbreviation price_mark:=(binding_name "price").



Section Phases.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation tables:=(ordinary_fresh_tables bo arr pl rows n bs cells).




End Phases.
End Qz1878.

Module Qz1879.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks :
first_before mark price (transaction_after_fresh false)=Some sender_allocation /\
spine_slot price (strlit "sender") sender_body=true /\
read_only validation (before_mark price after_sender_recovery)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Theorem ordinary_admission_route_layout input ctxt s0 k m p lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
exists alloc key,caller_path mark sender_allocation alloc(transaction_after_fresh false)m /\
heap_ptr_at alloc key /\has_word p(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor extra,
let regions:=sender_regions extra key in
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->
w2n bs+80<=w2n key /\query_owned regions key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct admission_prefix_checks as(First & Slots & Read).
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
assert(Post:reached Qz1d.entry_call start after_sender_recovery post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
pose proof(ordinary_recovery_from_binding input ctxt s0 k alloc key hp _ post lower D U P Rb Run
ltac:(pose proof(path_clock_bound _ _ _ _ E);lia) Ra Hkey Hptr Sender Al Ah Space Mem G)as Recover.
destruct(before_mark_state _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact validation_read_only).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(read_only_sound _ Env _ Read _ _ _ (proj1 Mp) Before)as Kept.
pose proof(reached_trans _ _ _ _ _ _ Post E)as Rp.
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold has_word;rewrite Slot;exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor extra regions SB Below Layout Scan.
destruct(Recover bs pl rows n bo arr tx log buf extra SB Layout)
as(Q & L & Fit & Old & Sc).
destruct(ordinary_lookup_data post p bs pl rows n bo arr tx log buf (sender_regions extra key)c dir floor Mp
(eq_trans(eq_sym Data)Kept) ltac:(rewrite(proj2(path_mapped _ _ _ _ M Rp));exact(eq_sym(proj2 Mp)))
ltac:(rewrite(Qzdf8.reached_byte_order _ _ _ _ Rp);symmetry;exact(Qzdf8.reached_byte_order _ _ _ _ Post))
L (Sc c dir floor Below Scan))as(Lp & Cp).
split;[exact Fit|split;[exact Q|split;[exact Lp|split;[exact Cp|]]]].
intros a Lo Hi;rewrite(f_equal fst (eq_trans(eq_sym Data)Kept):memory p=memory post);exact(Old a Lo Hi).
Qed.
Theorem ordinary_admission_route input ctxt s0 k m p lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
exists alloc key,caller_path mark sender_allocation alloc(transaction_after_fresh false)m /\
heap_ptr_at alloc key /\has_word p(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->
w2n bs+80<=w2n key /\query_owned regions key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Heap & Sender & Step).
exists alloc,key;split;[exact Head|split;[exact Heap|split;[exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Below Group Scan.
exact(Step bs pl rows n bo arr tx log buf c dir floor (high_account_regions bs pl rows n bo arr tx log buf)
SB Below (high_account_layout _ _ _ _ _ _ _ _ _ _ Group) Scan).
Qed.




Import Qz1878 Qz751 Qz19b.
End Qz1879.

Module Qz187a.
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

Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz356 Qz40a.
Import Qz55f Qz558 Qz176 Qz153 Qz55d Qz154 Qz4c Qz64 Qz3e Qz7e.
Import Qz50 Qz955 Qz5a8 Qz586 Qz15a Qz183 Qz16f Qz15b Qz49 Qz187 Qz55b.
Import Qz956 Qz52b Qz186.
Import Qz39b Qz54c Qz157 Qzdb.
Import alignment byte.
Import Qz149d Qz535 Qz560 Qz549.
Import Qz1865 Qz589 Qz5b2.
Fixpoint sender_bytes_match {F}(fuel:nat)(s:state 64 F)(stored key:word 64):bool:=
match fuel with O=>true|S n=>sender_bytes_match n s stored key &&
bool_decide(loaded_byte s(stored+n2w(N.of_nat n))%w=loaded_byte s(key+n2w(N.of_nat n))%w) end.
End Qz187a.

Module Qz187b.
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

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz599 Qz680 Qz9fa Qz9f7 Qz9f8.
Import Qzda0 Qzd9b Qze0f Qzd6c Qze15 Qze1d Qze14 Qz9fd Qzd78 Qzda9 Qz849.
Import Qz39b Qze54 Qzdec Qzdeb Qzdea.
Import Qz187a Qz1865 Qz956 Qz553 Qz589.
Lemma sender_slot_address ks stride i:sender_leaf_key ks(n2w stride)i=Qz598.slot_address ks i stride.
Proof. unfold sender_leaf_key,Qz598.slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n i)at 1;rewrite word_mul_n2w;reflexivity. Qed.
End Qz187b.

Module Qz187c.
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
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz546 Qz544.
Import alignment.
Import Qz59f Qz547 Qz553 Qz598 Qz54c Qz560.
Import Qz59e.
Theorem unused_leaf_copied_bytes {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret :
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall j,j<size ->loaded_byte t(byte_offset(slot_address keys next stride)j)=loaded_byte s(byte_offset key j).
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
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

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:has_word pre(strlit "key")key) by(apply bind_other;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->loaded_byte pre a=loaded_byte s a).
{ intros a Safe;change(loaded_byte z a=loaded_byte entry a);unfold loaded_byte,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node) as (Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros j J.
change(loaded_byte fin(byte_offset(slot_address keys next stride)j)=loaded_byte s(byte_offset key j)).
rewrite(proj1(constructed_leaf_keys pre fin tab next size stride keys nodes order pos cap value key ret
Cp Tp (bind_same _ _ _) Kp SR Sep Vp (next_leaf_layout _ _ _ _ _ _ _ _ _ _ LayoutP Ix) Tail) j J).
exact(Same _ (NoAlias j J)).
Qed.
Import Qz683 Qz526 Qz52c Qz161 Qz16f Qz154 Qz58c Qz50.
Lemma first_insert_copied_bytes {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> forall j,j<size ->loaded_byte t(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j).
Proof.
intros Key SR Sep Outside M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,Key,V in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
pose proof(unused_leaf_copied_bytes entry z tab idx size stride keys nodes order pos cap value key val eq_refl SR Sep Outside M eq_refl eq_refl Head Ix Bound Layout Call)as Copy.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
destruct(return_after_store _ _ _ _ _ _ Tail) as(fin & Store & End).
pose proof(return_zero_state _ _ _ End) as EndState.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Lp:has_word pre(strlit "nl")idx) by apply bind_same.
destruct(stored_word pre fin _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) Lp Store) as(_ & _ & Other).
intros j J;set(addr:=byte_offset(slot_address keys idx stride)j).
assert(Apart:byte_align addr<>(tab+n2w 56)%w).
{ destruct Layout as((Lo & NR & BoundO) & KLo & KN & PosBound & Width & _).
pose proof(N.mul_le_mono_r _ _ stride Ix);assert(Small:w2n keys+w2n idx*stride+j<dimword 64)by(pose proof(w2n_lt nodes);nia).
assert(Off:w2n addr=w2n keys+w2n idx*stride+j)by(unfold addr;apply slot_lane_value;lia).
intro E;apply(f_equal w2n)in E;unfold byte_align in E;rewrite w2n_align,frame_slot_offset in E by(pose proof(w2n_lt nodes);lia).
change(w2n addr/8*8=w2n tab+56)in E;lia. }
change(loaded_byte u addr=loaded_byte s(byte_offset key j));rewrite EndState.
change(loaded_byte fin addr=loaded_byte entry(byte_offset key j));rewrite <- (Copy j J);fold addr.
unfold loaded_byte,mem_load_byte;destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _);rewrite D,B,Other by exact Apart;reflexivity.
Qed.
Theorem empty_setter_copied_bytes {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall j,j<size ->loaded_byte t(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j).
Proof.
intros Key SR Sep Outside M T V Empty Head Ix Bound Layout Run.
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
assert(Key0:has_word st0(strlit "key")key)by(unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
intros j J;change(loaded_byte fin(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j)).
rewrite(first_insert_copied_bytes st0 fin tab idx size stride keys nodes order pos cap value key ret Key0 SR Sep Outside
(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R j J).
exact(frame_loaded_byte st0 s _ Frame).
Qed.

Import Qz5c9 Qz5c7 Qz149d Qz52c Qz52b Qz956 Qz558 Qz187b Qz561.
Theorem empty_sender_set_member {F}(s t:state 64 F) tab idx stride keys nodes order pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
idx<>n2w 0 ->root_known_empty s tab ->node_header s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos 20 stride cap ->
(forall j,j<20 ->outside_table tab order cap(byte_align(byte_offset key j))) ->
w2n key+20<=dimword 64 ->
(w2n(slot_address keys idx stride)+20<=w2n key \/w2n key+20<=w2n(slot_address keys idx stride)) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
singleton_sender_view t tab keys(n2w stride)nodes idx key /\memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros M T K V Nz Empty Head Ix Bound Layout Out Fit Sep Run.
pose proof Layout as((Hdr & NR & Lim) & _).
assert(Away:forall j,j<20 ->byte_align(byte_offset key j)<>(tab+n2w 64)%w).
{ intros j J Eq;specialize(Out j J);rewrite Eq in Out;unfold outside_table in Out.
rewrite frame_slot_offset in Out by(pose proof(w2n_lt nodes);lia);lia. }
pose proof(empty_setter_copied_bytes s t tab idx 20 stride keys nodes order pos cap value key ret K Fit Sep Away M T V Empty Head Ix Bound Layout Run)as Copied.
destruct(empty_table_set_ready s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run)
as(_ & (_ & _ & _ & _ & _ & Len & Str & Ks & Ns & _) & _ & Root & Tree & _).
split;[|exact(empty_table_set_value s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run)].
split;[exact Len|split;[exact Str|split;[exact Ks|split;[exact Ns|split;[exact Root|split;[exact(proj1(Tree idx eq_refl))|split;[exact Nz|]]]]]]].
intros(j & x & y & J & X & Y & Ne);rewrite sender_slot_address in X.
change(loaded_byte t(byte_offset(slot_address keys idx stride)j)=Some x)in X;rewrite(Copied j J)in X.
assert(Same:loaded_byte t(byte_offset key j)=loaded_byte s(byte_offset key j)).
{ unfold loaded_byte,mem_load_byte;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);rewrite D,B,
(empty_setter_outside s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run _ (Out j J));reflexivity. }
change(loaded_byte t(byte_offset key j)=Some y)in Y;rewrite Same in Y;congruence.
Qed.

Import Qz681 Qz993 Qz6b0 Qz996.
Theorem first_sender_mark_frame {F}(s t:state 64 F)tx tab top key owns:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 8 tab ->
empty_owned_table s top tab 20 24 owns ->w2n top<=w2n key ->aligned 3 key ->w2n key+20<=dimword 64 ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
exists ks ns,singleton_sender_view t tab ks(n2w 24)ns(n2w 1)key /\
memory t(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1) /\globals t=globals s /\
forall a,w2n a+8<=w2n tab \/w2n top<=w2n a ->memory t a=memory s a.
Proof.
intros M Ts Slot (ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _) Low Align Fit Addr Run.
destruct(returning_mark_read s t 8 "addr" tx tab key (proj1 M) Ts Slot Addr Run)
as(en & fin & ret & T & K & V & En & Body & Exit).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite En;exact M).
assert(L:insertion_table_layout en tab ks ns ord(n2w 0)20 24 cap)
by(change(insertion_table_layout(state_frame en)tab ks ns ord(n2w 0)20 24 cap);rewrite En;exact Layout).
assert(H:node_header en tab(n2w 0)(n2w 1)cap 24)
by(change(node_header(state_frame en)tab(n2w 0)(n2w 1)cap 24);rewrite En;exact Head).
assert(E:root_known_empty en tab)by(change(root_known_empty(state_frame en)tab);rewrite En;exact Empty).
pose proof Layout as((Lo & NR & Lim) & Base & KN & _).
assert(Out:forall j,j<20 ->outside_table tab ord cap(byte_align(byte_offset key j))).
{ intros j J;right;unfold byte_align;rewrite w2n_align,byte_offset_value by lia.
apply aligned_w2n in Align;change(w2n key mod 8=0)in Align;change(w2n ord+(cap+1)*8<=(w2n key+j)/8*8);lia. }
assert(Sep:w2n(slot_address ks(n2w 1)24)+20<=w2n key).
{ unfold slot_address;change(w2n(n2w 1:word 64))with 1;rewrite byte_offset_value by(pose proof(w2n_lt ns);unfold cap in *;lia);unfold cap in *;lia. }
destruct(empty_sender_set_member en fin tab(n2w 1)24 ks ns ord(n2w 0)cap (Word(n2w 1))key ret
Me T K V ltac:(discriminate) E H ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) L Out Fit (or_introl Sep) Body)as(View & Lane).
destruct(empty_table_set_ready en fin tab(n2w 1)20 24 ks ns ord(n2w 0)cap (Word(n2w 1))ret
Me T V E H ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) L Body)as(G & _).
exists ks,ns;split;[change(singleton_sender_view(state_frame t)tab ks(n2w 24)ns(n2w 1)key);rewrite Exit;exact View|].
split;[change(memory(state_frame t)(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1));rewrite Exit;exact Lane|].
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-En;exact G|].
intros a Bound;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-En.
apply(empty_setter_outside en fin tab(n2w 1)20 24 ks ns ord(n2w 0)cap (Word(n2w 1))ret Me T V E H
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) L Body);unfold outside_table;lia.
Qed.
End Qz187c.

Module Qz187d.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Local Definition receipt_gap_region (bo arr b:word 64)(len:N):=b=bo /\len=receipt_region_size bo arr.
Import Qz1875 Qz187c Qz681 Qz996 Qz889 Qz6b1 Qz6b0 Qz6af Qz1502 Qz183 Qz1c8 Qz1853 Qz634 Qz5db Qz5da.
Definition sender_empty_rows {F}(s:state 64 F)(tx h:word 64):=
exists fence:word 64,w2n tx+72<=w2n h /\ forall off,List.In off [8;16] ->
exists tab stop,leaf_table_slot s tx off tab /\w2n tx+72<=w2n tab /\
w2n tab+88<=w2n stop /\w2n stop<=w2n h /\(if off=?8 then w2n stop<=w2n fence else w2n fence<=w2n tab) /\empty_owned_table s stop tab 20 24 no_segments.
Lemma sender_empty_rows_frame {F}(s t:state 64 F)tx h:
memaddrs t=memaddrs s ->(forall a,w2n tx<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
sender_empty_rows s tx h ->sender_empty_rows t tx h.
Proof.
intros D Keep (fence & Top & Rows);exists fence;split;[exact Top|intros off Member].
destruct(Rows off Member)as(tab & stop & [Dom Slot] & Low & Cap & End & Ordered & Empty).
assert(O:off<=16)by(destruct Member as[<-|[<-|[]]];lia).
exists tab,stop;split;[split;[rewrite D;exact Dom|unfold gas_cell;rewrite Keep;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]]|].
split;[exact Low|split;[exact Cap|split;[exact End|split;[exact Ordered|]]]].
apply(empty_header_transport s t stop stop tab 20 24 no_segments Empty (N.le_refl _) D).
intros j J;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem initialized_sender_empty_rows {F}(start pre m:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
exists tx h,FLOOKUP(globals m)(strlit "ts")=Some(ValWord tx) /\heap_ptr_at m h /\sender_empty_rows m tx h.
Proof.
intros M B At Run;destruct(reached_fresh_tx_records start pre m M B At Run)as(tx & h & Ts & Hp & Al & Span & Rows).
destruct Rows as(r & e & LowR & (Sr & REnd & R) & EndR & o & f & LowO & (So & OEnd & O) & EndO & _).
assert(Lo:w2n tx+72<=w2n(heap_next tx(n2w 72)))by(apply(proj1(heap_next_interval tx 72 ltac:(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia)))).
exists tx,h;split;[exact Ts|split;[exact Hp|exists e;split;[lia|]]].
intros off [<-|[<-|[]]].
- exists r,e;exact(conj Sr(conj (N.le_trans _ _ _ Lo LowR)(conj REnd(conj EndR(conj(N.le_refl _)R))))).
- exists o,f;assert(L:w2n tx+72<=w2n o)by lia;exact(conj So(conj L(conj OEnd(conj EndO(conj LowO O))))).
Qed.
Theorem sender_allocation_empty_rows {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
reached Qz1d.entry_call start Qz996.fresh_tx_call pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
exists h key,heap_ptr_at m h /\heap_ptr_at alloc key /\w2n h<=w2n key /\sender_empty_rows alloc tx h.
Proof.
intros FreshSite Fresh M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(initialized_sender_empty_rows start pre m M B FreshSite Fresh)as(tx0 & h & G0 & Hp & Rows).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & G & _);rewrite G0 in G;injection G as <-.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx0 log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_ & _ & Keep).
pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof Group as(hm & _ & _ & Hm & _ & Limit & _);unfold heap_ptr_at in Hm;rewrite Hp in Hm;injection Hm as <-.
destruct(observed_output_floor (mark_bind "sender" "alloc") _ m alloc sender_allocation (w2n h)
(proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)
ltac:(exists h;split;[exact Hp|lia]) R eq_refl)as(key & Hk & Low & _).
exists h,key;split;[exact Hp|split;[exact Hk|split;[exact Low|]]].
apply(sender_empty_rows_frame m alloc tx0 h (reached_domain _ _ _ _ R));[intros a Lo Hi;apply(Keep h a Hp);lia|exact Rows].
Qed.
Import Qz1879 Qz186c Qz1736 Qz19c.
Theorem admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path (binding_name "price") admission_binding p(transaction_after_fresh false)m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached Qz1d.entry_call start Qz996.fresh_tx_call pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
exists key h,has_word p(strlit "sender")key /\aligned 3 key /\w2n key+20<=dimword 64 /\
w2n h<=w2n key /\FLOOKUP(globals p)(strlit "ts")=Some(ValWord tx) /\sender_empty_rows p tx h.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Hp & Sender & Transfer).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(sender_allocation_empty_rows start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor Site Fresh
M (declaration_base _ _ _ D) U P At Head ltac:(lia) Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap)as(h & k0 & H & Hk & Lh & Rows).
unfold heap_ptr_at in Hk;rewrite Hp in Hk;injection Hk as <-.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M (declaration_base _ _ _ D) U P At Head ltac:(lia) Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap)as(G & C & _).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((hh & sk & hdr & tab & _ & _ & _ & Ord & _) & _);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia) G C)as(Fit & [KeyFit _] & L & Sc & Words).
destruct G as(hp & os & fs & Top & Al & Limit & BsFit & _);unfold heap_ptr_at in Top;rewrite Hp in Top;injection Top as <-.
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
exists key,h;split;[exact Sender|split;[exact Al|split;[exact KeyFit|split;[exact Lh|split;[exact Ts|]]]]].
apply(sender_empty_rows_frame alloc p tx h);[|intros a Lo Hi;apply Words;lia|exact Rows].
rewrite(reached_domain _ _ _ _ (cut_path_reaches _ _ _ _ _ Path)).
symmetry;exact(reached_domain _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)).
Qed.
End Qz187d.

Module Qz187e.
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


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Definition checked_account_tail := match first_sender_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example account_binding_shape:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example account_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_admission_account_regions input ctxt s0 k s t lower key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
has_word s(strlit "sender")key ->
exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
FLOOKUP(locals next)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\
forall bs pl rows n bo arr tx log buf c dir floor (regions:word 64->N->Prop),
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\
forall b len a,regions b len ->contained_word b len a ->memory next a=memory s a.
Proof.
intros D start U P At Run Cut Sender.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite account_binding_shape in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[change(FLOOKUP(locals seen)(strlit "sender")=FLOOKUP(locals s)(strlit "sender"));exact(Slots _ (or_introl eq_refl))|].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx KeyFit High Q Layout Scan.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qzdf8.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qzdf8.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len I;specialize(High b len I);lia) Low Tx KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
split;[exact Lm|split;[exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)|]].
intros b len a I A;change(memory mid a=memory s a).
rewrite(Keep b len a I A);change(memory seen a=memory s a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
Qed.
End Qz187e.

Module Qz187f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Import Qz17f1 Qz3b5 Qz3b1.
Import Qz17f2 Qz3b0.
Import Qz17f3 Qz401.
Import Qz17f4.
Import Qz1861 Qz3c Qz305.
Import Qz436.

Import Qz1862 Qz1863.
Import Qz183 Qz157 Qz956 Qz959 Qz149d.
Import Qz1864 Qzae9.
Import Qz1865.
Import Qz958.
Import Qz1866.
Theorem marked_singleton_pair {F}(s:state 64 F)tx readtab overlay key rk rs rn ri ok os on_ oi protect:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 8 readtab ->leaf_table_slot s tx 16 overlay ->
singleton_sender_view s readtab rk rs rn ri key ->memory s(node_field_word rn ri(n2w 8))=Word(n2w 1) ->
singleton_sender_view s overlay ok os on_ oi key ->sender_protected_pair s key protect.
Proof.
intros Ts Read Overlay Vr Mark Vo.
destruct(singleton_view_index s overlay ok os on_ oi key (fun _ _=>True) Vo Logic.I)
as(oks & ost & onodes & oroot & ol & ot & Over).
set(accept:=fun (n i:word 64)=>let lane:=node_field_word n i(n2w 8) in
memory s lane=Word(n2w 1) \/ ~protect lane /\lane<>(tx+n2w 16)%w /\~sender_search_cells overlay oks ost onodes key ol lane).
destruct(singleton_view_index s readtab rk rs rn ri key accept Vr (or_introl Mark))
as(ks & st & nodes & root & live & tag & R).
exists tx,readtab,overlay,ks,st,nodes,root,live,tag,oks,ost,onodes,oroot,ol,ot.
exact(conj Ts(conj Read(conj Overlay(conj R Over)))).
Qed.

Import Qz993 Qz50.
Theorem repeated_sender_mark {F}(s t:state 64 F)tx tab ks ns key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 8 tab ->
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->
memory s(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1) ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
globals t=globals s /\ forall a,memory t a=memory s a.
Proof.
intros M Ts Slot View Lane Addr Run.
destruct(returning_mark_read s t 8 "addr" tx tab key (proj1 M)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & En & SetRun & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite En;exact M).
assert(R:singleton_sender_view en tab ks(n2w 24)ns(n2w 1)key)
by(change(singleton_sender_view(state_frame en)tab ks(n2w 24)ns(n2w 1)key);rewrite En;exact View).
assert(Stored:memory en(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1))
by(change(memory(state_frame en)(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1));rewrite En;exact Lane).
destruct(resident_sender_set_idempotent en fin tab key (Word(n2w 1))ret Me T K V
(singleton_view_index en tab ks(n2w 24)ns(n2w 1)key _ R Stored) SetRun)as(G & W).
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-En;exact G|].
intros a;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-En;exact(W a).
Qed.
End Qz187f.
