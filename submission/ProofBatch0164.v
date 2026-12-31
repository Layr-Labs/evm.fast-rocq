From Candidate Require Import ProofBatch0004 ProofBatch0000 ProofBatch0006 ProofBatch0119 ProofBatch0154 ProofBatch0155 ProofBatch0120 ProofBatch0010 ProofBatch0020 ProofBatch0005 ProofBatch0029 ProofBatch0014 ProofBatch0017 ProofBatch0025 ProofBatch0161 ProofBatch0163 ProofBatch0001 ProofBatch0002 ProofBatch0019 ProofBatch0003 ProofBatch0013 ProofBatch0007 ProofBatch0041 ProofBatch0043 ProofBatch0015 ProofBatch0034 ProofBatch0042 ProofBatch0018 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0011 ProofBatch0044 ProofBatch0021 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0156 ProofBatch0157 ProofBatch0158 ProofBatch0023 ProofBatch0046 ProofBatch0040 ProofBatch0037 ProofBatch0012 ProofBatch0039 ProofBatch0038 ProofBatch0036 ProofBatch0053 ProofBatch0049 ProofBatch0024 ProofBatch0047 ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0058 ProofBatch0026 ProofBatch0057 ProofBatch0062 ProofBatch0051 ProofBatch0052 ProofBatch0076 ProofBatch0032 ProofBatch0028 ProofBatch0050 ProofBatch0080 ProofBatch0078 ProofBatch0073 ProofBatch0071 ProofBatch0066 ProofBatch0081 ProofBatch0008 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0067 ProofBatch0082 ProofBatch0074 ProofBatch0083 ProofBatch0077 ProofBatch0059 ProofBatch0079 ProofBatch0064 ProofBatch0084 ProofBatch0070 ProofBatch0061 ProofBatch0085 ProofBatch0072 ProofBatch0060 ProofBatch0069 ProofBatch0086 ProofBatch0122 ProofBatch0089 ProofBatch0090 ProofBatch0121 ProofBatch0092 ProofBatch0100 ProofBatch0091 ProofBatch0095 ProofBatch0093 ProofBatch0123 ProofBatch0106 ProofBatch0125 ProofBatch0129 ProofBatch0138 ProofBatch0145 ProofBatch0096 ProofBatch0101 ProofBatch0107 ProofBatch0108 ProofBatch0102 ProofBatch0094 ProofBatch0113 ProofBatch0088 ProofBatch0134 ProofBatch0099 ProofBatch0068 ProofBatch0098 ProofBatch0139 ProofBatch0126 ProofBatch0140 ProofBatch0142 ProofBatch0128 ProofBatch0133 ProofBatch0116 ProofBatch0087 ProofBatch0131 ProofBatch0146 ProofBatch0162 ProofBatch0112 ProofBatch0105 ProofBatch0104 ProofBatch0114 ProofBatch0132 ProofBatch0075 ProofBatch0115 ProofBatch0137 ProofBatch0103 ProofBatch0135 ProofBatch0159 ProofBatch0130 ProofBatch0118 ProofBatch0124 ProofBatch0097 ProofBatch0117 ProofBatch0127 ProofBatch0111 ProofBatch0141 ProofBatch0160 ProofBatch0136 ProofBatch0143 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0150 ProofBatch0144.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Stdlib Require Lia List Relations ZArith.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QdZU.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu Qap QN QT QdW Qfc Qii Qf5 QnI QhL QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaR Qe3 QaA QbY Qap QT QN QdW QhL Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlEI:N:=Eval vm_compute in Q87.trie_lookup_price.
Definition YlEJ:specs:=[(strlit "heap_mark",Yfq 100);(strlit "alloc",Yfq 100);(strlit "heap_release",Yfq 100); (strlit "keccak256",priced sharp_price YkQL);(strlit "trie_lookup",Yfq YlEI)].
Lemma YlEK F:@specs_ok F YlEJ.
Proof.
unfold YlEJ;apply specs_cons;[apply YhwT|apply specs_cons;[apply YPY|apply specs_cons;[apply YhwU|]]].
apply specs_cons;[apply keccak_spec|].
apply specs_cons;[eapply(YuY F _ _ _ _ _);[look_up|exact(Q87.trie_lookup_work F)]|].
apply specs_nil.
Qed.
Definition hash_steps:N:=Eval vm_compute in sharp_steps 20.
Lemma YlEL:sharp_steps(w2n(n2w 20:word 64))=hash_steps.
Proof. vm_compute;reflexivity. Qed.
Definition leaf_steps:N:=Eval vm_compute in YlEI+hash_steps+2000.
Local Opaque sharp_steps.
Theorem YlEM F:@Yb9 F YF(Yh guestFn_ws_account_leaf)leaf_steps.
Proof.
refine(YqD F YlEJ 30 _[strlit "addr"]_(YlEK F)_).
intros vs w L;destruct vs as[|a[|? ?]];try discriminate L;clear L.
unfold guestFn_ws_account_leaf,YlEJ;open_step;walk.
all:unfold after in*;cbn[sharp_price]in*.
all:try match goal with H:_<=sharp_steps _|- _=>rewrite YlEL in H end.
all:unfold leaf_steps,hash_steps,YlEI in*;lia.
Qed.
Print leaf_steps.
Print Assumptions YlEM.
End QdZU.
Module QdZV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ Qbu QdW QhL.
Import Qmb Qxj Qa0F QsX Qq5 QbQ Qbe Qmz QsF QdIo QdIn.
Import IRBackCapDecoderItems(YkNe).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=340.
Definition short_read:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=440.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YrC p ->YDM len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=80+30*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(Ye0(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YXE;pose proof(Ykd n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YrC p ->YDM len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@Yb9 F YF(Yh guestFn_rlp_item_header)header_cost.
Proof.
refine(YqD F header_table 40 _[strlit "p";strlit "len"]_ header_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try lia.
Qed.
End Reads.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb5.Ybr F).
  Lemma set_price m f n:@Ydp F(YaN m) ->(forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) ->@Yb9 F YF p n) -> @Ydp F(YaN(m|+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold YaN in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _)as[<-|D];[injection P as<-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0|+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@Ydp F(YaN walk_table).
Proof. apply set_price;[exact(YWg 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _<- _;exact(header_price F)]. Qed.
Definition walk_step:N:=573.
Example walk_step_checked:match Ydr(YaN walk_table) (snd YoV)with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@Yb9 F YF(snd YoV)walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(Ydr(YaN walk_table) (snd YoV))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YeF _ walk_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
Lemma handled_call_args dst tag key h f args price handler(s:state 64 F):mapped s -> (forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->Ybr(set_locals ls(dec_clock s))p price) -> @Yb9 F YF h handler ->Ybr s(panLang.Call(Some(dst,Some(tag,(key,h))))f args) (YF(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;pose proof(paid vs body ls ret eq_refl L res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m=tag));[destruct(FLOOKUP(eshapes s)m)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local key v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>destruct(YaD YF h entry)as[z H];rewrite H in W;pose proof(catch entry _ _ _ mid E good H)end. injection W as<-;lia.
Qed.
Lemma bound_call_args key sh f args tail a b(s:state 64 F):mapped s -> (forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->Ybr(set_locals ls(dec_clock s))p a) -> (forall v(u:state 64 F),mapped u ->Ybr(set_var key v(set_locals(locals s)u))tail b) ->Ybr s(DecCall key sh f args tail) (YF(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;pose proof(call vs body ls ret eq_refl L res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaD YF tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont _ u mid o final z T good H)end.
injection W as<-;lia.
Qed.
Lemma validate_lookup:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma walker_lookup:FLOOKUP Yi(strlit "_rlp_validate_items_body")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_body f(vs:list(panSem.v 64))p ls ret ps q sh:lookup_code Yi f vs=Some(p,(ls,ret)) ->FLOOKUP Yi f=Some(ps,(q,sh)) ->p=q/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof. intros L D;unfold lookup_code in L;rewrite D in L;match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _;split;reflexivity|discriminate L]end. Qed.
Definition validate_steps size:N:=674+1154*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybr s(Yh guestFn_rlp_validate_items) (validate_steps(Ykt(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ykt(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybr s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YF(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YF c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YeF(YaN Y8t)YaKl(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGP p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work walk_step _ p len walk_step_price);[exact Mu|reflexivity|reflexivity].
*apply(YeF(YaN Y8t)YaKl(YaKk(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YeF(YaN Y8t)YaKl _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YF in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykt(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhrx.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEC|exact(Hr _ _ _ I)].
Qed.
  Definition total_base:N:=470.
Definition total_rate:N:=1154.
Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ykt(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YrC p ->1<=w2n t ->w2n t<=w2n len ->k<=total_base+total_rate*Ykt(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Lemma total_lookup:FLOOKUP Yi(strlit "rlp_item_total")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykt(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
Lemma el_values(a b c:panSem.v 64):EL 0[a;b;c]=a/\EL 1[a;b;c]=b/\EL 2[a;b;c]=c.
Proof. repeat split. Qed.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma item_span(p len h b:word 64):YDM len h b ->w2n(h+b)%w=w2n h+w2n b/\1<=w2n h+w2n b/\w2n h+w2n b<=w2n len/\ Ykt(w2n(p+h)%w)0(w2n b)<=Ykt(w2n p)0(w2n h+w2n b) /\Ykt(w2n p)0(w2n h+w2n b)<=Ykt(w2n p)0(w2n len).
Proof.
intros[A B];pose proof(Ykd len);pose proof(Ykd p);split;[apply sum_value;lia|split;[lia|split;[exact B|split]]].
- eapply N.le_trans;[apply YkNe;unfold wrap in*;lia|apply Y2t;lia].
- apply Y2t;lia.
Qed.
Lemma YlEN(p len h b:word 64):YDM len h b ->YrC p ->0<w2n h ->Ykt(w2n(p+h)%w)0(w2n b)+1<=Ykt(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Pos;pose proof(Ykd len);pose proof(Ykd p).
pose proof(YkNe p h(w2n b)ltac:(unfold wrap in*;lia))as Re.
pose proof(YkNV p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(YkNU(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(Y2t(w2n p) (w2n h) (w2n h+w2n b)1(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in*;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YDM _ ?h ?b,In:YrC _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlEN p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YDM _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=1644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ykt(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=Ykt(w2n p)0(w2n len) ->k<=count_steps(Ykt(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=Ykt(w2n p)0(w2n o) /\a<=20+count_rate*Ykt(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YrC(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ykt(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ Ykt(w2n p)0(w2n o)+1<=Ykt(w2n p)0(w2n o+w2n t) /\ Ykt(w2n p)0(w2n o)+Ykt(w2n(p+o)%w)0(w2n t)<=Ykt(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ykd len);pose proof(Ykd p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNV p o B);pose proof(YkNe p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNU(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(Y2t(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhvL c(n2w 1))as S1;rewrite Y1y in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye0(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(Y2t(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YrC _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(Y2t(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkNe p o(w2n(len-o)%w))as R;pose proof(Ykd p);pose proof(Ykd len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNU(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdZV.
Module QdZW.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QU QaA QbY Qap QT QN QQ QdW QhL.
Import Qmb Qa0F QsF QdIn.
Import IRBackCapDecoderItems(YkNe).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZV.
Section Early.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition YlEO:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=> ~YrC p/\ (forall k,k<=25 ->kx k) |_=>False end.
Theorem early_ok:spec_ok(strlit "rlp_item_header")YlEO.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _(header_table_ok F)header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Bad&Hx).
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;repeat first[contradiction|exact I|progress intros|progress values|shifts|unknown|open_step|progress unfold fails|match goal with|- _/\ _=>split end];unfold after in*;try solve[apply Hx;lia|contradiction].
all:try(intros;apply Hx;lia).
all:tests;numbers;try solve[contradiction|apply Hx;lia|lia].
Qed.
End Early.
Import QaM Qa0R Qa0Q.
Lemma no_byte {F}(s t:state 64 F)pos finish k r:mapped s ->Ya s(strlit "pos")pos ->Ya s(strlit "end")finish ->pos<>finish -> ~YrC pos ->evaluate(snd YoV,s)=(r,t) ->r<>Some TimeOut ->source_work YF(snd YoV)s=Some k ->k<=43.
Proof.
intros M P E Ne Bad Run OK W.
set(l:=[(strlit "pos",ValWord pos);(strlit "end",ValWord finish)]).
assert(I:env_is s l).
{ intros x v u;unfold l;cbn[assoc];unfold Ya in P,E.
destruct(YdD x(strlit "pos"))as[->|D];[congruence|].
destruct(YdD x(strlit "end"))as[->|D'];congruence. }
set(T:=[(strlit "rlp_item_header",YlEO)]).
assert(Valid:@specs_ok F T)by(apply specs_cons;[exact(early_ok F)|apply specs_nil]).
set(B:=fun j:N=>j<=43).
assert(G:forall w,goes T 10(snd YoV)l w 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)).
{ intro w;unfold T,l,B;rewrite Ya8y,Ya8v;unfold local_word.
open_step.
walk.
all:unfold YlEO,after in*;tests;try assumption;try lia.
- contradiction.
- split;[exact Bad|intros;lia]. }
pose proof(@goes_sound F T 10 Valid _ s l _ 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)M I(YEC F _) (G _)r t k Run OK W)as Cost.
destruct r as[[]|];cbn[outcome]in Cost;try contradiction;try exact Cost;first[destruct Cost as(? &_&Z);exact Z|destruct Cost as(? & ? &_&_&Z);exact Z].
Qed.
End QdZW.
Module QdZX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qxj Qa0N Qa0K QU QzG Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qom QU QT QN.
Import QaM QaB QzG QQ Qa0O Qa0N Qxj Qa0F QcY Qaj Qbu Qap QaA QbY Qbe Qa0K.
Import QrT Qa0H Qa0P Qa0Q Qa0R QeQ Qmz Qb5.
Import list.
Import QdW QhL QsF QdIn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition walk_rank base limit pos(ends:list(word 64)):=47+484*Ykt(w2n base) (Ymb base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Ys4 s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YrC pos ->Ymb base pos<x ->x<=limit ->1+Ykt(w2n base)x limit<=Ykt(w2n base) (Ymb base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkNV base(pos-base)%w B)as S0;fold(Ymb base pos)in S0.
pose proof(YkNU(w2n base) (Ymb base pos) (Ymb base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(Y2t(w2n base)x limit(Ymb base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ys4 s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya77,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya79 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Ys4;subst t.
assert(Hfloor:Ya7A s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ys4 s base limit pos finish top floor ends ->pos=finish ->evaluate(Ya7E,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3s _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Ys4;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Ys4 s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YYc h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YDM(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8d,s)=(None,t) ->exists pos' finish' top' floor' ends',Ys4 t base limit pos' finish' top' floor' ends' /\ Ymb base pos<Ymb base pos' /\ Ymb base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5d _ _ _ _ _ _ _ stack)as U.
destruct(Ya5f _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5c _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8d)in E;cbn[Ya8d evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y6R,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMc _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YDM in fit;split;[lia|split;lia]].
unfold Ys4,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y6R,s)=(None,t))in E.
destruct(Ya8c s t base limit pos finish top floor ends _ _ M ltac:(unfold Ys4;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YDM in fit;destruct tagged as[T|T];[contradiction|];split;[lia|split;lia].
Qed.
Lemma header_reads {F} (s u:state 64 F) (p len:word 64)pc ls sh ls' v:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->ls'=ls ->evaluate(pc,set_locals ls' (dec_clock s))=(Some(panSem.Return v),u) ->YrC p.
Proof.
intros M L ->E;unfold lookup_code in L;rewrite header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
destruct(YaD YF(Yh guestFn_rlp_item_header) (set_locals(FEMPTY|++ZIP(map fst[(strlit "p",One);(strlit "len",One)],[ValWord p;ValWord len])) (dec_clock s)))as[k K].
destruct(header_ok F _ _ _ header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun _ _ _=>YrC p)M(YEC F _)eq_refl eq_refl(conj(fun _ _=>I) (fun _ _ _ _ _ _ B _ _=>B))_ _ k E ltac:(discriminate)K)as(w&_&B);exact B.
Qed.
Theorem consume_walks {F} (s t:state 64 F)base limit pos finish top floor ends:mapped s ->Ys4 s base limit pos finish top floor ends ->evaluate(Ya8s,s)=(None,t) ->exists n,n+437<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E;rewrite Ya8v in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8S _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
assert(Read:YrC pos)by exact(header_reads s z pos(finish-pos)%w _ _ _ _ _ M Look eq_refl B).
pose proof(Ya8r _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YYc h len flag) (set_locals(locals s)z))in*.
destruct(YdV _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8t local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(YdV _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8u local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Ys4 s3 base limit pos finish top floor ends).
{ unfold Ys4,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya7A in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split;[pose proof(read_moves base pos limit _ Read Moves Room);unfold walk_rank;lia|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7H;[repeat split;discriminate|]);exact post.
Qed.
Import QaR.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(YaD charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(YaD charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdZW.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Ys4 s base limit pos pos top floor ends ->evaluate(snd YoV,s)=(r,t) ->r<>Some TimeOut ->source_work YF(snd YoV)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8y,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8y,YaW in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Ya7E,s)=(r,t))in Run.
change(YiW 4(work_layer YF(source_work YF)Ya7E s)=Some k)in W.
rewrite<-YaW in W.
destruct(YaD YF Ya7E s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Ydr((fun _=>None))Ya7E=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(YeF(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb9 F YF(snd YoV)433 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst YoV) (snd YoV),s)=(r,t) ->r<>Some TimeOut ->source_work YF(While(fst YoV) (snd YoV))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YF(fst YoV) (snd YoV) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YF(While(fst YoV) (snd YoV)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya91 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YrC pos))as[In|Bad].
+assert(L:Ymb base pos<Ymb base finish).
{ assert(N:Ymb base pos<>Ymb base finish).
{ unfold Ymb;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5d _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8x(snd YoV)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Ys4(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8y,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*destruct(consume_walks cur u base limit pos finish top floor ends Mc Rd B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(47+484*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb9 F YF(snd YoV)433 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybr s(Yh guestFn__rlp_validate_items_body) (walk_cost 433(Ykt(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9S in E,W.
unfold walk_cost;set(size:=Ykt(w2n p0)0(w2n len0)).
replace(17+(47+484*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(47+484*size))))))by(change(2+(2+(4+(2+(7+(47+484*size)))))=17+(47+484*size));lia).
eapply YpU;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(YpU _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(YpU _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YBi _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(YpU _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=Ymb base(base+len)%w).
assert(off:Ymb base base=0)by(unfold Ymb;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Ys4,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaW in Work;cbn[work_layer]in Work.
set(loop:=While(fst YoV) (snd YoV))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaD YF loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=47+484*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,Ymb;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaW in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(47+484*size)) ||change(1+(q+2)<=7+(47+484*size));nia.
Qed.
End QdZX.
Module QdZY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL.
Import Qmb Qxj Qa0F QbQ Qbe QsF QdIn.
Import IRBackCapDecoderItems(YkNe).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=200.
Definition short_read:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=300.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YrC p ->YDM len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=30+20*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(Ye0(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YXE;pose proof(Ykd n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YrC p ->YDM len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@Yb9 F YF(Yh guestFn_rlp_item_header)header_cost.
Proof.
refine(YqD F header_table 40 _[strlit "p";strlit "len"]_ header_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try lia.
Qed.
End Reads.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb5.Ybr F).
  Lemma set_price m f n:@Ydp F(YaN m) ->(forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) ->@Yb9 F YF p n) -> @Ydp F(YaN(m|+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold YaN in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _)as[<-|D];[injection P as<-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0|+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@Ydp F(YaN walk_table).
Proof. apply set_price;[exact(YWg 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _<- _;exact(header_price F)]. Qed.
Definition walk_step:N:=433.
Example walk_step_checked:match Ydr(YaN walk_table) (snd YoV)with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@Yb9 F YF(snd YoV)walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(Ydr(YaN walk_table) (snd YoV))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YeF _ walk_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Lists.
End QdZY.
Module QdZZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QdW QhL.
Import Qmb Qxj QsX Qq5 QbQ Qbe Qmz QsF QdIo QdIn.
Import IRBackCapDecoderItems(YkNe).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZV QdZX QdZY.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb5.Ybr F).
Definition validate_steps size:N:=144+484*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybr s(Yh guestFn_rlp_validate_items) (validate_steps(Ykt(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ykt(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybr s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YF(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YF c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YeF(YaN Y8t)YaKl(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGP p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(YeF(YaN Y8t)YaKl(YaKk(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YeF(YaN Y8t)YaKl _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YF in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykt(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhrx.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEC|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=484.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykt(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ykt(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YrC p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*Ykt(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YDM _ ?h ?b,In:YrC _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlEN p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YDM _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YrC _,Fit:YDM _ ?h ?b|- _=>pose proof(YkNV p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(Y2t(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=504.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ykt(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=Ykt(w2n p)0(w2n len) ->k<=count_steps(Ykt(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=Ykt(w2n p)0(w2n o) /\a<=20+count_rate*Ykt(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YrC(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ykt(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ Ykt(w2n p)0(w2n o)+1<=Ykt(w2n p)0(w2n o+w2n t) /\ Ykt(w2n p)0(w2n o)+Ykt(w2n(p+o)%w)0(w2n t)<=Ykt(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ykd len);pose proof(Ykd p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNV p o B);pose proof(YkNe p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNU(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(Y2t(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhvL c(n2w 1))as S1;rewrite Y1y in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye0(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(Y2t(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YrC _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(Y2t(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkNe p o(w2n(len-o)%w))as R;pose proof(Ykd p);pose proof(Ykd len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNU(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdZZ.
Module QdZa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ Qbe QsF QdIn QdZV QdZZ QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiC9:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfq room_cost).
Proof.
apply(YuY F _ _ _ _ _ alloc_lookup);pose proof YiC9 as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWg 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfq room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yhb.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykt(w2n p)0(w2n len)) ->k<=count_steps Yhb.
Proof. pose proof(YkNT(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Theorem item_price:@Yb9 F YF(Yh guestFn_rlp_item)item_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb9 F YF(Yh guestFn_rlp_list_count) (count_steps Yhb).
Proof.
refine(YqD F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yhb in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye0(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydp F(YaN decode_table).
Proof.
apply set_price;[exact(YWg 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Ydr(YaN decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb9 F YF(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Ydr _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YeF _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yhb,item_cost,decode_cost).
End QdZa.
Module QdZb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ QsF QdIn QdZV QdZZ QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=300.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiC9:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfq room_cost).
Proof.
apply(YuY F _ _ _ _ _ alloc_lookup);pose proof YiC9 as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWg 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfq room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yhb.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykt(w2n p)0(w2n len)) ->k<=count_steps Yhb.
Proof. pose proof(YkNT(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Theorem item_price:@Yb9 F YF(Yh guestFn_rlp_item)item_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps Yhb+400*Yhb.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps Yhb+400*w2n i.
Theorem slices_price:@Yb9 F YF(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=Ykt _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yhb)by(eapply N.le_trans;[exact Sz|apply YkNT;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(Ye0(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YXE;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QdZb.
Module QdZc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QsF QdIn QdZV QdZZ QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import QdZb Qad QcJO.
Lemma slice_cap(p n e:word 64):w2n(Yac p(n*e)%w)<=w2n Yy ->ordinaryDomain p ->w2n n<=Yhb ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(YhvM _ D)as[L U];unfold Yhb in N.
unfold YOa,Yco in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yac in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)Yhws);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(Yhwt F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Definition slices_cost:N:=1000+count_steps Yhb+400*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yac arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps Yhb+400*w2n i.
Theorem slices_price:@Yb9 F YF(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold Yhws in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=Ykt _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yhb)by(eapply N.le_trans;[exact Sz|apply YkNT;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(Ye0(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YXE;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End QdZc.
Module QdZd.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbQ Qa5Y Qv2 Qa3J Qa5Z Qa5X Qbe Qas QT QN QQ Qap QfC Qa0X Qbu QJ QdIq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QoO QdZV QdZZ QdZY QdIn QsF.
Definition quick_read:=QdIq.capped_prices|+ (strlit "rlp_item",QdZb.item_cost) |+ (strlit "rlp_list_count",count_steps Yhb) |+ (strlit "rlp_list_to_slices",QdZc.slices_cost) |+ (strlit "rlp_decode_fully",QdZa.decode_cost).
Definition capped_prices:=List.fold_left YkNf YkNg quick_read.
Lemma capped_prices_sound F:@Ydp F(YaN capped_prices).
Proof.
unfold capped_prices;apply YkNi;unfold quick_read.
refine(YlN _ _ _ _ _ _ _ _(QdZa.decode_price F)).
refine(YlN _ _ _ _ _ _ _ _(QdZc.slices_price F)).
refine(YlN _ _ _ _ _ _ _ _(QdZa.count_price F)).
refine(YlN _ _ _ _ _ _(QdIq.capped_prices_sound F)_(QdZb.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Ydr(YaN capped_prices) (snd Yis)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Ydr(YaN capped_prices) (snd Yis)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yasa(YaN capped_prices) (Y1Y(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yasa(YaN capped_prices) (Y1Y(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaN decoder_from_row Y1Y decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y1M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y79 F(strlit "_decode_witness_node") (Y1Y(decoder_from_row decoder_row))).
{ apply(YasZ _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasX F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(YafD _ _ _(capped_prices_sound F) (YafL _ _ _(capped_prices_sound F)Node)Yaf5 _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->Yb0 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdZd.
Module QdZe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import QfC Qbu Qap Qbe QbQ QcL Qc6.
Import panProps.
Import QbY QdIq QdKf QdZd.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some Ykdv.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaN capped_prices)leaf_body.
Definition leaf_cost:N:=Eval vm_compute in match leaf_calculation with Some n=>n|None=>0 end.
Print leaf_cost.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=Ykdk) ->@Yb9 F YF p 150.
Proof.
intros D.
assert(Q:exists n,Ydr(YaN capped_prices)p=Some n/\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n&Q&Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(YeF _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Yb9 F YF leaf_body leaf_cost.
Proof.
refine(YBz _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply Ykdw with(p:=nonce_step);[exact Ykdt|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply Ykdw with(p:=Ykdk);[exact Ykdu|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End QdZe.
Module QHt.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Open Scope N_scope.
Import Qyh QJ QBV.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QdW Qf5 QcL.
Import words.
Import QGX QJl Qta Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0.
  Import QNz.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=YkeL trie_given(YFW trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaN leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaN leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app YlO[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Definition fast_extras:=[(strlit "ws_account_leaf",QdZU.leaf_steps);(strlit "decode_account_from_leaf",QdZe.leaf_cost)].
Lemma fast_rows {F} root(start:state 64 F):List.Forall(Ya9 root start)fast_extras.
Proof.
unfold fast_extras;constructor.
- refine(Qki.Yeq root start "ws_account_leaf" _ _ _(YdP _ _ _ _(QdZU.YlEM F)));vm_compute;reflexivity.
- constructor;[|constructor].
refine(Qki.Yeq root start "decode_account_from_leaf" _ _ _(YdP _ _ _ _(@QdZe.account_price F)));vm_compute;reflexivity.
Qed.
Definition fast_price:=Eval vm_compute in match grow lean_rate(known(Yb8 fast_extras)sharp_rows)Yfb 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Print fast_price.
Lemma fast_checked:grow lean_rate(known(Yb8 fast_extras)sharp_rows)Yfb 100%nat[] (Yh guestFn_ws_get_account_optional)=Some fast_price.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=Yff lean_rate(known(Yb8 extras)sharp_rows)Yfb 200 names[(strlit "ws_get_account_optional",([top],fast_price));Yeu pre_new].
End QHt.
Module QdZf.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import QGX QJl Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 QHt.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:=Eval vm_compute in match YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:Yei(YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdZf.
Module QdZg.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 QFX Qhh Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork QJy.
Import Qc6 QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import QMO Qa3.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->Ymw u ->source_work YF YR(dec_clock s)=Some k ->exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/((p'+98<=p/\exists m,YeY u m/\m+98<=n) \/ (p'+5<=p/\k+rate*room u<=dear*5+rate*room s)) \/(p'+32<=p/\k+rate*room u<=dear*32+rate*room s)).
Hypothesis Steps:YUF root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:YbF rate root start YR terminal.
Hypothesis Done:forall s t,reached root start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh rate s YR((cheap+dear)*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,YeY s n ->P s p ->has_heap s ->reached root start Yb7 s ->mapped s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yb7 s=Some k ->k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YaxT s n Pot)as Positive.
assert(Idle:forall x h,~Ymw x ->has_heap x ->evaluate(Yb7,x)=(r,t) ->source_work YF Yb7 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkfR x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(Ymw s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaW,J in W;change(YF(While Yaq YR))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YF Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9N _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Ymw u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
assert(Step:j+dear*p'+rate*room u<=cheap+dear*p+rate*room s ->4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*p+rate*room s).
{ intro A;exact(ledger_step n m(dear*p') (dear*p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
destruct Pay as[(Le&K)|[[(Le&m' &Pm' &Dm)|(Le&K)]|(Le&K)]].
+apply Step;assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=(cheap+dear)*98+rate*room s)in Charged.
pose proof(YEp u _ _ Pm Pm')as<-.
pose proof(N.mul_le_mono_l _ _(4+cheap)Dm)as Enough;rewrite N.mul_add_distr_l in Enough;lia.
+apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
+apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaD YF Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9N _ _ _ B)];change(While Yaq YR)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens: (forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,YeY s n/\n<=cap/\P s p/\p<=tokens) ->YbF rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens))by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb7 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YKV s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap(reached_child _ _ _ _ _ _ Rx(seq_left_run Yb7 _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QdZg.
Module QdZh.
Import QaT Qh8 Qhl QaX QbJ Qbb Qha Qa7.
Import QaN Qc4 ProtectedGlobal.
Import QgK QgU QbX Qfq.
Import Qbs Qa3 QnV Qa6 QK1 QIs Qadt.
Import Qnr QaP QhS Qeg Qms Qhi Qgq Qj0.
Import Qf1 Qva Qke.
Import QdP QlW.
Import QfC Qqm.
Import Q2b QPh QD2 Qer.
Import QDw Qwf QtQ QAk.
Import Qgi QkI QUR Qlf QeN QmF Qom.
Import QhC.
Import QiQ SiteTracker.
Import QrA.
Import MessageFields.
Import QRx.
Import Qj5 QPa Qkh.
Import Qxp Qjt Qjd QjS QbF4 Qn2.
Import QfJ.
Import Q8R QZ6 QgA.
Import QV5.
Import QBm.
Import Qng QPW.
Import Q1B.
Import Qsu QO2 QPC Qof.
Import Qcw QEN Qr6 QUU.
Import Qa9F.
Import Qa3D.
Import Qdu.
Import Qwc.
Import Qarf.
Import Qg1 Qmo.
Import Qfx.
Import QbCR QbCW QbCa QbCZ QbCg QqB QoA QbCm QbDQ.
Import QbDU.
Import Qp5.
Import QjF.
Import QGW.
Import Q4O.
Import QyQ.
Import Qvv.
Import Qiq.
Import Qgv.
Import QXi.
Import QadT QbCA QbD4.
Import QhK Qfp Qaqt.
Import QCE Q0g.
Import QO7.
Import QrT.
Import QbY QSX.
Import QUg.
Import Qy7.
Import Qtj QFk QdU QT5 Q0p QyU Qqf QbZ QbI QT1.
Import QgG Qsd FrameIterationWork Qa5 Qbr QaR QaI QjP QoW.
Import QhE Qau QtI QZ Qah Qgy QkG Qad QL4 QxV Qfr Qet QaF QbO QbF Qbd Qai QY QG QfS Qt8.
Import BBCopy.
Import Qat QT Qaa Qao Qkt Qtp QQ Qac QJ Qab Qaj QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QrA Qat QZ QT Qaa Qao Qah Qgy Qkt Qtp Qqf QQ QbO Qac Qai QJ QY QN QkG Qau QG Qad.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QbZ QaF Qao QbI Qah Qkt QQ QbO Qbd Qac Qji Qai QJ QY QN QG QW0 QT1 Qh0.
Import Qat.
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
Import Qjv QnS QgG Qkn.
Import SourceSemantics Parameters.
Import BBPc Q50.
Import QcNa Q15.
Import Qco0 QL4 QtI Qd0D QD7 QIO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QJr.
Lemma YlEP {F}(en z:state 64 F)op f p rv ev: (exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->FLOOKUP Yi f=Some([],(p,One)) ->mapped en -> (forall v u,evaluate(p,set_locals FEMPTY(dec_clock(YaY en op)))=(Some(panSem.Return v),u) ->spendable u ev+5<=spendable en ev) ->evaluate(dispatcher,YaY en op)=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Proof.
intros(cost&R)Fn M Pay Body.
destruct(Yly _ _ _ R(YaY en op)eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaT6 f p(YaY en op)z rv(proj1 M)(Yxk _ _ Fn)Body)as(v&last&E&Mem&_).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybk,Yj in*;rewrite Mem;exact Drop.
Qed.
Theorem YlEQ input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->YdH a ev ->forall z rv,evaluate(dispatcher,YaY a(n2w 71))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable a ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T Al.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Route:exists cost,Yf6(n2w 71)dispatcher=Some(cost,Some(Yki(strlit "op_selfbalance"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_selfbalance")=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YPt _ _ a u _ _ _ Route Fn(reached_root _ _)Fetch M Run)as At.
set(h:=set_locals FEMPTY(dec_clock(YaY a(n2w 71))))in*.
assert(E:Yl h=Yl a)by reflexivity.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(I:qbb a ev rec h)by exact(YhE a a h ev rec E(conj(conj St(fun _ _=>eq_refl))Pb)).
assert(Mt:Yie a h ev rec)by exact(Yny a a h ev rec eq_refl(conj(conj St Al)(N.le_refl _))).
destruct(YfD bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
intros z0 rv0 Disp;refine(YlEP a z0 _ _ _ rv0 ev Route Fn M _ Disp);intros v0 t Body.
pose proof(Logic.I:returned(Some(panSem.Return v0)))as Flow.
change(evaluate(Yh guestFn_op_selfbalance,h)=(Some(panSem.Return v0),t))in Body.
set(Low2:=fun x:S=>qbb a ev rec x/\YdH x ev/\spendable x ev+5<=spendable a ev).
refine(proj2(proj2(YjVB Yz a h t ev cm target _(fun x=>qbb a ev rec x/\Yie a x ev rec)Low2 At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1(proj1 Q)))))_ _ _ _ _(conj I Mt)Body Flow))).
- intros x y Eq(Q&G);exact(conj(YhE a x y ev rec Eq Q)(Yny a x y ev rec(f_equal(@Yx _)Eq)G)).
- intros x y Eq(Q&L&D2);split;[exact(YhE a x y ev rec Eq Q)|].
change(YdH(Yl y)ev/\spendable(Yl y)ev+5<=spendable a ev);rewrite Eq;exact(conj L D2).
- intros stmt x y o' fuel Meter Check Mx((Bw&Buf) &G)Phr Fl.
split;[|exact(YHf a x y ev rec G(YEn stmt x y ev rec fuel o' Meter Mx Fr Gap(proj1 G)Phr Fl))].
exact(conj(YOh x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl) (proj2(Ys7 stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros stmt x y o' fuel Meter Check Mx((Bw&Buf) &L&D2)Phr Fl.
pose proof(YEn stmt x y ev rec fuel o' Meter Mx Fr Gap(conj(proj1 Bw)L)Phr Fl)as((_&Ly) &Le).
split;[|split;[exact Ly|lia]].
exact(conj(YOh x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl) (proj2(Ys7 stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros en z v Site(mid&Fee&Eq)Arg(Q&G)Get.
pose proof(YiAe h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Y5N a h en ev(YPv a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFy ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YHl true en tx target).
{ destruct(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfo en ev rec(proj1(proj1 Q)))as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yi3U input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q)as Qz.
assert(Den:spendable en ev+5<=spendable a ev).
{ assert(Paid:spendable mid ev+5<=spendable h ev).
{ pose proof(charge_call_exact(panLang.Const(n2w 5))(n2w 5)h mid ev Mh Fr(proj1(proj1(proj1(proj1 I))))eq_refl Fee)as X.
change(w2n(n2w 5:word 64))with 5 in X;lia. }
change(spendable(Yl en)ev+5<=spendable a ev);rewrite Eq;exact Paid. }
assert(Gz:Yie en z ev rec).
{ assert(Gn:Yie en en ev rec)by exact(conj(proj1 G)(N.le_refl _)).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
apply(YqE en en z ev rec Gn(proj1(proj1 Qz))).
intros i Ii;unfold Yj.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YJZ input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root Site)Live target Phase Arg Sp ltac:(rewrite Off;lia)ltac:(rewrite Off;lia)U P Get ltac:(lia)). }
exact(conj Qz(conj(proj2(proj1 Gz))(N.le_trans _ _ _(proj1(N.add_le_mono_r _ _ 5) (proj2 Gz))Den))).
Qed.
End QdZh.
Module QdZi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk8 QuZ QcM QlQ QbZ QaF Qer Qcn FrameIterationWork Qa5 QbL Qao QbU Qam QbK QaR QQ QbF Qbd QaA QJ QVO QN QG Qap Qa3 QfS.
Import SourceSemantics.
Import QuE QF7 Qe5 QbTC Qb9 QgD Qh0 QeD Qy7 QcM Qet QgA Qlk QVO Qbd QaP QaI Qab Qbs QY QaF QaA Qap Qaj.
Import QbK Qcn QDw Qj5 QbF QPa Qkh Qai Qcs Qbr QG QaR Qah Qb8 Qa5 QRx QvN.
Import ProtectedGlobal.
Import Qam FrameIterationWork QbU Qer.
Import Qdu QkI QfJ Qwf QN QT Qao QQ QbI QfS QbL Qa6 QaG QlQ Qgi QtQ QbZ QdY Qbb Qa3 Qarf QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx QaG QaI Qa5 Qb8 Qap QaA QaR.
Import QaF Qao FrameIterationWork Qbd.
Import Qbr Qp3 Qcw QbU Qeg.
Import QZ6 QbCW QbCa QbI QbCZ Q8R QbCR QdY QbCg QbL QgA Qom QAk QbF.
Import Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QY QaX Qah QaT QG Qam Qac Qaj QgU QbX Qab Qau Qfq Qa7 Qbb.
Import Ast HostMemory.
Import Qgi QfS.
Import QbZ4 QbsG Qbvf Qbvd QbZ3 Qbl7 QbYL QbiB QbiD QdU QT QaF QaG QbI QaN QQ QbF Qac Qai QJ Qab QY QN SiteTracker.
Import QcLA QlQ Qah QG.
Import panSem.
Import QgG Qe5 QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW QrF.
Import QhE QbZ QaG Qau Qah QlQ Qet QaF QbO QbF Qbd Qai QY QG QfS.
Import BBCopy QbI QdY QaI.
Import Qat QT Qao QQ Qac QJ Qab Qaj QN.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO Qac Qai QJ QY QN Qau QG Qab QfJ.
Import alignment.
Import SourceSemantics.
Import Qao QbO Qji QW0 QT1 QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qbd.
Import Qa5 QbI Qcs QY Qjv QnS QaG QbZ QkI QaF Qab Qac QgA QfJ QmF QgG Qe5 Qa3 Qb9 Qbr Qb8 Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qah QQ Qai QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import Qk8 BBPc Qlk QT1 QW0.
Import Q5r Qh3 Qer QbTC QuE QgA Q50 QD7 Qd0E.
Import QgG Qe5 QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW QrF.
Import QhE QbZ QaG Qau Qah QlQ Qet QaF QbO QbF Qbd Qai QY QG QfS.
Import BBCopy QbI QdY QaI.
Import Qat QT Qao QQ Qac QJ Qab Qaj QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO Qac Qai QJ QY QN Qau QG Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QbZ QaF Qao QaG QbI Qah QQ QbO Qbd Qac Qji Qai QJ QY QN QG QW0 QT1 QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa5 QbI Qcs QY Qjv QnS QaG QbZ QkI QaF Qab Qac QgA QfJ QmF QgG Qe5 Qa3 Qb9 Qbr Qb8 Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qah QQ Qai QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import Qe5.
Import Qk8 BBPc Q50 Qlk QuE Qb9 QrF QT1 QW0.
Import Q5r Qer.
Import Qww QpX Qa3 QdY Qaj.
Import QZQ QbIP Qab SiteTracker.
Import QgG Qat QT Qet QbO QbF Qbd QY QfS.
Import QDr FirstDirectRows Qy7.
Import BBCopy QcM Qsd QcJr QlQ QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QaG QbI Qah Qcs QT1 QcNk QcNa QcJq QcK8 QcJn Qbr QaR QQ QaI Qac Qai QaA QJ QN Q15 QG Qap QoW.
Import QTt QcPU QcPj.
Import HostMemory.
Import QgG Qe5 QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW QrF.
Import QhE QbZ QaG Qau Qah QlQ Qet QaF QbO QbF Qbd Qai QY QG QfS.
Import BBCopy QbI QdY QaI.
Import Qat QT Qao QQ Qac QJ Qab Qaj QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO Qac Qai QJ QY QN Qau QG Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QbZ QaF Qao QaG QbI Qah QQ QbO Qbd Qac Qji Qai QJ QY QN QG QW0 QT1 QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa5 QbI Qcs QY Qjv QnS QaG QbZ QkI QaF Qab Qac QgA QfJ QmF QgG Qe5 Qa3 Qb9 Qbr Qb8 Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qah QQ Qai QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import Qe5.
Import Qk8 BBPc Q50 Qlk QuE Qb9 QrF QT1 QW0.
Import QcYn Q5r QFG QD7 QH6 QbK QFX QH0 Qap QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdUO Qsk QdUP QdUQ QD7 Qco0 Qco1 QdZh QdUG QdU Qtj.
Definition YlER(start:S)(x y:S)pc(byte:word 8):=let en:=Ybg(YaX(dec_clock x))pc in forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaB x ev rec ->Yh4 en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->YdL en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Theorem YlES input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->YbX start x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->YlER start x y pc byte -> (exists m,YeY y m/\m+5<=credit) \/cold y.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Yka _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yka _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yh4 en ev rec).
{ refine(Ysb x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YE in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yed x en ev eq_refl Buf)Fr Gap)as((Next&Keep) &Ret).
destruct(proj1(Yey u y ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
assert(Obs:Yd9(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(YC6(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(YaoV(dec_clock x)y j(proj1 Mx)Run W)as(e&Event&_&_).
assert(Em:empty_word x)by exact(YeQ input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+5<=spendable(dec_clock x)ev \/cold y).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YCe(dec_clock x)y j q(proj1 Mx)Run W Event).
- destruct Event as(p1&z&rv&P1&F1&_&Body&Ez);pose proof(YgI(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
left;change(spendable(Yl y)ev+5<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- right;apply Yl5M;exact(Yl5L(dec_clock x)y b0 q h j Mx Run W Event NC). }
destruct Debit as[Debit|Off];[left|right;exact Off].
assert(Bit:Ygn y ev rec<=1)by(unfold Ygn;destruct(_&&_)%bool;lia).
refine(YkfJ(dec_clock x)y ev rec tail origin stack credit 5 Nest(conj E(conj R(Qh3.YhJ x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YKV x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+Ygn y ev rec+5<=spendable(dec_clock x)ev+1+Ygn(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
Definition read_rule start lower byte:=forall head x y j pc b,YkfL start lower byte head x y j pc b ->YlER start x y pc b.
Theorem range_ready_debit input ctxt s0 k lower byte precondition:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In byte YfP ->byte<>253 ->dispatch_ready byte precondition start lower -> (forall a en u(b:word 8)ev rec,Yl en=Yl a ->reached QG.entry_call start Yz en ->w2n b=byte ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->lower<=clock u ->YaB a ev rec ->YaB en ev rec ->Yad a ev ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->YdH en ev ->Yem en ->YdL en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev) ->read_rule start lower byte.
Proof.
intros D start Writer NR Ready Step head x y j pc b(At&Past&On&Run&Next&Time&Bank&Meter&W&NC&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Al:forall ev rec,YaB x ev rec ->YdH en ev).
{ intros ev rec((Ev&_) &_);destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YE in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
pose proof(proj1(Yry x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,YaB x ev rec ->Yad x ev).
{ intros ev rec((Ev&_) &_);destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YE in*;rewrite E in Ev;injection Ev as<-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YaB x ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdL en u ev rec/\ forall z rv,evaluate(dispatcher,YaY en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(YUm input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(Yey x en ev rec eq_refl Live) (Yey x en ev rec eq_refl Live)(Yed x en ev eq_refl(Buf ev rec Live)) (Yed x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }
intros u ev rec Site Call Tu _ Live _ _ Fr Gap;exact(Facts u ev rec Site Call Tu Live Fr Gap).
Qed.
Theorem range_self_drop input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->dispatch_ready 71 YiAg start lower ->read_rule start lower 71.
Proof.
intros D start U P Ready.
refine(range_ready_debit input ctxt s0 k lower 71 YiAg D _ _ Ready _);[unfold YfP;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte in*.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&T).
split.
- exact(proj1(Yj0C input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Low Se Pe Fr Gap(YfE a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix) (YfD bs tx msg fence first a en ev Frame T)Al)).
- exact(YlEQ input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Low Se Pe Fr Gap(YfE a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix) (YfD bs tx msg fence first a en ev Frame T)Al).
Qed.
Theorem YlET input ctxt s0 k cut(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVa start cut ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<clock y ->YbX start x ->Yli x ->YeY x n ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->List.In(w2n b) [71] ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> (exists m,YeY y m/\m+5<=n) \/QdUG.cold y.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YLR start x(proj1 M)At)as(head&Top&Past).
refine(YlES input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(Ysw(dec_clock x)b \/Ysj(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Case':Ysw en b \/Ysj en b)by exact Short.
destruct(YgDn en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjU0 en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
destruct Light as(L71&_).
refine(range_self_drop input ctxt s0 k(cut+1)D U P L71 head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End QdZi.
Module QdZj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QvH SiteTracker Qaq Qj6 QJ QT QQ QaT QN.
Import QDr Qao.
Import Qy7 Qdu QfU QqW Qaj Qbm.
Import Qgi.
Import extra.
Import panProps.
Import Qy7 QT FirstDirectRows Qb9c Qww Qao QqW QJ Qdu QfU SiteTracker.
Import Qaq QN QfC QcE QfS Qac Qd0D QcT QjF Qak QQ QaG QEt.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QC6.
  Definition positive_range(i:option(N*N)):bool:=match i with Some(l,_)=>99<?l|None=>false end.
Definition is_nullary_charge f:=bool_decide(f=strlit "charge_gas").
  Fixpoint no_return(p:prog 64):bool:=match p with|Seq a b=>no_return a&&no_return b|If _ a b=>no_return a&&no_return b|Raise _ _=>true|_=>falls_through p end.
Lemma no_return_sound {F} p:no_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->False.
Proof.
induction p;cbn[no_return];intros H x y rv E;try solve[pose proof(YiI _ H _ _ _ E)as Bad;contradiction].
- apply andb_true_iff in H as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in E.
+injection E as -> <-;exact(IHp1 A _ _ _ L).
+exact(IHp2 B _ _ _ E).
- apply andb_true_iff in H as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]in E;try discriminate E.
destruct(negb _)in E;[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat lazymatch type of E with context[match ?q with _=>_ end]=>destruct q in E end;discriminate E.
Qed.
Section Paid.
Variable leaf:prog 64->bool.
Fixpoint must_pay(env:ranges)(p:prog 64):bool:=if leaf p then false else match p with|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&positive_range(erange 6 env e) |Seq a b=>must_pay env a|| (no_return a&&must_pay(after env a)b) |If _ a b=>must_pay env a&&must_pay env b|Dec x _ e b=>must_pay(put env x(erange 6 env e))b|DecCall x _ f args b=>must_pay(put env x(Y4k f(List.map(erange 6 env)args)))b|_=>false end.
Definition returning_flow(r:option(result 64)):Prop:=match r with None=>True|Some(panSem.Return _)=>True|_=>False end.
Lemma returning_launch r:returning_flow r ->YaZ r.
Proof. destruct r as[[| | | |v|tag ex|evt]|];cbn;tauto. Qed.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YE x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,Ye9 leaf callee p=true ->lreach root start p x ->I o x ->evaluate(p,x)=(r,y) ->YaZ r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->YhQ root start(I o)(DecCall k sh f args q)f args.
Theorem must_pay_sound p:forall env o x r y,Ye9 leaf callee p=true ->must_pay env p=true ->lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+100<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[must_pay]in Pay;lazymatch type of Pay with(if leaf ?q then _ else _)=true=>destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[Ye9]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(YjTd env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(YjTg 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+injection Run as<- <-;apply orb_true_iff in Pay as[Pay|Pay].
*exact(IHp1 env og x _ u A Pay Left Fit Own L Flow).
*apply andb_true_iff in Pay as(Falls&_).
destruct q as[| | | |rv|? ?|?];try contradiction;exfalso;exact(no_return_sound p1 Falls _ _ _ L).
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase x p1 x None u A Left(here og x Own)L Logic.I)as Mid.
apply orb_true_iff in Pay as[Pay|Pay].
*pose proof(IHp1 env og x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _(phrase u p2 u r y B Right(here x u Mid)Run(returning_launch r Flow))))as Le.
lia.
*apply andb_true_iff in Pay as(_&Pay).
pose proof(IHp2 _ x u r y B Pay Right(YjTk p1 env x u(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
pose proof(proj2(bound _ _ Mid))as Le;lia.
- apply andb_true_iff in Check as(A&B);apply andb_true_iff in Pay as(Pa&Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env og x r y A Pa On Fit Own Run Flow)|exact(IHp2 env og x r y B Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name&Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.ltb_lt in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as<- <-;contradiction]. }
destruct Args as(v&V);destruct(YjTg 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exfalso;exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls x key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At(here og x Own)Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y4k f(List.map(erange 6 env)args)))next)end.
{ refine(YjTd env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjTi x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+100<=spendable u ev)in Drop;change(spendable v ev+100<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.
End Paid.
Theorem paid_body_drop {F}(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:mapped h ->YH ev -> (forall o site f args,callee f=true ->YN site f args ->YhQ p h(YHY h ev rec o)site f args) ->Ye9 Yp5 callee p=true ->must_pay Yp5 env p=true ->fits env h ->Yh4 h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(must_pay_sound Yp5 p h ev callee(YHY h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(Y5V h ev rec o x y Eq).
- intros o x W;exact(YjTl h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.QfU.Ydg3 p h(YHY h ev rec o)(Y5V h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End QdZj.
Module QdZk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QtI Qy7 QbIR QbIU QT FirstDirectRows Qb9c Qww Qao QqW QQ Qa9 QJ Qdu QfU QN SiteTracker Qay Qbx.
Import list.
Import QvH SiteTracker Qay Qbx Qa9 Qj6 QJ QT QQ QaT QN QaE.
Import QDr Qao QbIR QbIT QtI Qy7 Qdu QfU QqW Qgi QfS QbIU QEt QC6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QdZj.
Example storage_pay:must_pay Yp5[](Yh guestFn_op_tstore)=true/\ must_pay Yp5[](Yh guestFn_op_sload)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma fits_none {F}(s:state 64 F):fits[]s.
Proof. intros x i L;discriminate L. Qed.
  Theorem tstore_body_drop {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb v:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yh4 h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run.
refine(paid_body_drop YL8(Yh guestFn_op_tstore)[]h t ev rec v M Fr _ tstore_checked(proj1 storage_pay)(fits_none h)Live Run).
intro o.
intros site f args Ch Here.
unfold YL8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjTo _ h ev rec M Fr Gap o site f args _ Here).
unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjTp _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Yxa guestFn_op_tstore h x z site args b ls rt q kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjTn h ev rec Fr Gap o x z W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
apply(YjTn h ev rec Fr Gap o x z W).
+exact(YfgD x z args b ls rt q(Yda _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt q M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QdZk.
Module QdZl.
Import Qww QpX Qa3 Qja Qa8 QyM Qaj Qag QyX.
Import QZQ QbIP Qab SiteTracker.
Import QgG Qat QT Qfr Qet QbO QbF Qbd QfS Qt8 Qad.
Import QJ8 QDr QI6 FirstDirectRows Qy7.
Import BBCopy Qqo Qsd QcJr QaF FrameIterationWork Qa5 Qao Qah QT1 QcNk QcNa QcJq QcK8 QcJn Qbr QaR QQ QaI Qac QJ QN Q15 QoW.
Import QTt QcPU QcPj QZ.
Import HostMemory.
Import QgG Qe5 Qqo Qsd FrameIterationWork Qa5 Qbr QaR QjP QoW QrF.
Import QhE Qau Qah Qad Qfr Qet QaF QbO QbF Qbd QfS Qt8 QyX.
Import BBCopy QaI.
Import Qat QT Qao QQ Qac QJ Qab Qaj QN QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QZ QT Qao Qah QQ QbO Qac QJ QN Qau Qad Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QaF Qao Qah QQ QbO Qbd Qac Qji QJ QN QW0 QT1 QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbd.
Import Qa5 QnS QkI QZ QaF Qab Qac QgA QfJ QmF QgG Qe5 Qa3 Qbr QaR Qet Qkn.
Import Qa8 Qja Qah QQ BBCopy.
Import Qh0.
Import SourceSemantics Parameters.
Import Qe5.
Import BBPc Q50 QrF QT1 QW0.
Import QbTD QcYn Q2Z Q5r Qcnz Qwc QHJ QD7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import QdUR QdZk.
Lemma YlEU {F}(en z:state 64 F)op f p rv ev: (exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->FLOOKUP Yi f=Some([],(p,One)) ->mapped en -> (forall v u,evaluate(p,set_locals FEMPTY(dec_clock(YaY en op)))=(Some(panSem.Return v),u) ->spendable u ev+100<=spendable en ev) ->evaluate(dispatcher,YaY en op)=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Proof.
intros(cost&R)Fn M Pay Body.
destruct(Yly _ _ _ R(YaY en op)eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaT6 f p(YaY en op)z rv(proj1 M)(Yxk _ _ Fn)Body)as(v&last&E&Mem&_).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybk,Yj in*;rewrite Mem;exact Drop.
Qed.
Theorem range_transient_drop input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in dispatch_ready 93 Yi1t start lower ->read_rule start lower 93.
Proof.
intros D start Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(range_ready_debit input ctxt s0 k lower 93 Yi1t D _ ltac:(lia)Ready _);[unfold YfP;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Tab:Yi1t en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;split.
- exact(YS9 a en _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals a);exact J. }
destruct(Yi1u input ctxt s0 k en ev rec D Site Tab)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YkZ input ctxt s0 k en _ _ D Site(reached_root _ _))as(b' &B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in*;rewrite Byte in*.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- exact(proj1(YgEA en u ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap(conj Se Al)R Key ltac:(change sourceBase with 2701131776 in Lo;lia)Space Before After J Cap Sk Order Fetch Run)).
- intros z rv Disp.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
refine(YlEU en z _ _ _ rv ev tstore_route Fn Ms _ Disp);intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w 93))))in*.
pose proof(Yhd en h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
assert(Lo8:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Lo8 Space)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Good.
change(w2n Yy)with scratchStart in Lim.
exact(tstore_body_drop h y bs pl rows n bo arr tx log builder msg fence first ev rec kb v Ms Good(proj1(proj1 Se))Fr Gap Key ltac:(lia)Before After J Cap Sk Order(conj Se Al)Body).
Qed.
End QdZl.
Module QdZm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcM QaF Qer Qcn FrameIterationWork Qa5 Qao QbU Qam QaR QQ QbF QaA QJ QN QG Qap Qa3.
Import SourceSemantics.
Import QuE QF7 QbTC Qb9 QgD Qh0 QeD Qy7 QcM Qet QgA QaP QaI Qab Qbs QaF QaA Qap.
Import Qcn QDw Qj5 QbF QPa Qkh Qbr QG QaR Qah Qa5 QRx.
Import ProtectedGlobal.
Import Qam FrameIterationWork QbU Qer.
Import Qdu QkI QfJ Qwf QN QT Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx QaI Qa5 Qap QaA QaR.
Import QaF Qao FrameIterationWork.
Import Qbr Qp3 Qcw QbU Qeg.
Import QZ6 QbCW QbCa QbCZ Q8R QbCR QbCg QgA Qom QAk QbF.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QaX Qah QaT QG Qam QgU QbX Qab Qau Qfq Qa7 Qbb.
Import Ast HostMemory.
Import Qgi.
Import QbZ4 QbsG Qbvf Qbvd QbZ3 Qbl7 QbYL QbiB QbiD QdU QT QaF QaN QQ QbF QJ Qab QN SiteTracker.
Import QcLA Qah QG.
Import panSem.
Import QgG QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW.
Import QhE Qau Qah Qet QaF QbO QbF QG.
Import BBCopy QaI.
Import Qat QT Qao QQ QJ Qab QN.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO QJ QN Qau QG Qab QfJ.
Import alignment.
Import SourceSemantics.
Import Qao QbO Qji QW0 QT1 QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI QaF Qab QgA QfJ QmF QgG Qa3 Qb9 Qbr Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qah QQ QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import BBPc QT1 QW0.
Import Qer QbTC QuE QgA Q50 QD7 Qd0E.
Import QgG QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW.
Import QhE Qau Qah Qet QaF QbO QbF QG.
Import BBCopy QaI.
Import Qat QT Qao QQ QJ Qab QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO QJ QN Qau QG Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QaF Qao Qah QQ QbO Qji QJ QN QG QW0 QT1 QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import SourceSemantics.
Import Qa5 Qjv QkI QaF Qab QgA QfJ QmF QgG Qa3 Qb9 Qbr Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qah QQ QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import BBPc Q50 QuE Qb9 QT1 QW0.
Import Qer.
Import Qww QpX Qa3.
Import QZQ QbIP Qab SiteTracker.
Import QgG Qat QT Qet QbO QbF.
Import QDr FirstDirectRows Qy7.
Import BBCopy QcM Qsd QcJr QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qah QT1 QcNk QcNa QcJq QcK8 QcJn Qbr QaR QQ QaI QaA QJ QN Q15 QG Qap QoW.
Import QTt QcPU QcPj.
Import HostMemory.
Import QgG QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA Qb9 QjP Qap QoW.
Import QhE Qau Qah Qet QaF QbO QbF QG.
Import BBCopy QaI.
Import Qat QT Qao QQ QJ Qab QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO QJ QN Qau QG Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QaF Qao Qah QQ QbO Qji QJ QN QG QW0 QT1 QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import SourceSemantics.
Import Qa5 Qjv QkI QaF Qab QgA QfJ QmF QgG Qa3 Qb9 Qbr Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import Qah QQ QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import BBPc Q50 QuE Qb9 QT1 QW0.
Import QcYn QFG QD7 QH6 QH0 Qap QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdUO Qsk QdUP QdUQ QD7 Qco0 Qco1 QdZl QdUR.
Theorem YlEV input ctxt s0 k cut(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVa start cut ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<clock y ->YbX start x ->Yli x ->YeY x n ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->List.In(w2n b) [93] ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> (exists m,YeY y m/\m+100<=n) \/QdUG.cold y.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YLR start x(proj1 M)At)as(head&Top&Past).
refine(Yl5X input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(Ysw(dec_clock x)b \/Ysj(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Case':Ysw en b \/Ysj en b)by exact Short.
destruct(YgDn en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjU0 en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
destruct Light as(_&_&_&Tr&_).
refine(QdZl.range_transient_drop input ctxt s0 k(cut+1)D Tr head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End QdZm.
Module QdZn.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qaw Qe7 QfA Qwh Qzn Qxd.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 Qam Qah QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qfg QcU QoW Qsd QzS QN QFG QF7 QH0 QIK Qhh QaI Qap QaA.
Import QJ QbU FrameIterationWork Qcn.
Import QIQ QaR Qy7 Qgr Qwv Qcj QuZ Qp3 QFE Qas Qa3 QG8 QIE QKb Qdu Qc6 QcL QJ1 QLh QtY Qsk Qtw.
Import Qsk Qtw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qn9 QdUG QdUH QdUI QVO QdUJ QdUL QdUM QdUR QdUS QOv QdZg QdZi QdZm.
Definition five_split root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Theorem priced_rounds input ctxt s0 k rate cheap dear:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVq(set_clock(k+3)s0)1 ->YUF QG.entry_call start ->five_split QG.entry_call start rate cheap ->read_split QG.entry_call start rate(dear*5) ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->YLQ QG.entry_call start rate(dear*32) -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbE s t j ->j+rate*room t<=dear*32+rate*room s) ->QdZg.ledger_rounds QG.entry_call start YXP cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YEp s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y70 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y7Z).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YKM;[exact Run|discriminate]).
assert(On:Yan Yaq x=true)by(apply YLF;[exact Act|lia]).
assert(On':Yan Yaq y=true)by(apply YLF;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(Y56 3 _ _ _ _ At)).
destruct(YLR _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjVr _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YI7 s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YI7 y t i eq_refl eq_refl)).
destruct(YaD YF YR(dec_clock x))as(j2&W2).
destruct(classic(YbE(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkgI input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YvY x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YFV _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkfS 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbE(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkgJ 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YC6 _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Ygn s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y7 x).
{ destruct Drops as(_&U&P&_).
exact(Yma(set_clock(k+3)s0)x Yb7(1+1)Mu(Qaw.Yab _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YF3;exact Pc|].
rewrite Dx;change(Ybg(YaX(more 3(dec_clock s)))pc)with(more 3(Ybg(YaX(dec_clock s))pc));rewrite YF3;exact Fetch. }
pose proof(YkgF input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',YXP t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YFV _ _ _ Pm(Back _(Ygx _ x y l Bank Stay Fx)))|lia].
- pose proof(YvY x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFV _ _ _(YiA 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',YXP t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32/\exists n',YeY t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32/\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[| |contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgI(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgI(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlET input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlEV input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YiA 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yl5b input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YiA 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Yl5W(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yoj in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _ Pm3(Back _(Ygx _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiA 3 t m3 Pm3)]|lia]]].
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiA 3 t m3 Pm3)]|lia]]].
+pose proof(YvY x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiA 3 t m3 Pm3)]|lia]]].
+apply Cheap.
assert(Poor':YLM(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ysb x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+pose proof(YvY x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End QdZn.
Module QdZo.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX QpF QdW Qf5 QcL.
Import words.
Import QGX QJl QcN QcO QtG QdNj Quh Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import QGD.
Import Qq0 QHt.
Local Opaque grow YiY Yb8 known Yff.
Import QNz.
Lemma leaf_given {F} root(start:state 64 F):Ya9 root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ya9 root start)trie_given).
{ constructor;[refine(Yeq _ _ "trie_lookup" _ _ _(YdP _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Y6D root start trie_given(YFW trie_given)(strlit "ws_account_leaf") (YPo root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ya9 root start)extras ->Ycq lean_rate root start(strlit "ws_get_account_optional",([top],fast_price)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yi1 root start fast_extras(fast_rows root start)) (YjR root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import QdZf QdZn.
Theorem quick_given quick_price(checked:Yei(YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)quick_price=true):YjJ Yfe ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybn _ _ _(Yae _ _ G(Yae _ _ Ywz QdZQ.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya9 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(QdUh.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YkkP YR s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges quick_price Gm _(YeG _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ynw;[exact(Yi1 _ _ _ Gm)|apply YjR|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdZo.
Module QdZp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qxj Qa0N Qa0K QU QzG Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qom QU QT QN.
Import QaM QaB QzG QQ Qa0O Qa0N Qxj Qa0F QcY Qaj Qbu Qap QaA QbY Qbe Qa0K.
Import QrT Qa0H Qa0P Qa0Q Qa0R QeQ Qmz Qb5.
Import list.
Import QdW QhL QsF QdIn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition walk_rank base limit pos(ends:list(word 64)):=47+624*Ykt(w2n base) (Ymb base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Ys4 s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YrC pos ->Ymb base pos<x ->x<=limit ->1+Ykt(w2n base)x limit<=Ykt(w2n base) (Ymb base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkNV base(pos-base)%w B)as S0;fold(Ymb base pos)in S0.
pose proof(YkNU(w2n base) (Ymb base pos) (Ymb base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(Y2t(w2n base)x limit(Ymb base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ys4 s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya77,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya79 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Ys4;subst t.
assert(Hfloor:Ya7A s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ys4 s base limit pos finish top floor ends ->pos=finish ->evaluate(Ya7E,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3s _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Ys4;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Ys4 s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YYc h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YDM(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8d,s)=(None,t) ->exists pos' finish' top' floor' ends',Ys4 t base limit pos' finish' top' floor' ends' /\ Ymb base pos<Ymb base pos' /\ Ymb base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5d _ _ _ _ _ _ _ stack)as U.
destruct(Ya5f _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5c _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8d)in E;cbn[Ya8d evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y6R,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMc _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YDM in fit;split;[lia|split;lia]].
unfold Ys4,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y6R,s)=(None,t))in E.
destruct(Ya8c s t base limit pos finish top floor ends _ _ M ltac:(unfold Ys4;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YDM in fit;destruct tagged as[T|T];[contradiction|];split;[lia|split;lia].
Qed.
Lemma header_reads {F} (s u:state 64 F) (p len:word 64)pc ls sh ls' v:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->ls'=ls ->evaluate(pc,set_locals ls' (dec_clock s))=(Some(panSem.Return v),u) ->YrC p.
Proof.
intros M L ->E;unfold lookup_code in L;rewrite header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
destruct(YaD YF(Yh guestFn_rlp_item_header) (set_locals(FEMPTY|++ZIP(map fst[(strlit "p",One);(strlit "len",One)],[ValWord p;ValWord len])) (dec_clock s)))as[k K].
destruct(header_ok F _ _ _ header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun _ _ _=>YrC p)M(YEC F _)eq_refl eq_refl(conj(fun _ _=>I) (fun _ _ _ _ _ _ B _ _=>B))_ _ k E ltac:(discriminate)K)as(w&_&B);exact B.
Qed.
Theorem consume_walks {F} (s t:state 64 F)base limit pos finish top floor ends:mapped s ->Ys4 s base limit pos finish top floor ends ->evaluate(Ya8s,s)=(None,t) ->exists n,n+577<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E;rewrite Ya8v in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8S _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
assert(Read:YrC pos)by exact(header_reads s z pos(finish-pos)%w _ _ _ _ _ M Look eq_refl B).
pose proof(Ya8r _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YYc h len flag) (set_locals(locals s)z))in*.
destruct(YdV _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8t local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(YdV _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8u local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Ys4 s3 base limit pos finish top floor ends).
{ unfold Ys4,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya7A in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split;[pose proof(read_moves base pos limit _ Read Moves Room);unfold walk_rank;lia|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7H;[repeat split;discriminate|]);exact post.
Qed.
Import QaR.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(YaD charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(YaD charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdZW.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Ys4 s base limit pos pos top floor ends ->evaluate(snd YoV,s)=(r,t) ->r<>Some TimeOut ->source_work YF(snd YoV)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8y,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8y,YaW in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Ya7E,s)=(r,t))in Run.
change(YiW 4(work_layer YF(source_work YF)Ya7E s)=Some k)in W.
rewrite<-YaW in W.
destruct(YaD YF Ya7E s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Ydr((fun _=>None))Ya7E=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(YeF(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb9 F YF(snd YoV)573 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst YoV) (snd YoV),s)=(r,t) ->r<>Some TimeOut ->source_work YF(While(fst YoV) (snd YoV))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YF(fst YoV) (snd YoV) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YF(While(fst YoV) (snd YoV)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya91 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YrC pos))as[In|Bad].
+assert(L:Ymb base pos<Ymb base finish).
{ assert(N:Ymb base pos<>Ymb base finish).
{ unfold Ymb;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5d _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8x(snd YoV)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Ys4(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8y,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*destruct(consume_walks cur u base limit pos finish top floor ends Mc Rd B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(47+624*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb9 F YF(snd YoV)573 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybr s(Yh guestFn__rlp_validate_items_body) (walk_cost 573(Ykt(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9S in E,W.
unfold walk_cost;set(size:=Ykt(w2n p0)0(w2n len0)).
replace(17+(47+624*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(47+624*size))))))by(change(2+(2+(4+(2+(7+(47+624*size)))))=17+(47+624*size));lia).
eapply YpU;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(YpU _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(YpU _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YBi _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(YpU _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=Ymb base(base+len)%w).
assert(off:Ymb base base=0)by(unfold Ymb;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Ys4,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaW in Work;cbn[work_layer]in Work.
set(loop:=While(fst YoV) (snd YoV))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaD YF loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=47+624*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,Ymb;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaW in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(47+624*size)) ||change(1+(q+2)<=7+(47+624*size));nia.
Qed.
End QdZp.
Module QdZq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QdW QhL.
Import Qmb Qxj QsX Qq5 QbQ Qbe Qmz QsF QdIo QdIn.
Import IRBackCapDecoderItems(YkNe).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZV QdZp.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb5.Ybr F).
Definition validate_steps size:N:=144+624*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybr s(Yh guestFn_rlp_validate_items) (validate_steps(Ykt(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ykt(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybr s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YF(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YF c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YeF(YaN Y8t)YaKl(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGP p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(YeF(YaN Y8t)YaKl(YaKk(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YeF(YaN Y8t)YaKl _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YF in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykt(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhrx.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEC|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=624.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykt(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ykt(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YrC p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*Ykt(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YDM _ ?h ?b,In:YrC _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlEN p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YDM _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YrC _,Fit:YDM _ ?h ?b|- _=>pose proof(YkNV p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(Y2t(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ykt(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=Ykt(w2n p)0(w2n len) ->k<=count_steps(Ykt(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=Ykt(w2n p)0(w2n o) /\a<=20+count_rate*Ykt(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YrC(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ykt(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ Ykt(w2n p)0(w2n o)+1<=Ykt(w2n p)0(w2n o+w2n t) /\ Ykt(w2n p)0(w2n o)+Ykt(w2n(p+o)%w)0(w2n t)<=Ykt(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ykd len);pose proof(Ykd p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNV p o B);pose proof(YkNe p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNU(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(Y2t(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhvL c(n2w 1))as S1;rewrite Y1y in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye0(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(Y2t(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YrC _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(Y2t(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkNe p o(w2n(len-o)%w))as R;pose proof(Ykd p);pose proof(Ykd len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNU(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdZq.
Module QdZr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ Qbe QsF QdIn QdZV QdZq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiC9:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfq room_cost).
Proof.
apply(YuY F _ _ _ _ _ alloc_lookup);pose proof YiC9 as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWg 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfq room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yhb.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykt(w2n p)0(w2n len)) ->k<=count_steps Yhb.
Proof. pose proof(YkNT(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Theorem item_price:@Yb9 F YF(Yh guestFn_rlp_item)item_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb9 F YF(Yh guestFn_rlp_list_count) (count_steps Yhb).
Proof.
refine(YqD F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yhb in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye0(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydp F(YaN decode_table).
Proof.
apply set_price;[exact(YWg 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Ydr(YaN decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb9 F YF(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Ydr _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YeF _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yhb,item_cost,decode_cost).
End QdZr.
Module QdZs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ QsF QdIn QdZV QdZq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=440.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiC9:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfq room_cost).
Proof.
apply(YuY F _ _ _ _ _ alloc_lookup);pose proof YiC9 as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWg 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfq room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yhb.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykt(w2n p)0(w2n len)) ->k<=count_steps Yhb.
Proof. pose proof(YkNT(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Theorem item_price:@Yb9 F YF(Yh guestFn_rlp_item)item_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps Yhb+540*Yhb.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps Yhb+540*w2n i.
Theorem slices_price:@Yb9 F YF(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=Ykt _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yhb)by(eapply N.le_trans;[exact Sz|apply YkNT;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(Ye0(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YXE;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QdZs.
Module QdZt.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbQ Qa5Y Qv2 Qa3J Qa5Z Qa5X Qbe Qas QT QN QQ Qap QfC Qa0X Qbu QJ QdIq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QoO QdZV QdZq QdIn QsF.
Definition quick_read:=QdIq.capped_prices|+ (strlit "rlp_item",QdZs.item_cost) |+ (strlit "rlp_list_count",count_steps Yhb) |+ (strlit "rlp_list_to_slices",QdZs.slices_cost) |+ (strlit "rlp_decode_fully",QdZr.decode_cost).
Definition capped_prices:=List.fold_left YkNf YkNg quick_read.
Lemma capped_prices_sound F:@Ydp F(YaN capped_prices).
Proof.
unfold capped_prices;apply YkNi;unfold quick_read.
refine(YlN _ _ _ _ _ _ _ _(QdZr.decode_price F)).
refine(YlN _ _ _ _ _ _ _ _(QdZs.slices_price F)).
refine(YlN _ _ _ _ _ _ _ _(QdZr.count_price F)).
refine(YlN _ _ _ _ _ _(QdIq.capped_prices_sound F)_(QdZs.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Ydr(YaN capped_prices) (snd Yis)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Ydr(YaN capped_prices) (snd Yis)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yasa(YaN capped_prices) (Y1Y(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yasa(YaN capped_prices) (Y1Y(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaN decoder_from_row Y1Y decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y1M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y79 F(strlit "_decode_witness_node") (Y1Y(decoder_from_row decoder_row))).
{ apply(YasZ _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasX F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(YafD _ _ _(capped_prices_sound F) (YafL _ _ _(capped_prices_sound F)Node)Yaf5 _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->Yb0 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdZt.
Module QdZu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import QfC Qbu Qap Qbe QbQ QcL Qc6.
Import panProps.
Import QbY QdIq QdKf QdZt.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some Ykdv.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaN capped_prices)leaf_body.
Definition leaf_cost:N:=Eval vm_compute in match leaf_calculation with Some n=>n|None=>0 end.
Print leaf_cost.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=Ykdk) ->@Yb9 F YF p 150.
Proof.
intros D.
assert(Q:exists n,Ydr(YaN capped_prices)p=Some n/\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n&Q&Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(YeF _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Yb9 F YF leaf_body leaf_cost.
Proof.
refine(YBz _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply Ykdw with(p:=nonce_step);[exact Ykdt|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply Ykdw with(p:=Ykdk);[exact Ykdu|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End QdZu.
Module QdZv.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Open Scope N_scope.
Import Qyh QJ QBV.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QdW Qf5 QcL.
Import words.
Import QGX QJl Qta Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 QHt.
Local Opaque grow YiY Yb8 known Yff.
Import QNz QdZo.
Import ListNotations.
Definition better:=(strlit "decode_account_from_leaf",QdZu.leaf_cost)::List.app YlO[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",QdZU.leaf_steps)].
Definition better_fee:=Eval vm_compute in match grow lean_rate(known(Yb8 better)sharp_rows)Yfb 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Print better_fee.
Lemma better_ok:grow lean_rate(known(Yb8 better)sharp_rows)Yfb 100%nat[] (Yh guestFn_ws_get_account_optional)=Some better_fee.
Proof. vm_cast_no_check(eq_refl(Some better_fee)). Qed.
Lemma better_entry {F} root(start:state 64 F):List.Forall(Ya9 root start)extras ->Ycq lean_rate root start(strlit "ws_get_account_optional",([top],better_fee)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
assert(B:List.Forall(Ya9 root start)better).
{ unfold extras in G;apply List.Forall_app in G as[M0 E0].
unfold better;constructor.
{ refine(Yeq _ _ "decode_account_from_leaf" _ _ _(YdP _ _ _ _(QdZu.account_price(F:=F))));vm_compute;reflexivity. }
apply List.Forall_app;split;[exact M0|].
constructor;[exact(List.Forall_inv E0)|]. constructor;[|constructor].
refine(Yeq root start "ws_account_leaf" _ QdZU.leaf_steps _(YdP _ _ _ _(QdZU.YlEM F)));vm_compute;reflexivity. }
exact(grow_ok lean_rate _ _ root start(Yi1 root start better B) (YjR root start)100%nat _[]_ s better_ok R M H(knows_none F s)).
Qed.
End QdZv.
Module QdZw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QiW Qasb QJ QY.
Import finite_map alist.
Import Ast.
Import QN QT QJ Qaf Qav.
Import asm.
Import QfA QiW QaX Qab Qav QN QT Qaf QJ QY QG.
Import Base.
Import panSem panProps.
Import Qeg QT.
Import Qkb QfA Q56 QayQ Qaf Qab QN QG QaV QiW QayA QUH QY QJ Qav QeP QdId QdIg.
Import List.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YlEW(p:prog 64):bool:=match p with|Dec k _ _(Seq _(Seq _(Seq _ _)))=>bool_decide(k=strlit "kb") |DecCall k _ f _(Dec _ _ _(DecCall _ _ g _ _))=>(bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(g=strlit "htab_get"))%bool|DecCall k _ f(Var Global g::_)(Seq _(Dec _ _ _ _))=>(bool_decide(k=strlit "m") &&bool_decide(f=strlit "htab_get") &&bool_decide(g=strlit "bal_accounts"))%bool|_=>false end.
Definition YAX:=[Yh guestFn_idx_start_storage;Yh guestFn_add_storage_write;Yh guestFn_remove_storage_write].
Definition YlEX:=List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";
"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";
"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx";
"idx_start_storage";"add_storage_write";"remove_storage_write"].
Definition quiet f:=negb(List.existsb(fun k=>bool_decide(f=k))YlEX).
Definition YlEY(mark:prog 64->bool)closure(p:prog 64):bool:=match p with Dec _ _ _ b=>excludes_site mark closure b|DecCall _ _ f _ b=>(closure f&&excludes_site mark closure b)%bool|_=>false end.
Definition item_mark(p:prog 64):bool:=match p with DecCall _ _ _ _(Seq(If _(DecCall _ _ g _ _)_)_)=>bool_decide(g=strlit "idx_start_storage")|_=>false end.
Definition nothing(f:mlstring):=false.
Example entry_marks: (forallb(YaG YlEW quiet)(functions guestAst)=true/\forallb(YlEY YlEW quiet)YAX=true) /\ (item_mark Yh0=true/\YlEY item_mark YSd Yh0=true/\forallb(YaG item_mark YSd)(functions guestAst)=true/\ forallb(YaG item_mark nothing)(functions guestAst)=true) /\ (checked_frame_control YeMM(YuC YeLR)YbH=true/\checked_frame_control item_mark nothing Ygz=true/\ forallb(fun q=>(YlEW q&&negb(checked_frame_control YeMM(YuC YeLR)q) &&negb(checked_frame_control item_mark nothing q))%bool)YAX=true/\ checked_frame_control(fun _=>false)YeLS Yh0=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example scan_items:YeI item_mark Ygz=[Yh0;Yh0].
Proof. vm_compute;reflexivity. Qed.
  Lemma YlEZ {F}mark closure p(s:state 64 F)q u:forallb(YaG mark closure)(functions guestAst)=true ->code s=Yi ->YlEY mark closure p=true ->child_run p s q u ->excludes_site mark closure q=true.
Proof.
intros T C In Step;destruct p;try discriminate In;cbn[YlEY]in In;inversion Step;subst;try exact In.
all:apply andb_true_iff in In as(Cf&Cb);try exact Cb.
all:eapply YeL;[exact T|exact C|eassumption|exact Cf].
Qed.
  Section Routed.
Context {F:Type}(mark bad:prog 64->bool)(allow closure:mlstring->bool)(root:prog 64)(start:state 64 F).
Hypothesis Table:forallb(YaG bad closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Lemma routed target s:checked_frame_control mark allow root=true ->reached root start target s ->bad target=true ->checked_frame_control mark allow target=false ->exists p u,mark p=true/\reached root start p u/\reached p u target s.
Proof.
intros Checked Reach Bad Out.
assert(Path:(exists p u,mark p=true/\reached root start p u/\reached p u target s) \/excludes_site bad closure target=true \/checked_frame_control mark allow target=true).
{ clear Bad Out;induction Reach as[|p x q y Visit IH Step];[right;right;exact Checked|].
pose proof(YJ _ _ Code _ _ Visit)as C.
destruct IH as[(m&u&Mk&Rm&In)|[Closed|Check]];[left;exists m,u;split;[exact Mk|split;[exact Rm|exact(reached_child _ _ _ _ _ _ In Step)]]|right;left;exact(YBS _ _ Table _ _ _ _ C Step Closed)|].
destruct(mark p)eqn:Mk;[left;exists p,x;split;[exact Mk|split;[exact Visit|exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)]]|].
right;destruct Step;cbn[checked_frame_control]in Check;rewrite Mk in Check;repeat rewrite andb_true_iff in Check.
all:try solve[right;tauto].
all:try solve[right;destruct(negb _);tauto].
all:try solve[right;cbn[checked_frame_control];rewrite Mk;exact Check].
all:try solve[left;eapply YeL;[exact Table|exact C|eassumption|apply Subs;first[tauto|destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check]]].
all:destruct dst as[[kind k]|];try destruct kind;discriminate Check. }
destruct Path as[X|[Ex|Ck]];[exact X| |congruence].
pose proof(YaS _ _ Table target s target s(YJ _ _ Code _ _ Reach)Ex(reached_root _ _));congruence.
Qed.
End Routed.
  Section Entered.
Context {F:Type}(lower:N)(bad:prog 64->bool)(allow closure:mlstring->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Table:forallb(YaG bad closure)(functions guestAst)=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:YkN8 lower root start P allow.
Hypothesis Bodies:forall f(s:state 64 F)args b ls rt,code s=Yi ->allow f=true ->QJ.entry_call s f args b ls rt ->excludes_site bad closure b=true \/YlEY bad closure b=true.
Lemma YlEa target s:checked_frame_control(fun _=>false)allow root=true ->P(Yl start) ->reached root start target s ->bad target=true ->checked_frame_control(fun _=>false)allow target=false ->lower<=clock s ->P(Yl s).
Proof.
intros Checked Initial Reach Bad Out.
pose proof(checked_timed_frame lower root start P Code(fun _=>false)allow Calls ltac:(intros p X;discriminate X))as Normal.
assert(Path:excludes_site bad closure target=true \/(YlEY bad closure target=true/\(lower<=clock s ->P(Yl s))) \/(checked_frame_control(fun _=>false)allow target=true/\(lower<=clock s ->P(Yl s)))).
{ clear Bad Out;induction Reach as[|p x q y Visit IH Step];[right;right;auto|].
pose proof(YJ _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[(In&_)|(Check&Bound)]];[left;exact(YBS _ _ Table _ _ _ _ C Step Closed)|left;exact(YlEZ _ _ _ _ _ _ Table C In Step)|].
assert(Enter:forall f args ls rt,allow f=true ->QJ.entry_call x f args q ls rt ->y=set_locals ls(dec_clock x) ->excludes_site bad closure q=true \/(YlEY bad closure q=true/\(lower<=clock y ->P(Yl y)))).
{ intros f args ls rt Al En ->;destruct(Bodies f x args q ls rt C Al En)as[E|E];[left;exact E|right;split;[exact E|]].
intro Cut;exact(Bound(N.le_trans _ _ _ Cut(YkNA _ _))). }
destruct Step;cbn[checked_frame_control]in Check;repeat rewrite andb_true_iff in Check.
- right;right;split;assumption.
- right;right;tauto.
- right;right;split;[tauto|]. intro Cut;eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Cut|apply Bound;pose proof(evaluate_clock _ _ _ _ H);lia].
- destruct(negb _);right;right;tauto.
- assert(Al:allow f=true)by(destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check).
destruct(Enter _ _ _ _ Al ltac:(eassumption)eq_refl)as[E|E];auto.
- destruct(Enter _ _ _ _(proj1 Check)ltac:(eassumption)eq_refl)as[E|E];auto.
- right;right;split;[assumption|]. intro Cut;exact(Bound(N.le_trans _ _ _ Cut(YkN9 _))).
- right;right;split;[exact Check|]. intro Cut.
eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Cut|exact(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H2)(YkN9 _))))].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;right;split;[tauto|]. intro Cut. pose proof H as Entry;destruct H as(vs&Args&Look&Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Cut(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H0)(YkNA _ _))))). }
intro Cut;destruct Path as[Ex|[(_&Safe)|(Ck&_)]];[|exact(Safe Cut)|congruence].
pose proof(YaS _ _ Table target s target s(YJ _ _ Code _ _ Reach)Ex(reached_root _ _));congruence.
Qed.
End Entered.
Lemma YlEb f:YeLS f=true ->List.In f(YeLR++YeLQ).
Proof.
unfold YeLS,YuC;intro H;apply List.in_or_app;apply orb_true_iff in H as[H|H];[left|right];apply existsb_exists in H as(n&In&E);apply bool_decide_spec in E;subst;exact In.
Qed.
Lemma YlEc {F}f(s:state 64 F)args b ls rt:code s=Yi ->YeLS f=true ->QJ.entry_call s f args b ls rt ->excludes_site YlEW quiet b=true \/YlEY YlEW quiet b=true.
Proof.
intros C Al(vs&_&L&_);apply YlEb in Al;unfold lookup_code in L;rewrite C in L.
assert(T:forallb(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>(excludes_site YlEW quiet b||YlEY YlEW quiet b)%bool|None=>true end)(YeLR++YeLQ)=true)by(vm_compute;reflexivity).
pose proof(proj1(List.forallb_forall _ _)T f Al)as X;cbv beta in X.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
apply orb_true_iff in X;exact X.
Qed.
  Lemma YlEd {F}(s x:state 64 F)p:code s=Yi ->reached Ygz s p x ->item_mark p=true ->p=Yh0.
Proof.
intros C R Mk;pose proof(Yc3 item_mark Ygz s x p C R Mk)as In;rewrite scan_items in In.
destruct In as[<-|[<-|[]]];reflexivity.
Qed.
Lemma YlEe {F}lower(s x:state 64 F)P:code s=Yi ->timed_frame lower Ygz s P Yh0 ->P(Yl s) ->reached Ygz s Yh0 x ->lower<=clock x ->P(Yl x).
Proof.
intros C Body Start At Cut;destruct entry_marks as(_& (Mk&In&T&_) & (_&Ck&_)).
refine(YkNB lower item_mark nothing YSd Ygz s P T _ C _ _ _ Yh0 x Ck Start At Mk Cut).
- intros f Bad;discriminate Bad.
- intros f vs p ls rt Bad;discriminate Bad.
- intros p Mp y t r Ay;pose proof(YlEd s y p C Ay Mp);subst p;exact(Body y t r Ay).
- intros p y q u Mp Ay Step;pose proof(YlEd s y p C Ay Mp);subst p.
exact(YlEZ _ _ _ _ _ _ T(YJ _ _ C _ _ Ay)In Step).
Qed.
Lemma YlEf q:List.In q YAX ->YlEW q=true/\checked_frame_control YeMM(YuC YeLR)q=false/\ checked_frame_control item_mark nothing q=false/\checked_frame_control(fun _=>false)YeLS q=false.
Proof.
assert(T:forallb(fun q=>(YlEW q&&negb(checked_frame_control YeMM(YuC YeLR)q) &&negb(checked_frame_control item_mark nothing q) &&negb(checked_frame_control(fun _=>false)YeLS q))%bool)YAX=true)by(vm_compute;reflexivity).
intro In;pose proof(proj1(List.forallb_forall _ _)T q In)as X;cbv beta in X;rewrite !andb_true_iff,!negb_true_iff in X;tauto.
Qed.
Lemma YlEg f:YuC YeLR f=true ->quiet f=true.
Proof.
intro H;apply existsb_exists in H as(n&In&E);apply bool_decide_spec in E;subst;cbn[YeLR List.In]in In.
destruct In as[<-|[<-|[]]];vm_compute;reflexivity.
Qed.
Theorem YlEh {F}lower(initial s:state 64 F)P:code initial=Yi ->reached QG.entry_call initial YbH s -> (forall inner,reached YbH s Ygz inner ->P(Yl inner) ->forall x,reached Ygz inner Yh0 x ->P(Yl x) ->YkN8 lower Yh0 x P(YuC YeLQ)) ->P(Yl s) ->forall q y,List.In q YAX ->reached YbH s q y ->lower<=clock y ->P(Yl y).
Proof.
intros Code Root Writes Start q y Q At Cut;pose proof(YJ _ _ Code _ _ Root)as C.
destruct(YlEf q Q)as(Bad&O1&O2&O3).
destruct entry_marks as((T&_) &_& (K1&K2&_&K3)).
destruct(routed YeMM YlEW _ quiet YbH s T YlEg C q y K1 At Bad O1)as(m&inner&Mm&Ai&In).
pose proof(YeMU initial inner m Code(reached_trans _ _ _ _ _ _ Root Ai)Mm);subst m.
pose proof(YJ _ _ C _ _ Ai)as Ci.
destruct(routed item_mark YlEW nothing quiet Ygz inner T ltac:(intros f X;discriminate X)Ci q y K2 In Bad O2)as(m&x&Mm' &Ax&Iy).
pose proof(YlEd inner x m Ci Ax Mm');subst m.
pose proof(QaJ.Yay _ _ _ _ Iy)as L1.
pose proof(QaJ.Yay _ _ _ _ Ax)as L2.
assert(Pi:P(Yl inner)).
{ refine(YkNK lower initial s P Code Root _ Start inner Ai ltac:(lia)).
intros i Ri Pi;exact(YkNJ lower i P(YJ _ _ C _ _ Ri)(Writes i Ri Pi)). }
assert(Px:P(Yl x)).
{ refine(YlEe lower inner x P Ci _ Pi Ax ltac:(lia)).
intros z t r Rz Run Good Cz Pz.
refine(checked_timed_frame lower Yh0 z P(YJ _ _ Ci _ _ Rz)(fun _=>false)YeLS(YkNH lower Yh0 z P(YJ _ _ Ci _ _ Rz)(Writes inner Ai Pi z Rz Pz))_ Yh0 K3 z t r(reached_root _ _)Run Good Cz Pz).
intros p X;discriminate X. }
pose proof(YJ _ _ Ci _ _ Ax)as Cx.
exact(YlEa lower YlEW YeLS quiet Yh0 x P T Cx(YkNH lower Yh0 x P Cx(Writes inner Ai Pi x Ax Px))YlEc q y K3 Px Iy Bad O3 Cut).
Qed.
Print Assumptions YlEh.
End QdZw.
Module QdZx.
Import QCP.
  Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaC QUd QGF Qc9R Qbk QbW Qew Qc4c Qat Qkb QayA QCr QfA QZ QT Qag Qb7Z QU Qaw QbS Qan Qaa QJv Qah QgN QgI QAg Qb6Y QI0 Qc4n Qc4d Qc4o Qbou Qbow Qc4p QzB QboW QQ Qno Qbh Qc59 Qai QdZ QbC Qaf QJ Qab Qcv Qg2 Qk3 QpU Qas3 QayV QY QaL QN Qar Qau QG QB6 Qay QwL Qc4v QayB QayP Qlr QzN Qbov QayG Qc4q Qbpz Qc4s Qvp Qtr QwX QiW Qc9V Qc5C QtL Quu Qae Qcy QUC Qd33.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Import Qd34 QdId QdZw.
  Definition YlEi {F}(y:state 64 F):Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X,YkK y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\YjC y bs tx buf arr/\ FLOOKUP(globals y)Ybt=Some(ValWord buf) /\w2n buf+64<=dimword 64.
Theorem site_cut_tail_at_items {F}(lower:N)(cut:word 64)(initial scan baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\Carry X u) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycd X u v ->Tables X u ->Tables X v ->Ydf u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yaf true)=FLOOKUP(globals u)(Yaf true) ->YjjI cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbH scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yfd owns lo bs arr buf a) -> (forall inner x s X key slot,reached YbH scan Ygz inner ->Inv inner ->reached Ygz inner Yh0 x ->Inv x ->reached Yh0 x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Ydf s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Yca 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbH scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnD s tx a) ->Inv t) ->forall q inner,List.In q YAX ->reached YbH scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index q0 y Q0 Ay Cy.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y5o u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(YxT u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnJ u v msg E Sep).
- exact(conj(Yu2 baseline u v tx wanted Obs(YE0 u v tx wanted E))(YEv scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Writes:forall inner,reached YbH scan Ygz inner ->Inv(Yl inner) ->forall x,reached Ygz inner Yh0 x ->Inv(Yl x) ->YkN8 lower Yh0 x Inv(YuC YeLQ)).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh2O initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Cu Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold YuC,YeLQ in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh2N scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Cu Live).
intros a Arg;unfold lookup_code in Look;destruct QayP.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhSk initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct QayB.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeMe initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhSl initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhSi s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer/\Yiz s outer key)by(exists outer;auto).
destruct(YhSg initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc4n.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YjjI cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YjjJ cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhai initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(reached_trans _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yu2 baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJr scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhSh initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc4o.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yap _ _ Checked(_,s)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YjjI cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YjjJ cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhaj initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yu2 baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YJr scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl y)y(eq_sym(Id y))).
exact(YlEh lower initial scan Inv(proj1 M)Root Writes(Frames scan _(Id scan)AtStart)q0 y Q0 Ay Cy).
Qed.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Theorem site_cut_stable_tail(lower:N)(cut:word 64)(initial scan baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo hp outer sources(wlo:N)(watched:word 64->N->Prop):let Carry:=fun X u=>YhC u hp sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\YYu cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\Carry X u) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbH scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp outer sources ->88<=w2n(YD bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbH scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->YnD s tx a) ->Inv t) ->forall q inner,List.In q YAX ->reached YbH scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index.
refine(site_cut_tail_at_items lower cut initial scan baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo Carry _ _ M Base Root Start Order Selected _ Index).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YUH u v hp sources X E R)|split;[exact(YXO u v bs bo buf _ E P)|split;[exact(conj(Yhb2 scan u v bs tx sources E St)(YF2 scan u v bs tx Mark(YLC u v bs tx E)))|]]].
split;[intro Seed;exact(Yh3h u v msg E(Hdr Seed))|split;[exact(conj(YjjH cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload) (conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(YnZ u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YNM u v bs tx buf arr E Q)|split;[exact(YqI u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgH5 u v hp sources X R D B W)|split].
+refine(YhSW u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YF2 scan u v bs tx Mark _).
exact(YiQL u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhb1 scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh3k u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload) (conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhap u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhT8 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(YezL u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhT7 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YA in G.
rewrite(W _ _ y Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhSr initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
    Import Qcn9 QcnA QcnE QZ Qb7 QCP.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaC QUd QGF Qc9R Qbk QbW Qew Qc4c Qat Qkb QayA QCr QfA QZ QT Qag Qb7Z QU Qaw QbS Qan Qaa QJv Qah QgN QgI QAg Qb6Y QI0 Qc4n Qc4d Qc4o Qbou Qbow Qc4p QzB QboW QQ Qno Qbh Qc59 Qai QdZ QbC Qaf QJ Qab Qcv Qg2 Qk3 QpU Qas3 QayV QY QaL QN Qar Qau QG QB6 Qay QwL Qc4v QayB QayP Qlr QzN Qbov QayG Qc4q Qbpz Qc4s Qvp Qtr QwX QiW Qc9V Qc5C QtL Quu Qae Qcy QUC Qd33.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
  Theorem site_initialized_cut_tail(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\YYu cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in FLOOKUP(globals scan)Ybt=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) -> (forall s X,reached YbH scan(Yh guestFn_idx_start_storage)s ->lower<=clock(snd(evaluate(Yh guestFn_idx_start_storage,s))) ->Inv s ->Tables X s ->Ydf s bs tx buf arr msg owns X ->YYu cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Yg0 s t X)t ->Ydf t bs tx buf arr msg owns(Yg0 s t X) ->YhC t hp0 sources(Yg0 s t X) ->YYu cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg0 s t X)sources watched) ->forall q inner,List.In q YAX ->reached YbH scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(site_cut_stable_tail lower cut start scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo hp0 outer sources wlo watched M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _).
intros vs p ls rt Look s t v Here E Time Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybt=Some(ValWord buf))by(rewrite(proj2(Yaj _ _(proj1 builder_key_checks)YbH scan _ _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))ltac:(vm_compute;reflexivity)Here));exact Key).
pose proof(Sites s X Here(eq_ind_r(fun q=>lower<=clock(snd q)) (Time:lower<=clock(snd(Some(panSem.Return v),t)))E)Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(proj1(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybz;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh07 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YD bs/\len=Ydk(YD bs)arr).
set(extra:=fun b len=>(Ydd sources b len \/YRX bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaU s bs)(block_rows++[YaJ])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybj s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaC s hu r).
{ pose proof(proj2(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(YhR s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypj s hp bo bo bs r ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya8 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yj s bs 72=Word(Yq r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Ydk;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Ydk;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(YQK s hu ix Ready c w Sg)as Up;left;unfold Ydk;lia. }
destruct(Yiy2 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YvB s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgH6 s t hp0 sources X(Yg0 s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Ygzy t bs bo buf extra(Ydd sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh05 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YD bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YA,Ydk;lia. }
assert(WyT:forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->wlo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YA in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YA tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycd(YRX bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YWP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yg0 s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaU t bs)block_rows os0).
{ apply(Y6a s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh03);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybj t hpt r).
{ intros r I;apply(Yh04 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:YeZ t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Ytw t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya8 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj t bs 72=Word(Yq r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YF2 scan s t bs tx Mark _).
exact(Yiy3 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YvB s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:YqN scan t bs tx sources).
{ refine(Yhb0 scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbD scan msg ->Ymh t msg).
{ intro Seed.
refine(Yh11 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh3j s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcM bentry bs ->YcM t bs).
{ intro InitialIndex.
pose proof(Yiy7 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YvB s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Yg0 s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yu2 baseline s t tx wanted Obs Observed)(YJr scan s t _ _ tx Snap E Outer))).
Qed.
End QdZx.
Module QdZy.
Import Qau QCP.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaC QGF QbpN Qew Qat QCr QfA QT Qag QbS Qan QJv Qah QgN QgI QAg QzB QQ Qa9 Qno Qai Qaf QJ QY QN Qar QG QB6 QnX Qay QwL QayP Qvp Qtr QwX Qd2 Qd31 Qd34 Q6V.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import Qcn1 Qd34 Qd31 Qb0 Qb7 Qau QCP.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaC QGF QbpN Qew Qat QCr QfA QT Qag QbS Qan QJv Qah QgN QgI QAg QzB QQ Qa9 Qno Qai Qaf QJ QY QN Qar QG QB6 QnX Qay QwL QayP Qvp Qtr QwX Qd2 Qd31 Qd34 Q6V.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd34 QdZw QdZx.
Theorem site_storage_loop(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let wanted:=scan_words start pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\YYu cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW baseline u tx wanted/\Yj4 scan u tx in FLOOKUP(globals scan)Ybt=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->88<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YD bs) ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->YbD scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya5 start w) ->forall q inner,List.In q YAX ->reached YbH scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Space.
refine(site_initialized_cut_tail cut input ctxt s0 k sys scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _).
intros u X Hit Time Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as ToMid.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
destruct(YeMF start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)YbH scan _ _(YJ _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh13 start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(Yixq cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(YjjF cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End QdZy.
Module QdZz.
Import QVY QCP.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaC Qqb QUd QGF Qew Qat QCr QfA QT QbS Qan QJv QgN QgI QAg QzB Qa9 Qno Qai QJ Qab QGZ QB6 QH5 QaQ QN Qar QG Qay QwL Qvp Qtr QwX Qd2 QSQ QJo Qau QaT Qd2v Qd34 Q6V.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qqb Qb7 QVY QCP.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaC Qqb QUd QGF Qew Qat QCr QfA QT QbS Qan QJv QgN QgI QAg QzB Qa9 Qno Qai QJ Qab QGZ QB6 QH5 QaQ QN Qar QG Qay QwL Qvp Qtr QwX Qd2 QSQ QJo Qau QaT Qd2v Qd34 Q6V.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd34 QdZy QdZw QdZx.
Theorem site_storage_from_accounts input ctxt s0 k sys scan ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbH scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let cut:=YdB arr in let wanted:=scan_words start pl bo in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\(YqN scan u bs tx sources/\mark_step scan u bs tx) /\(YbD scan msg ->Ymh u msg) /\YYu cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcM bentry bs ->YcM u bs) /\(Yoo bentry bs bo arr tx buf wlo u/\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbG u msg) /\YmW scan u tx wanted/\Yj4 scan u tx in FLOOKUP(globals scan)Ybt=Some(ValWord buf) ->forall reserve X,YqM reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf scan bs tx buf arr msg owns X ->YhC scan hp0 sources X ->YZ scan bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n) -> (forall p k,Ydd sources p k ->w2n fence<=w2n p) ->Y2k cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources -> (YcM bentry bs ->YcM scan bs) ->Yoo bentry bs bo arr tx buf wlo scan -> (forall a,YA tx 72 a ->memory scan a=memory bentry a) ->YbG scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YhW scan tx hp0 outer sources ->Yal bs tx ->w2n(YD bs)+52<=w2n bo ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbD scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya5 start w) ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) -> (forall p k,watched p k ->X p k) -> (forall item,Yhy scan ws bs pl cut X item ->Yjj4 scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->forall q inner,List.In q YAX ->reached YbH scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Space Name Inc Context.
pose proof(YiQQ scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y2y scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yq ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(YimD scan bs tx msg fence first bo buf dir owns(Ydd sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhb3 scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:YbD scan msg ->Ymh scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh3i scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YYu cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLC scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YE0 scan scan tx wanted eq_refl)(YTi scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply Y9V;lia).
pose proof(site_storage_loop cut input ctxt s0 k sys scan scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources wlo watched D Sys Path U P Key Initial ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Space)as Done.
exact Done.
Qed.
End QdZz.
Module Qda0.
Import QLt Qtf QCe QyE Qar.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QhU Qag Qaf QY QIg.
Import QVS QXX.
Import Qns Qdr QE3 Qtf.
Import Qb7 QcR Qb0 Qqx QeG QRy QCv Quu QcA QbT QXE QQy QNn Qm9 QA8 QcC QkZ QWD QVE QBi QrH Qk3 QAj QyE QXq QzN Qa7 Qcy QLt Qlz QL9 QUD QCe QaC Qew Qat QfA QT QbS Qan QgI QAg Qa9 Qno Qai QJ Qab QGZ QaQ QN Qar QG Qay QwL Qvp Qtr QfD Qd2 QJo Qcv Qau QaT QU QYk Qbi QeY Q6V QUN QdV.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXg Qd2j Qd2w QcnT QcnS.
  Import Qd37 QdIf QdZz QdZw QdZx.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdI(YdB arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya5 start ws ->YbD b msg ->Yl b=Yl en ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->Yaz en ws item ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->96<=w2n stop-w2n packet ->Yoe tailfin en tx packet ->YCS item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,mid) ->reached Ybp b YbH mid ->let High:=YdI(YdB arr)item in Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YOS arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,YhW mid tx h0 outer sources/\ YZ mid bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n) /\ forall q y,List.In q YAX ->reached YbH mid q y ->lower<=clock y ->YlEi y.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNE input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Ydd sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybp b _ _(YJ _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yd6 mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(Yjif bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydd sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcF tailfin h0(Yq r) (Yav r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:YZ mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YH8 mid bs tx msg fence first owns Q Src _ _).
- exact(YixG mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yet mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdF mid dir(YnN Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Yxo mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YixF b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(Yixe b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcG start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Yks input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBU pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBU pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfd owns lo bs arr buf a).
{ intros a J;refine(Yixg bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)Ybp b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya5 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya8 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjjP mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply Yjic;lia. }
intros q y Q0 Ay Cy;destruct(Loop q y Q0 Ay Cy)as(((X1&Tb&_&_&_&_&_&_&_& ((Pr&_) &_)) &_) &_).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,(w2n stop-w2n packet),msg,fence,first,owns,X1.
split;[exact Tb|split;[exact Pr|split]].
- rewrite(proj2(Yaj _ _(proj1 builder_key_checks)YbH mid _ _(YJ _ _ CodeB _ _ Site)ltac:(vm_compute;reflexivity)Ay));exact KeyMid.
- pose proof(w2n_lt tx);lia.
Qed.
End Qda0.
Module Qda1.
Import Qcmb Qcb QaJ Qcmt Qciu Qcmc Qcms QZW Qlz Qcmu Qns Qmi Qbj Qak Qac QDb QTu QuS QIg QfD QUN Q9G Qfk Qaj QQ QOy QOk QMh QuX QcnT QcnU QMq Qsf QXg QLt Qtf Qaa Qar.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QVS QXX Qcx.
Import Qdr QE3.
Import Qb7 QcR Qqx QRy QCv QXE QQy QNn Qm9 QA8 QcC QkZ QWD QVE QBi QrH Qk3 QAj QbW QQf QXq Qa7.
Import QL9 QUD.
Import QaC Qew Qat QfA QbS Qan QgI QAg Qa9 Qai QaQ QG Qay Qvp Qd2 Qau QaT Qae QYk QN QT QJ QaP QcA QbT Qao QY Qab Qeg QeF Qcmb Qcb QaJ Qcmt Qciu Qcmc Qcms QZW Qlz Qcmu Qns Qmi Qbj Qak Qac QDb QTu QuS QIg Qaa QfD QUN Q9G Qfk Qaj QQ QOy QOk QMh QuX QcnT QcnU QMq Qsf Qtf QXg QLt Qar.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaC QcC Qb7 QbW Qew Qat QfA QT QbS Qan QgI QAg Qa9 QcR Qai QJ Qab Qqx QrH QQy QA8 QRy QNn QBi QCv Qk3 QN Qau QG Qay QAj Qvp QcA QbT Qae Qd2 QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QQf QXq Qa7 QL9 Qdr Qcx.
Import QE3 QVS QUD QXX QaT QUE Qtm Qfk QrH Qun QY Qab Qae Qau QbW Qk3 QeF QPq QI2 Qcon Qd0e QYk QNn QET QaQ Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qvp QfA Qda0 QdZw QdZx.
Theorem builder_directory packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag sys ->reached Yag sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,z) ->lower<=clock z ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yas out ->reached Yas out Yba en ->YjWt packet sys out en b bs pl rows n bo arr) ->YdQ start en bs arr ->reached Ybp b YbH z ->exists tx msg fence first h0 outer sources,YhW z tx h0 outer sources/\ (exists owns,YZ z bs tx msg fence first owns) /\ forall q y,List.In q YAX ->reached YbH z q y ->lower<=clock y ->YlEi y.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YJL start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(YivK start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yay _ _ _ _ ToEn);pose proof(Yay _ _ _ _ Build);pose proof(Yay _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Yiva start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Yivb ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YMT _ _ _ Code Route key J).
exact(YMT _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yix2 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Yivc start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybt=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybt=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Yiwx sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->w2n dir<=w2n(Yq ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Yix3 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yal bs tx)by(unfold Yal;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yoe tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Y53 tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Yivj sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yl en)top);rewrite<-Frame;exact Htop. }
destruct(Yiwz sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Y4V sys b(YBp sys en b AcOrigin(YEg en b Frame))Origin Pair0)as Pair.
destruct(Yix4 sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdF b dir(YiK c l))by(intros c l[]).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yaz en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(YpV en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yaz b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Ygt pl bo a ->Yfd region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YyO bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YA p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfd;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YVM sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End Qda1.
Module Qda2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QaA.
Import string.
Import mlstring.
Import Ast.
Import QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import QaA QbQ FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB QcN QcO Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QdKm QiW QHh QDX.
Import Qrb.
Open Scope N_scope.
Import Qka QdWn QzC QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlEj:N:=10000000000000000.
Definition stride_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YNO trial_text changed 300 p[])else None.
Definition rate_part(p:prog 64):option N:=paid_quote witness_rate(Yx3 YrE)(YaN YrE)(full_rate witness_rate)no_mark 60 p.
Definition row_quote(p:prog 64):option N:=smaller(rate_part p)(stride_quote p).
Definition row_open:list mlstring:=[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write";strlit "bal_ensure_account"].
Definition row_rows(f:mlstring):option N:=match full_rate witness_rate f with Some n=>Some n|None=>YaN YrE f end.
Definition YlEk:N:=Eval vm_compute in match squote YlEj row_quote row_open row_rows 60 Yh0 with Some n=>n|None=>0 end.
Print YlEk.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote Yh0.
Lemma YlEl:match squote YlEj row_quote row_open row_rows 60 Yh0 with Some n=>n=?YlEk|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Row.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Dec:Ya9 root start YSn.
Hypothesis Env:QfM.Ycu witness_rate root start(QfM.Ybu ws_layers).
Lemma stride_quote_ok p n:stride_quote p=Some n ->YbF witness_rate root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(Ykgg F)as(Nm&All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(YkgY F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma row_quote_ok p n:row_quote p=Some n ->YbF witness_rate root start p n.
Proof.
assert(A:forall m,rate_part p=Some m ->YbF witness_rate root start p m)by(intros m Q;exact(quoted root start witness_rate Dec _ p m(full_valid root start witness_rate(N.le_refl _)Env Dec)Q)).
pose proof(stride_quote_ok p)as B;unfold row_quote;destruct(rate_part p)as[x|],(stride_quote p)as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma row_rows_ok f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->YbF witness_rate root start body n.
Proof.
intros D Fl Q;unfold row_rows in Q;destruct(full_rate witness_rate f)as[m|]eqn:R;[injection Q as<-;exact(full_valid root start witness_rate(N.le_refl _)Env Dec f ps body rt m D R)|].
exact(Ys1 _ _ _ _ _ Fl(entry_env root start Dec f ps body rt n D Q)).
Qed.
Theorem row_settled:settled root start witness_rate YlEj Yh0 YlEk.
Proof.
pose proof YlEl as X;destruct(squote _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
exact(Yl6v root start witness_rate YlEj row_quote row_open row_quote_ok row_rows row_rows_ok 60 Yh0 _ Q).
Qed.
End Row.
  Theorem YlEm:covered_starts(fun _ _ s0 k=>settled QG.entry_call(set_clock k s0)witness_rate YlEj Yh0 YlEk).
Proof.
refine(Ybn _ _ _(Yae _ _ decoder_capped ws_environment));intros input ctxt s0 k(D&Env).
refine(row_settled QG.entry_call(set_clock k s0)_ Env).
intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qda2.
Module Qda3.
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
Import QU QT Qap QQ QN QcZ QbY QaA.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QdB QZ QiW QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QCT QZ4 Q56 QcL.
Open Scope N_scope.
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
Import QU QT Qap QQ QN QcZ QbY QaA.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QdB QZ QiW QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QCT QZ4 Q56 QcL Qac QdPm.
Open Scope N_scope.
Import QdPm QdPq.
Local Opaque evaluate Yi guestAst.
  Definition YlEn R m:N:=YF YbH+(1+(YF Ye5Z+(1+(YF Ye5a+(1+((YF outer_loop+(YF outer_loop+R)*m)+YF Ye5X)))))).
Section Loops.
Context {F:Type}(C terminal:N).
Definition normal_paid root(start:state 64 F)body price:=forall s r t k,reached root start body s ->mapped s ->has_heap s ->evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YF body s=Some k ->k+C*room t<=price+C*room s.
Lemma YlEo root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->YbF C root start body terminal ->normal_paid root start body price ->reached root start(While(Y4y i upper)body)s ->mapped s ->has_heap s ->Ya s i(n2w 0) ->Ya s upper bound ->Yeh C s(While(Y4y i upper)body)(terminal+YF(While(Y4y i upper)body)+(YF(While(Y4y i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Back Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i v/\Ya st upper bound/\n=Ye6 bound-Ye6 v).
eapply Y0K;[|apply N.add_le_mono_l,N.mul_le_mono_l,(Ye5H bound)].
refine(QdL4.paid_early_exit C root start(Y4y i upper)body inv price terminal Pay Back _ _ s Re M H(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl)))).
intros st n v r u Here Map(idx&Idx&Held0& ->)Test NZ Fuel Run OK.
pose proof(Ye5G _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(YhZ _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(YhZ _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:Ye6(idx+n2w 1)%w=Ye6 idx+1).
{ apply(YQT _ 1(Ye6 bound));[exact Lt|].
assert(Ye6 bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(Ye6 bound-Ye6(idx+n2w 1)%w);split;[rewrite Step;lia|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))].
Qed.
Lemma YlEp root(start s:state 64 F)e tab c:YbF C root start Yh0 terminal ->normal_paid root start Yh0 e ->reached root start Ygz s ->mapped s ->has_heap s ->Ya s(strlit "inner")tab ->Yao s tab 24 c ->Yeh C s Ygz(terminal+Ykvd e(w2n c)).
Proof.
intros Pay Back Re M H Tab Cell;apply(Y0K C s _(YF Ygz+(YF(Dec(strlit "j")One(panLang.Const(n2w 0))YMV)+(terminal+YF YMV+(YF YMV+e)*w2n c)))_);[|unfold Ykvd;lia];rewrite storage_scan_shape in Re|-*.
apply at_dec;[exact M|];intros v V Sv;pose proof(YJY _ _ _ _ _ Tab Cell V)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Sv))as R1.
apply at_dec;[exact M|];intros z Z Sz.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Z Sz))as R2.
cbn[eval]in Z;injection Z as<-.
refine(YlEo root start _(strlit "j")(strlit "icap")Yh0 e c(f_equal(fun x=>fst(fst x))storage_scan_checks)(f_equal(fun x=>snd(fst x))storage_scan_checks)Pay Back R2 M H _ _).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
Qed.
Lemma YlEq root(z:state 64 F)e c:YbF C root z Yh0 terminal ->normal_paid root z Yh0 e -> (forall st,reached root z Ygz st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\w2n d<=c) ->YbF C root z YC8(terminal+row_cost e c).
Proof.
intros Pay Back Counts.
assert(Scan:YbF C root z Ygz(terminal+Ykvd e c)).
{ intros st At M H;destruct(Counts st At)as(ptr&d&P&Slot&Le).
refine(Y0K C st _ _ _(YlEp root z st e ptr d Pay Back At M H P Slot)_);apply N.add_le_mono_l,Ykvp;exact Le. }
refine(YZT C root z _ _ _(_:YbF C root z YC8(YF YC8+(item_price+(1+(YF YeMH+N.max(YF YeMI+(terminal+Ykvd e c))(YF(@panLang.Skip 64))+YF YeMJ)))))_);[|unfold row_cost;lia].
rewrite YeMO;apply YkUp;[intros ps body rt D;exact(item_paid C root z ps body rt D)|].
rewrite YeMP;apply paid_seq;[|apply leaf_paid;vm_compute;reflexivity].
rewrite YeMQ;apply paid_if;[|apply leaf_paid;reflexivity].
rewrite YeMR;apply paid_dec;exact Scan.
Qed.
Theorem YlEr(z:state 64 F)R tx out m:mapped z ->has_heap z ->YbF C YbH z YC8 R ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yao z tx 32 out ->Yao z out 24 m ->Yeh C z YbH(YlEn R(w2n m)).
Proof.
intros M H Row Ts Slot Cell.
assert(R0:reached YbH z(Dec(strlit "outer")One Ye5e Yte)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold YlEn;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Ye5e in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds&Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as<-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in*.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yao y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply Ykvc;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w&Ew& ->).
pose proof(YJY y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply Ykvc;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x&Ex& ->).
cbn[eval]in Ex;injection Ex as<-.
unfold Ye5b in R3|-*;change(While outer_guard YC8)with outer_loop in*.
apply at_seq;[|intros p Ep Hp;apply Ykvc;[reflexivity| |exact Hp]].
- refine(count_rounds C YbH z _(strlit "i")(strlit "cap")YC8 _ m(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Ye5X)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
Definition YlEs e:N:=terminal*2097152+tail_joint e.
End Loops.
End Qda3.
Module Qda4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qak Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI Q0x.
Open Scope N_scope.
Import Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp QcH Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qai QeF Qa7 QaP Qab Qw9 QiG QzE Qaf QaN QQ QbO QJ QN QG Qak Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdZw QdZx Qda1 QzB QzN.
  Lemma YlEt {F}c(y:state 64 F):YlEi(YdX c y) ->YlEi y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&T&Pr&K&Fit).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X.
split;[exact(Y5o(YdX c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(YNM(YdX c y)y bs tx buf arr eq_refl Pr)|split;[exact K|exact Fit]]].
Qed.
Theorem YlEu input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMY start lower ->forall sys(z:S),reached QG.entry_call start Yag sys ->reached Yag sys YbH z ->forall q y,List.In q YAX ->reached YbH z q y ->lower+1<=clock y ->YlEi y.
Proof.
intros D start U P Scans sys z Root At q y Q Ry Ty.
assert(Tz:lower+1<=clock z)by(pose proof(Yay _ _ _ _ Ry);lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
destruct(Ykvv sys z(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3;pose proof(Yay _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(Yx7 input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdQ start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YJL start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(YjIE start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YZS out start sys o inc inc bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(Qda1.builder_directory out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YZS out start sys o inc b bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init Route Selected(YjWy out sys inc b bs pl rows n bo arr Frame Work)). }
exact(All q y Q Ry Ty).
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem YlEv:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yag sys ->reached Yag sys YbH z ->forall q y,List.In q YAX ->reached YbH z q y ->YlEi y).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 1 _ YcE)(Ymk 1 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At q y Q Ry.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+1)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof(YkMa input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YlEt 1 y(YlEu input ctxt s0(k+1)0 D U1 P1 Scans(YdX 1 sys) (YdX 1 z) (Yju 1 _ _ _ _ Root) (Yju 1 _ _ _ _ At)q(YdX 1 y)Q(Yju 1 _ _ _ _ Ry) (N.le_add_l _ _))).
Qed.
End Facts.
End Qda4.
Module Qda5.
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
Import QN QT QU Qa6 QlW QQ Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ QYM.
Import list.
Import QwM.
Import QN QT QU Qbb QfC Qab QaP QQ QJ QYM Qeg.
Import panSem.
Import QfA QbJ QJ QaX QQ QaA QT QU QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QQ QJ QN QT QU Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import alist.
Import QcK QjI Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat QQm Qau Qbs QN QT QJ QU QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QU QaX.
Import QN1 Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QU QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QN3 QcfU QcfT QcfS QcfK QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Q8L Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK QcY8.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT QU Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN Qbgf QbO Qt4 QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import QjI Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN QkH.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QT.
Import QU Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab QgA QfJ QmF Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qpz QhE QaA QbF Qa3 Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QjI.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT QU QQ QJ QN QEx Qau Qiq Qat QaT QDo QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd QaI.
Import Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QU QQ QbX QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QU QEx Qc4 Qke Qdr QqC QJ Qab QQ QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QaN QdDv QdDz QdE0 QdE4 QdDy QdES QdEo QdFk.
Import QdBm Qau.
Import QaR Qe3 QU QT QN QQ QdW Qgr QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb QRM.
Import QdDc QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh QY1 QjI.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import QqH SiteTracker QiQ.
Import QJ Qeg QwM Qab QaN QT QU.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP Qa7 Qau QQ Q26 Qata QdVU Qc6 QcL QEu QdVP QdVQ QdVR QdVW QdVX.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Definition add_hit:prog 64:=panLang.Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))).
Definition add_miss:prog 64:=Seq(panLang.Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)]) (panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]).
Definition add_test:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))add_miss add_hit.
Definition add_store:prog 64:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))).
Definition add_list:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]add_store.
Definition add_slot:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")](Dec(strlit "l")One(Const(n2w 0))(Seq add_test add_list)).
Example add_body_exact:Yh guestFn_add_storage_write=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")] (Dec(strlit "t")One(panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 0)]))add_slot).
Proof. vm_compute;reflexivity. Qed.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YIk(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YIk in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl7V k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl51;[reflexivity|apply(Yl55 12);vm_compute;reflexivity|apply Yl4y;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YIk))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl6x _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:Yfi X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->Yp6 s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply YJp;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YNI s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Yl7C s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YsC).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite YmM by exact Nk;reflexivity).
assert(Fz:Yl s1=Yl z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yl z=Yl en).
{ destruct(Ye85 en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yl entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yl fin)=room(Yl z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yl entry)=room(Yl en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yl s1=Yl s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yl s1));rewrite F1;exact Hh).
assert(I1:Yfi X s0 s1 heap rows R out)by(apply(Ypp X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yq r)))with(ValWord(Yq r)).
set(s2:=set_var(strlit "t")(ValWord(Yq r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yq r)32)by exact(YNI s1 s2 _ _ eq_refl eq_refl(Yl78 s1 heap r 32 M1 Row B32)).
assert(O2:Yp6 s2(Yq r)(fun l=>R l 24))by(change(Yp6 s1(Yq r)(fun l=>R l 24));refine(Y7Q s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeH3 s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yq r))by(unfold Ya,s2;apply YsC).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite YmM,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite YmM,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yq r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YsC).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite YmM by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yl s4=Yl s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yl s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite YmM by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YsC).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl6x _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yl u=Yl s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YsC]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(YxX u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YJp;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YYq s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End Qda5.
Module Qda6.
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
Import QN QT Qbb QfC Qae QaP Qar QZh.
Import alignment.
Import Qau Qa7 QG.
Import QN QT QQ Qae Qab Qf1 QiQ QJ QaP Qar QZh.
Import SourceSemantics.
Import extra.
Import QiQ.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ QaT Qeg Qms Qhi Qgq Qj0 Qh8.
Import QdVU QtO SiteTracker.
Import QQ Qab QJ QN QT QayV QfA Qac.
Import list.
Import alist.
Import panSem.
Import QfA QbJ QG QJ QaX QQ QaA QT QN QdP QaR Qae Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import QG QQ QJ QN QT Qbs QaI QaX Qae Qac QaT QgU QbX Qab Qau Qfq Qa7 Qar QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP Qat QtL.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qar Qau Qbs QN QT QJ QG QQ QaX Qae Qac QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qae Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI Qac QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qar Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qar Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau Qar.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 Qae QbRb Qac.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab Qac QgA QfJ QmF Qae Qa3 Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import QcHx QiG.
Import Qcpo Qsf.
Import Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qac Qdr Qab QaP QT QQ QJ QN QEx Qau Qar Qiq Qat QG Qae QaT QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h QSE QbX QXm QPS QcqA Qtm.
Import QQ1 QcqF QG QJ QN QT QQ Qac QbX Qae QiG.
Import Q0r Qcq8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QG QN QT Qac QaT QcvF QcvH QctR Qau Qae QdDw Qp8 QcqA QPS Qcq9 QcU QdE2 QcvA QdDg QdDh QdDi.
Import QiG QfA Qar ProtectedGlobal.
Import SiteTracker Qrv QXm.
Import QzZ Qtm QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb Qae.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL QfC.
Import QuM Qp5 Qjf Qe7 Qe3 QhC.
Import QDX QaA QbY QaR.
Import IRPreSettled.
Import Qo8.
Import SiteTracker QiQ.
Import QaN.
Import ProtectedGlobal.
Import QZA Qa7 Qau QN QT Qa6 QlW Qbb QqB Qab Qhi QaT.
Import Qar Qac QaP QQ Qae QJ Qeg QdVU QcL QayV QdZx QdVX QdVW Qda5 QdVP QdVQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->YlEi y ->calm y(Yh guestFn_idx_start_storage)Yl7X.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(Yl7Y y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_remove_storage_write)y ->YlEi y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeMk start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start YbH z ->reached YbH z(Yh guestFn_add_storage_write)y ->YlEi y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
destruct(YeMe start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(Yl7G y hp dir _ _ M AS)(YeLH y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qda6.
Module Qda7.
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
Import QT Qap QQ QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPm QdPp.
Open Scope N_scope.
Import QdTe Qc6 QdPq.
Import QdWo IRPreSettled Qda2 Qda3.
Local Opaque evaluate Yi guestAst.
  Definition scan_byte:N:=120000000000000000.
Definition scan_base:N:=Eval vm_compute in YlEn 0 0.
Lemma scan_unit:YF outer_loop+(economical_price+row_cost YlEk 1747626)<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:YlEn(economical_price+row_cost YlEk 1747626)n<=scan_base+scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(YlEn 0 0).
rewrite N.mul_assoc;unfold YlEn;rewrite N.mul_0_r.
revert H;generalize((YF outer_loop+(economical_price+row_cost YlEk 1747626))*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->YbF C YbH z Yh0 economical_price ->normal_paid C YbH z Yh0 YlEk ->Yeh C z YbH(scan_base+scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(Y0K C z _ _ _(YlEr C z(economical_price+row_cost YlEk 1747626)tx out m M H(YlEq C economical_price YbH z YlEk 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qda7.
Module Qda8.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QiW QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QGR QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd.
Open Scope N_scope.
Import QdQ5 QdTg QdPp QdTh QdWo QyV.
Import QdXG Qda2 IRPreSettled Qda3.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YlEw:N:=witness_rate+YlEj.
Definition system_tail:N:=YlEs economical_price YlEk.
Definition YlEx:N:=Eval vm_compute in YP4 system_tail.
Lemma scan_floor:floor_ok Yh0=true.
Proof. vm_compute;reflexivity. Qed.
  Print YlEx.
End Qda8.
Module Qda9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN QcO Qgr QjT QxI Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QaN QQ QbO Qac QJ QN QG Qak Q1Q Qh6 Qtm QDb Qmi QzZ QGd QY QOy QMq QfD QAM QfA QaT Qau QdIa QCH QdIm QiW QdPr QdPp QdZw.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPm QdPp QdTe Qc6 Qka QdPq.
Import QdWo IRPreSettled Qda2 Qda3.
Import words alignment.
Import QQ.
Import Qap QT.
Import option.
Import QN QT.
Import QQ Qap QbQ FrameIterationWork QY QJ Qak.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB QcN QcO Qgr Qc6 QcL Qwz QbY QdKm QiW QDX.
Import Qrb Qka QdWn QzC QyV.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import QdZw Qda4 QdVX QdVW Qda5 Qda6 QdVP Qda2 IRPreSettled Qda7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl7X else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Definition low_price:N:=Eval vm_compute in match cquote YlEj row_quote row_open row_rows quick_call 60 Yh0 with Some n=>n|None=>0 end.
Print low_price.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Lemma low_checked:match cquote YlEj row_quote row_open row_rows quick_call 60 Yh0 with Some n=>n=?low_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition YlEy:N:=1948857181402522.
Lemma YlEz:forallb(fun p=>match row_quote p with Some n=>n<=?YlEy|None=>false end)YAX=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlF0:YlEy<=YlEj.
Proof. vm_compute;discriminate. Qed.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl7X) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yag sys ->reached Yag sys YbH z ->settled YbH z witness_rate YlEj Yh0 low_price).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(YlEv YcE YeR)(Yae _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya9 QG.entry_call(set_clock k s0)YSn).
{ intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof low_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl77 YbH z witness_rate YlEj row_quote row_open _ row_rows _ quick_call _ 60 Yh0 _ Q).
- intros p n Qp;exact(YiE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YAX ->floor_ok q=true ->(forall y,reached YbH z q y ->calm y q b) ->settled YbH z witness_rate YlEj q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlEz q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
refine(Yl74 YbH z witness_rate YlEj q n b(YiE _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl _ Calm).
exact(N.le_trans n YlEy YlEj Y YlF0). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YAX)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YAX)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YAX)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
  Definition low_scan_byte:N:=Eval vm_compute in(YF outer_loop+(economical_price+row_cost low_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YF outer_loop+(economical_price+row_cost low_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YlEn(economical_price+row_cost low_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YlEn 0 0).
rewrite N.mul_assoc;unfold YlEn;rewrite N.mul_0_r.
revert H;generalize((YF outer_loop+(economical_price+row_cost low_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->YbF C YbH z Yh0 economical_price ->normal_paid C YbH z Yh0 low_price ->Yeh C z YbH(scan_base+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(Y0K C z _ _ _(YlEr C z(economical_price+row_cost low_price 1747626)tx out m M H(YlEq C economical_price YbH z low_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qda9.
Module QdaA.
Import QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf QXg QLt Qtf.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag QCx.
Import QVS QXX.
Import Qdr QE3.
Import Qb7 Qb0 Qqx QRy QXE QQy QNn Qm9 QA8 QkZ QWD QVE QBi QrH Qk3 QAj QXq Qa7.
Import QL9 QUD.
Import Qat QXf QfA Qan QJv QgI Qai QGZ QaQ QG Qvp Qau QaT Qae QYk QN QT Qaf QJ QaP QcA QbT Qao QY Qab Qeg QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb7 Qat QfA QT Qan QJv QgI Qai QJ Qb0 Qab Qqx QrH QQy QA8 QGZ QRy QNn QBi Qk3 QN Qau QG QAj Qvp QcA QbT Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr.
Import QE3 QVS QUD QXX QXf QaT QUE Qtm Qh6 QrH Qag Qaf QY Qab Qae Qau Qk3 QPq QI2 Qcon Qd0e QYk QNn QET QaQ Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qvp QfA Qda0 QnX Qcnl QdJ0 QcA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdZw QdZx.
Theorem system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,z) ->lower<=clock z ->reached Ybp b YbH z ->YkPO start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,YhW z tx h0 outer sources/\ (exists owns,YZ z bs tx msg fence first owns) /\ forall q y,List.In q YAX ->reached YbH z q y ->lower<=clock y ->YlEi y.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya5 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k R Piece);lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QdaA.
Module QdaB.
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
Import QT QJ QbX QQ Qai Qc4 QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QaJ QbX QiG Qat QHG QaN QG QT QJ QQ QbT Qaf Qai Qof QUp QaP QcH Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qah Qaw Qao Qfp.
Import finite_map alist.
Import QT QqC QQ Qai Qaf QJ Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE Qaf QaN QQ QbO QJ QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qai QbV QbT Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QbT QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import Qab Qaf QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qu7 Qxd QcO QcN Qfe Qdq QdQ5 QdTg QdPp QdTh QdZw QdZx QdaA Qda4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbO start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem outer_entries sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YbH z ->forall q y,List.In q YAX ->reached YbH z q y ->lower+1+1<=clock y ->YlEi y.
Proof.
intros Root0 At q y Q Ry Ty.
assert(Time:lower+1+1<=clock z)by(pose proof(Yay _ _ _ _ Ry);lia).
pose proof(Yab _ _ _ D)as Base.
destruct(YkwH sys0 z(YJ _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YkPR input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(QdaA.system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All).
exact(All q y Q Ry ltac:(lia)).
Qed.
End At.
Theorem YlF1:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall z,reached sys_body sys YbH z ->forall q y,List.In q YAX ->reached YbH z q y ->YlEi y).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
intros z At q y Q Ry.
exact(YlEt 2 y(outer_entries input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys)(YdX 2 z) (Yju 2 _ _ _ _ Root)(Yju 2 _ _ _ _ At)q(YdX 2 y)Q(Yju 2 _ _ _ _ Ry)(N.le_add_l _ _))).
Qed.
Check YcE. Check YeR.
End QdaB.
Module QdaC.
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
Import QT QQ QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 Qes QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QcL.
Open Scope N_scope.
Import QDX.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QEu ProtectedGlobal Qes QdVX QKI QdVP.
Section Gaps.
Context {F:Type}.
Definition gap(p:prog 64):=forall(s t:state 64 F)r,mapped s->has_heap s->evaluate(p,s)=(r,t)->settles r=true->room t=room s \/room t+32<=room s.
Lemma gap_dec key sh e q:gap q->gap(Dec key sh e q).
Proof.
intros Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;match type of B with evaluate(_,?en)=_=>exact(Q en z o M H B S)end.
Qed.
Local Abbreviation key:=(strlit "heap_ptr").
Lemma same {s t:state 64 F}:FLOOKUP(globals t)key=FLOOKUP(globals s)key ->room t=room s/\(has_heap s->has_heap t).
Proof.
intros A;split;[unfold room,Yru;rewrite A;reflexivity|].
intros(low&hp&E&H);exists low,hp;rewrite A;auto.
Qed.
Lemma gap_seq p q:globals_check key(routine_keeps_global key 8)p=true ->gap q ->gap(Seq p q).
Proof.
intros O Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[a u]eqn:L.
destruct(@same s u(globals_check_sound key _(YvL key 8)p O s u _(proj1 M)L))as[A B].
destruct a;[injection E as<- <-;auto|].
rewrite<-A;exact(Q u t r(YI _ _ _ _ L M)(B H)E S).
Qed.
Lemma gap_bind x sh f args q:routine_keeps_global key 8 f=true->gap q->gap(DecCall x sh f args q).
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
rewrite(proj1 M)in L.
destruct(@same s z(YvL key 8 f P vs body ls rt L(set_locals ls(dec_clock s))z _(proj1 M)B))as[A Y].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;pose proof(Q en y o(YI _ _ _ _ B M)(Y H)Qe S)as X;change(room en)with(room z)in X;rewrite<-A;exact X end.
Qed.
Theorem YlF2:gap(Yh guestFn_idx_start_storage).
Proof.
apply gap_dec;do 3(apply gap_seq;[vm_compute;reflexivity|]).
apply gap_bind;[vm_compute;reflexivity|].
apply gap_seq;[vm_compute;reflexivity|].
change(gap(Yrd true));intros s t r M H E S;right;exact(proj1(Yl7W s t r M H E S)).
Qed.
End Gaps.
End QdaC.
Module QdaD.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp QdZw Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdTe Qc6 Qka.
Import QdWo IRPreSettled Qda2 Qda3.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr Qc6 QcL Qwz QbY QdKm QiW QDX.
Import Qka QdWn QyV.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import QdZw Qda4 QdVX QdVW Qda5 Qda6 QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QiW QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QGR QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QdWo QyV.
Import QdXG Qda2 IRPreSettled Qda3.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdaC.
Definition lean_extra:N:=110000000000000.
Lemma short_changes:forallb(fun p=>match row_quote p with Some n=>n<=?lean_extra|None=>false end)(List.tl YAX)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma changing_settled {F} root(start:state 64 F)q n b:List.In q YAX ->row_quote q=Some n ->YbF witness_rate root start q n ->floor_ok q=true -> (forall s,reached root start q s ->calm s q b) ->settled root start witness_rate lean_extra q b.
Proof.
intros In Price P Fl Q.
pose proof(proj1(List.forallb_forall _ _)YlEz q In)as Y;cbv beta in Y;rewrite Price in Y;apply N.leb_le in Y.
destruct In as[Eq|Other].
2:{ pose proof(proj1(List.forallb_forall _ _)short_changes q Other)as Z;cbv beta in Z;rewrite Price in Z;apply N.leb_le in Z.
exact(Yl74 root start witness_rate lean_extra q n b P Fl Z Q). }
subst q;intros s t r k Re M H E S W.
destruct(YeC _ s t r Fl M H E(YTe r S))as(Rt&Ht);split;[|exact Ht].
destruct(YlF2 s t r M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X&_);unfold owed in X;rewrite(YTe r S)in X.
assert(lean_extra*(room t+32)<=lean_extra*room s)by(apply N.mul_le_mono_l;lia).
assert(YlEy<=lean_extra*32)by(vm_compute;discriminate).
rewrite !N.mul_add_distr_r in*;lia.
Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yh0 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yh0 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Definition low_system_tail:N:=YlEs economical_price lean_price.
Definition low_system_literal:N:=Eval vm_compute in YP4 low_system_tail.
  Print low_system_literal.
End QdaD.
Module QdaE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qbu Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qbu Qap QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import Qap QaA QbQ Qbe Qbu FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QDX.
Open Scope N_scope.
Import IRPreSettled QdKk QdKl Qfc Qf5 QdJL.
Local Opaque evaluate Yi guestAst source_work.
Import QfA.
Import QdVM QdXd QoO QbQ.
Definition YlF3:=(fst accounted|+ (strlit "htab_set",YL2)).
Definition YJF:=Ydr(YaN YlF3) (Yh guestFn_get_code).
Definition code_price:=Eval vm_compute in match YJF with Some n=>n|None=>0 end.
Print code_price.
Eval vm_compute in List.map(fun f=>YaN YlF3(strlit f))["memeq";"htab_get";"sk_make";"ws_get_code";"htab_set"].
Lemma code_budget {F}:@Yb9 F YF(Yh guestFn_get_code)code_price.
Proof.
refine(YeF _(YlN _ _ _ _ _ _(proj1(accounted_good F))set_declared(YVW F))_ _ _).
vm_compute;reflexivity.
Qed.
End QdaE.
Module QdaF.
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
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QaO QhC QaR Qo8 Qc6.
Import Classical.
Import QcL.
Open Scope N_scope.
Import QDX.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcL Qwz QEu.
Local Opaque evaluate Yi source_work.
  Section Keep.
Context {F:Type}.
Variable C:N.
Lemma YlF4 root(start:state 64 F)p q a b d:floor_ok p=true ->Yb0 root start p a -> @QEu.takes F p d ->YbF C root start q b ->YbF C root start(Seq p q) (1+(a+(b-C*d))).
Proof.
intros Ok P Less Q s Re M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))as Rp.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P s _ _ _ Rp M L Nt J)as Le;injection W as<-.
split;[|intro R;exact(proj2(YeC p s u _ Ok M H L R))].
unfold owed;destruct(resumes(Some z))eqn:R;[pose proof(proj1(YeC p s u _ Ok M H L R));change(1+j+C*room u<=1+(a+(b-C*d))+C*room s);nia|change(1+j+0<=1+(a+(b-C*d))+C*room s);lia].
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
pose proof(P s _ _ _ Rp M L ltac:(discriminate)J)as X.
destruct(YeC p s u _ Ok M H L eq_refl)as(_&Hu);pose proof(proj1(Less s u None M H L eq_refl))as Lt.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M)Hu _ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+(b-C*d))+C*room s);nia|exact Y2].
Qed.
Lemma YlF5 root(start:state 64 F)key sh f args q a b d: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb0 root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->@QEu.takes F(DecCall key sh f args panLang.Skip)d ->YbF C root start q b ->YbF C root start(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros P Ok Less Q s Re M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeC _ s t0 r0 Ok M H D0)as Fl;pose proof(Less s t0 r0 M H D0)as Dr.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb0 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U0&Y);destruct(Dr eq_refl)as(U&_);change(room z+d<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
Definition code_tail:prog 64:=match Yh guestFn_set_code with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition nonce_rest:prog 64:=match Yh guestFn_increment_nonce with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition nonce_copy:prog 64:=match nonce_rest with Seq a _=>a|_=>panLang.Skip end.
Definition nonce_tail:prog 64:=match nonce_rest with Seq _ b=>b|_=>panLang.Skip end.
Example code_shape:Yh guestFn_set_code=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 32)]code_tail.
Proof. reflexivity. Qed.
Example Y75:Yh guestFn_increment_nonce=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq nonce_copy nonce_tail).
Proof. reflexivity. Qed.
Example kept_bytes:taken 40(DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 32)]panLang.Skip)=Some 32/\taken 40 nonce_copy=Some 56.
Proof. split;vm_compute;reflexivity. Qed.
Example keep_floors:floor_ok(DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 32)]panLang.Skip)=true/\floor_ok nonce_copy=true.
Proof. split;vm_compute;reflexivity. Qed.
Definition YlF6:=Eval vm_compute in YF(Yh guestFn_set_code).
Definition YlF7:=Eval vm_compute in YF(Yh guestFn_increment_nonce).
Variables(root:prog 64) (start:state 64 F).
Definition YlF8 f a:=forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Yb0 root start body a.
Definition body_paid f a:=forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->YbF C root start body a.
Theorem YlF9 a b:YlF8 "alloc" a ->YbF C root start code_tail b ->YbF C root start(Yh guestFn_set_code)(YlF6+(a+(b-C*32))).
Proof.
intros A B;change YlF6 with(YF(Yh guestFn_set_code));rewrite code_shape.
exact(YlF5 root start _ _ _ _ _ a b 32 A(proj1 keep_floors)(Yl55 40 _ _(proj1 kept_bytes))B).
Qed.
Theorem YlFA a c b:body_paid "get_account" a ->Yb0 root start nonce_copy c ->YbF C root start nonce_tail b ->YbF C root start(Yh guestFn_increment_nonce)(YlF7+(a+(1+(c+(b-C*56))))).
Proof.
intros A Cp B;change YlF7 with(YF(Yh guestFn_increment_nonce));rewrite Y75.
refine(YkUp C root start _ _ _ _ _ _ _ A _).
exact(YlF4 root start _ _ c b 56(proj2 keep_floors)Cp(Yl55 40 _ _(proj2 kept_bytes))B).
Qed.
End Keep.
End QdaF.
Module QdaG.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu Qap QN QT QdW Qfc Qii Qf5 QnI QhL QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaR Qe3 QaA QbY Qap QT QN QdW QhL Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd QdZR.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Lemma short_hash x:x<136 ->sharp_steps x=YlDx.
Proof. intro H;unfold YlDx,sharp_steps;rewrite N.div_small by exact H;reflexivity. Qed.
Definition YlFB:N:=48856.
Lemma YlFC:YlDx=YlFB. Proof. vm_compute;reflexivity. Qed.
Lemma YlFD(b x y z:word 64):(b+x+y+z-b)%w=(x+y+z)%w.
Proof. rewrite<-!WORD_ADD_ASSOC,(WORD_ADD_COMM b),WORD_ADD_SUB;reflexivity. Qed.
Lemma YlFE(x y:word 64)A B:w2n x<=A ->w2n y<=B ->A+B<?wrap=true ->w2n(x+y)%w<=A+B.
Proof. intros X Y W;apply N.ltb_lt in W;rewrite sum_value;lia. Qed.
Lemma YlFF p out:sharp_price[p;panSem.Val(Word(n2w 64:word 64));out]=YlFB.
Proof. unfold sharp_price;rewrite(short_hash(w2n(n2w 64:word 64))eq_refl);exact YlFC. Qed.
Lemma YlFG p(b x y z h:word 64)out:w2n x<=41 ->w2n y<=29 ->w2n z<=9 ->w2n h<=9 ->sharp_price[p;panSem.Val(Word(b+x+y+z-b+(h+n2w 1))%w);out]=YlFB.
Proof.
intros X Y Z T;rewrite YlFD;unfold sharp_price.
pose proof(YlFE _ _ _ _ X Y eq_refl)as A;pose proof(YlFE _ _ _ _ A Z eq_refl)as B;pose proof(YlFE h(n2w 1)9 1 T(N.le_refl 1)eq_refl)as C;pose proof(YlFE _ _ _ _ B C eq_refl)as D.
rewrite(short_hash _(N.le_lt_trans _ _ 136 D eq_refl));exact YlFC.
Qed.
Local Opaque sharp_steps.
Theorem YlFH F:@Yb9 F YF(Yh guestFn_recover_authority)YlDy.
Proof.
refine(YqD F YlDz 60 _[strlit "auth"]_(YlE0 F)_).
intros vs w L;destruct vs as[|au[|? ?]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=YlDy);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=YlDy).
assert(Hx:forall k,k<=YlDy ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=YlDy ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=YlDy)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_recover_authority,YlDz;cbn[Yh body].
lwalk.
all:try solve[apply Hx;unfold after,YlDy,Yhwa in*;lia|apply Hr;unfold after,YlDy,Yhwa in*;lia].
all:repeat match goal with|H:_<=Yss(w2n(n2w 20)) |- _=>change(Yss(w2n(n2w 20:word 64)))with 1200 in H|H:_<=YiH(w2n(n2w 20)) |- _=>change(YiH(w2n(n2w 20:word 64)))with 700 in H|H:written 1 41 _ _|- _=>destruct H as(_&_&H) |H:written 1 9 _ _|- _=>destruct H as(_&_&H) |H:YEB 1 9 _|- _=>destruct H as(_&H) |H:YMW _ _|- _=>destruct H as(_&_&_&H&_);change(w2n(n2w 20:word 64)+9)with 29 in H end.
all:repeat match goal with|H:_<=sharp_price[_;panSem.Val(Word(n2w 64));_] |- _=>rewrite YlFF in H|H:_<=sharp_price[_;panSem.Val(Word(?b+?x+?y+?z-?b+(?h+n2w 1))%w);_] |- _=>rewrite YlFG in H by assumption end.
all:try solve[apply Hx;unfold after,YlDy,Yhwa,YlFB,YlDv in*;lia|apply Hr;unfold after,YlDy,Yhwa,YlFB,YlDv in*;lia].
Qed.
End QdaG.
Module QdaH.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QaP QJ QaT Qke QbX QaEw QhS Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qe7 QfA Qgr QJ QcL.
Import QdPH QdKj Qgr QJ.
Import FrameIterationWork.
Import Qx7 QOK Qta Qki QdXC Qfc QdZR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls low_rate.
  Definition YlFI:=(Ykeg YlO) |+ (strlit "recover_authority",YlDy).
Local Transparent low_rate.
Definition YlFJ:N:=Eval vm_compute in match low_rate YlBC YlFI with Some n=>n|None=>0 end.
Local Opaque low_rate.
Print YlFJ.
Lemma marked_checked:Yei(low_rate YlBC YlFI)YlFJ=true.
Proof. vm_compute;reflexivity. Qed.
End QdaH.
Module QdaI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbP.
Import SourceSemantics.
Import Qfy.
Import Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qap QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import Qap QaA QbQ QbP FrameIterationWork QJ QbY.
Import Qa5j QdKg QaN QmH Qfy QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QHh QdXB.
Local Opaque evaluate source_work.
Import QdXC.
Local Abbreviation slot:=(strlit "authority").
Section Alternate.
Variable quote:prog 64 ->option N.
Definition cheap_item C m:option N:=match YaN m(strlit "u256_is_zero"),YaN m(strlit "u256_fits_word"),YaN m(strlit "recover_authority")with Some z,Some w,Some v=>match YlB9 C m check_one,YlB9 C m YlB6,quote recovered,quote closing,YlB9 C m advance with Some a,Some b,Some y,Some hi,Some s=>if y+hi<=?C*24 then Some(60+z+w+v+a+b+s)else None|_,_,_,_,_=>None end|_,_,_=>None end.
Definition low_rate C m:option N:=match cheap_item C m with None=>None|Some n=>paid_quote C(Yx3 m) (YaN m) (Ykgp C m) (loop_mark(YF YLk+(YF YLk+n)*YjW 120))60 YXM end.
Local Opaque Yqd sharp_rows Yfb Yi paid_quote.
Example flat_floors:floor_ok(Yh guestFn_u256_is_zero)=true/\floor_ok(Yh guestFn_u256_fits_word)=true.
Proof. split;vm_compute;reflexivity. Qed.
Example flat_decls:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_is_zero"))=Some(Yh guestFn_u256_is_zero) /\ option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_fits_word"))=Some(Yh guestFn_u256_fits_word).
Proof. split;vm_compute;reflexivity. Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:YoP.
Hypothesis Env:Yik root start(YaN m).
Lemma part_ok p n:YlB9 C m p=Some n ->YbF C root start p n.
Proof.
intro Q;unfold YlB9 in Q.
assert(N0:forall q j,List.In(q,j) (marked_regions no_mark p) ->YbF C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(Yx3 m) (YaN m) (Ykgp C m)no_mark root start(Y8g root start m Env)Env(Ykgu root start C m Env)60%nat p n N0 Q).
Qed.
Lemma flat_callee f body n:option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some body ->floor_ok body=true ->YaN m f=Some n ->forall ps b rt,FLOOKUP Yi f=Some(ps,(b,rt)) ->YbF C root start b n.
Proof.
intros D Fl Q ps b rt L;pose proof L as L0;rewrite L in D;injection D as ->;exact(Ys1 C root start body n Fl(Env f ps body rt n L0 Q)).
Qed.
Hypothesis Pay:forall p n,quote p=Some n ->YbF C root start p n.
Lemma cheap_item_ok n:cheap_item C m=Some n ->YbF C root start Yza n.
Proof.
unfold cheap_item;intro Q.
repeat match type of Q with match ?o with Some _=>_|None=>_ end=_=>let E:=fresh "E" in destruct o eqn:E;[|discriminate Q]end.
destruct(_<=?_)eqn:Cap in Q;[|discriminate Q];apply N.leb_le in Cap.
destruct Ybkc as(S1&S2&S3&S4&S5);destruct item_strides as(T1&T2&T3).
set(hi:=n6)in*.
assert(Tail:YlB0 C slot root start closing(1+(YF(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)+(1+0)+n7))).
{ rewrite S5;refine(zero_seq C slot root start _ _ _ _ _ _ _);[rewrite S5 in T3;exact T3|exact(zero_guard C slot root start commits 0)|exact(YlB4 C slot root start _ _(part_ok _ _ E6))]. }
pose proof(bank_recover C hi slot root start(strlit "rec")ej recovered n2 n5 ltac:(discriminate) (Env _ _ _ _ _ recovery_entry E1)(Pay _ _ E4)Cap)as Rec.
pose proof(YlB5 C hi slot root start eh _ _ _ _ Rec(YlB3 C hi slot root start))as Rec2.
pose proof(YlB5 C hi slot root start eg _ _ _ _ Rec2(YlB3 C hi slot root start))as Rec3.
rewrite<-S4 in Rec3.
pose proof(bank_seq C hi slot root start _ _ _ _ Rec3 Tail(Pay _ _ E5))as Q3.
pose proof(zero_seq C slot root start _ _ _ _ T2(YlB4 C slot root start _ _(part_ok _ _ E3))Q3)as Q2.
pose proof(zero_seq C slot root start _ _ _ _ T1(YlB4 C slot root start _ _(part_ok _ _ E2))Q2)as Q1.
rewrite<-S3 in Q1.
pose proof(zero_dec C slot root start(strlit "cid_ok")One ei _ _ ltac:(discriminate)Q1)as Q0.
pose proof(zero_bind C slot root start(strlit "cfit")One(strlit "u256_fits_word")ee _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj2 flat_decls)(proj2 flat_floors)E0)Q0)as P3.
pose proof(zero_bind C slot root start(strlit "cz")One(strlit "u256_is_zero")ed _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj1 flat_decls)(proj1 flat_floors)E)P3)as P2.
pose proof(zero_dec C slot root start(strlit "cid")eb ec _ _ ltac:(discriminate)P2)as P1.
pose proof(zero_open C slot root start One _ _ _ eq_refl P1)as P0;cbv zeta in P0;rewrite<-S2 in P0.
pose proof(paid_dec C root start(strlit "auth")One ea _ _ P0)as Pa;rewrite<-S1 in Pa.
refine(YZT C root start _ _ _ Pa _).
match type of Q with Some ?x=Some _=>assert(Qn:x=n)by(clear -Q;congruence)end;rewrite<-Qn;clear.
repeat match goal with|-context[YF ?p]=>let v:=eval vm_compute in(YF p)in change(YF p)with v end.
lia.
Qed.
Local Opaque YXM YLk Yza.
Theorem low_rate_ok n:low_rate C m=Some n ->YbF C root start(Yh guestFn_set_delegation)n.
Proof.
intro Q;unfold low_rate in Q;destruct(cheap_item C m)as[k|]eqn:I;[|discriminate Q].
pose proof(cheap_item_ok k I)as Item.
set(l:=YF YLk+(YF YLk+k)*YjW 120)in Q.
assert(N1:forall q j,List.In(q,j) (marked_regions(loop_mark l)YXM) ->YbF C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(Ykgn C root start k Item). }
exact(paid_quote_ok C(Yx3 m) (YaN m) (Ykgp C m) (loop_mark l)root start(Y8g root start m Env)Env(Ykgu root start C m Env)60%nat YXM n N1 Q).
Qed.
End Low.
End Alternate.
End QdaI.
Module QdaJ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Open Scope N_scope.
Import Qyh QJ QBV.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QdW Qf5 QcL.
Import words.
Import QGX QJl Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 QHt.
Local Opaque grow YiY Yb8 known Yff.
Import QNz.
Import ListNotations.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
Definition base_names:=List.firstn 6 auth_names.
Definition base_rates:=Yff lean_rate(known(Yb8 extras)sharp_rows)Yfb 200 base_names[(strlit "htab_set",([top;top;top],QdVM.YL2));(strlit "get_code",([top;top],QdaE.code_price));(strlit "ws_get_account_optional",([top],QdZv.better_fee))].
Definition base_walk:=walk lean_rate(known(Yb8 extras)sharp_rows)Yfb base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk QdaF.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk QdaF.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in QdaF.YlF6+(84+(tail_price-lean_rate*32)).
Definition nonce_row:N:=Eval vm_compute in QdaF.YlF7+(account_price+(1+(copy_flat+(nonce_price-lean_rate*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk lean_rate(known(Yb8 extras)sharp_rows)Yfb auth_rates 200[].
Import QcL QdaH QkB.
Definition auth_byte:N:=2000000000000.
Lemma tail_checked:base_walk QdaF.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk QdaF.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QHh.Yx3 YlFI QdaF.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaN YlFI(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
End QdaJ.
Module QdaK.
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
Import QN QT.
Open Scope N_scope.
Import QHc Qa1 QU QaN Qa4 Qdc QJ.
Local Opaque evaluate Yi.
Import QaZ QaD Q7w Qfy Q4B QQ Qba QWH Qa7X.
Lemma YlFK {F} (s t:state 64 F)ret n r ws:Ya s nkey n ->Ya s recipient r ->Ya s YbA8(n2w(YbAE ws)) ->evaluate(Yb9W,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+YbAE ws)*16+(12000+w2n r)))].
Proof.
intros Nn R Tok E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&A&B&_).
cbn[eval OPT_MMAP]in A;change(eval s(loc "data_n")=Some(ValWord n))in Nn.
change(FLOOKUP(locals s)(strlit "data_n")=Some(ValWord n))in Nn;rewrite Nn in A;injection A as<-.
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z&C&D&_).
cbn[eval OPT_MMAP set_var set_locals locals]in C;rewrite !FLOOKUP_UPDATE in C.
unfold Ya,YbA8 in Tok;rewrite Tok in C;injection C as<-.
lazymatch type of D with evaluate(_,?st)=_=>set(base:=st)in*end.
assert(Rec:Ya base recipient r)by(unfold base,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact R).
assert(Total:Ya base(strlit "total_floor_tokens") ((n*n2w 4)+n2w(YbAE ws))%w).
{ unfold base,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(YanZ base z ret r _ Rec Total D)as H.
destruct H as(v& ->);exists v;f_equal.
rewrite<-(n2w_w2n n)at 1;rewrite<-(n2w_w2n r)at 1.
repeat rewrite(proj1 WORD_ADD_0);repeat first[rewrite word_mul_n2w|rewrite word_add_n2w].
replace(w2n n*4)with(4*w2n n)by lia;reflexivity.
Qed.
Lemma YlFL {F} (s t charge:state 64 F)ret:eval s(YwQ 0)=Some(ValWord(n2w 0)) ->evaluate(Yb9o,s)=(Some(panSem.Return ret),t) ->caller_path fee_mark Yb9X charge Yb9o s ->Ya charge YbA8(n2w 0).
Proof.
intros Tag E Path;rewrite access_segment_shape in E,Path.
destruct(returned_decl _ _ _ _ _ _ _ E)as(a&end_& [= <-] &A&_).
destruct(returned_decl _ _ _ _ _ _ _ A)as(b&z& [= <-] &B&_).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Fields:forall off,eval start(YwQ off)=eval s(YwQ off)).
{ apply Yb9Z;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(SkipBranch:evaluate(If YbAH YbAG Skip,start)=(None,start)).
{ rewrite evaluate_eqn;cbn[evaluate_body YbAH eval];fold(eval start(YwQ 0));rewrite Fields,Tag.
change(evaluate(Skip,start)=(None,start));rewrite evaluate_eqn;reflexivity. }
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,SkipBranch in B.
destruct(YaE YbAI _ _ _ _ eq_refl B)as(after&Pay&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&final& [= <-] &End&_).
lazymatch type of End with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:caller_path fee_mark Yb9X entry(Dec access_key One(Const(n2w 0))(Dec YbA8 One(Const(n2w 0)) (Seq(If YbAH YbAG Skip)(Seq YbAI YbAL))))s).
{ unfold start in*;unfold entry;eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply after_seq;[reflexivity|exact SkipBranch|];eapply after_seq;[reflexivity|exact Pay|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity. }
rewrite<-(YbAN _ _ _ _ _ Enter _ Path).
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(locals after)YbA8=Some(ValWord(n2w 0))).
rewrite(QaO.Ybf YbA8 YbAI eq_refl _ _ _ Pay Logic.I).
unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YlFM {F} (s t:state 64 F)ret:mapped s ->evaluate(Y7I,s)=(Some(panSem.Return ret),t) ->exists ws n r v,YbAJ s ws/\ (eval s(YwQ 0)=Some(ValWord(n2w 0)) ->ws=[]) /\ n<=YjW 1/\r<=12000/\ ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*n+YbAE ws)*16+(12000+r)))].
Proof.
intros M E;destruct(YbAm _ _ _ M E)as(a&z&n&d&r&i&R&Seg&TxA&Ma&Prices).
destruct(Yg9 _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge&last&Path&Rc&Slots&Work).
assert(Ma':mapped a)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
destruct(YbAM a z ret Ma' Seg)as(ws&q&fin&Receipt&Qpath&_&_&_&Tok).
pose proof(YbAN _ _ _ _ _ Qpath _ Path)as ->.
assert(Chosen:exists widths,YbAJ a widths/\ (eval a(YwQ 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ Ya charge YbA8(n2w(YbAE widths))).
{ destruct(classical_dec(eval a(YwQ 0)=Some(ValWord(n2w 0))))as[Legacy|Typed].
- exists[];split;[left;auto|split;[auto|exact(YlFL a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as(ws&Receipt&Chose&Tok).
destruct(YaE Yb9U Yb9W charge last ret eq_refl Work)as(mid&B&Tail).
destruct Prices as(Nn&_&Rec&_&Size&_&Cap&_).
assert(Nmid:Ya mid nkey n).
{ unfold Ya;rewrite(QaO.Ybf nkey Yb9U eq_refl _ _ _ B Logic.I),(Slots nkey(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:Ya mid recipient r).
{ unfold Ya;rewrite(QaO.Ybf recipient Yb9U eq_refl _ _ _ B Logic.I),(Slots recipient(or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:Ya mid YbA8(n2w(YbAE ws)))by(unfold Ya;rewrite(QaO.Ybf YbA8 Yb9U eq_refl _ _ _ B Logic.I);exact Tok).
destruct(YlFK mid _ ret n r ws Nmid Rmid Tmid Tail)as(v&Value).
assert(Fa:forall off,eval a(YwQ off)=eval s(YwQ off))by(apply Yb9Z;[exact TxA|exact Ma|exact(YbJ _ _ _ _ R)]).
exists ws,(w2n n),(w2n r),v;split;[|split;[rewrite<-(Fa 0);exact Chose|auto]].
unfold YbAJ in*;destruct Receipt as[(-> &Tag)|(p&k&Addr&Nrows&Rows)].
- left;rewrite<-Fa;auto.
- right;exists p,k;rewrite<-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite<-Mem;exact Rows.
Qed.
End QdaK.
Module QdaL.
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
Import QN QT.
Open Scope N_scope.
Import Qep QHc QhO QU QaN Qak QJ QAN.
Local Opaque evaluate Yi.
Import Qfy Q4B QQ QWH QdaK QZ9 QZ QnP Q7E.
Theorem YlFN {F} (s t:state 64 F)tx ret p count widths:Ya s(strlit "tx")tx ->mapped s ->evaluate(Yang,s)=(Some(panSem.Return ret),t) ->eval s(YwQ 0)<>Some(ValWord(n2w 0)) ->Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word count ->list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros Tx M Run Tag Base Num Len Keys Stored;pose proof(proj1 M)as C.
destruct(YaMp _ _ _ C Run)as(gas&reg&fl&_&Val&_&_&Limit).
destruct(Yzo _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&val&z&endst&Args&L&R&Calc&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some([(strlit "tx",One);(strlit "sender",One)],(Y7I,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Yb9Y s _ _ _ _ _ _ _ Args D C L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(YlFM child z val M Calc)as(ws&n&r&v&Receipt&_&Data&Rec& ->).
pose proof(YbAQ _ _ Receipt)as Rows.
assert(Same:widths=ws).
{ destruct Receipt as[(_&Zero)|(q&m&Q&NumM&Cells)].
- exfalso;apply Tag;rewrite<-(Yb9Z child s(eq_trans Local(eq_sym Tx))eq_refl eq_refl 0);exact Zero.
- pose proof(YbCZ _ _ _ _ Local Q)as Bq.
pose proof(YbCZ _ _ _ _ Local NumM)as Bm.
change(Yj s tx 208=panSem.Word q)in Bq;change(Yj s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as<-;rewrite Num in Bm;injection Bm as<-.
eapply YbBr;[exact Cells|exact Stored|exact Len|intros;reflexivity]. }
subst ws.
destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(u&last&_&Slots&End).
apply Yuw in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
injection End as<-;unfold YaMo in Val;injection Val as _<-.
change(YjW 1)with 31104957929 in Data;change(YjW 24)with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec Len.
change(w2n(n2w((4*n+YbAE widths)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216)in Limit.
rewrite w2n_n2w in Limit;unfold YbAE in Limit.
rewrite N.mod_small in Limit by(change(dimword 64)with 18446744073709551616;lia).
pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.
End QdaL.
Module QdaM.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qak QJ QAN.
Local Opaque evaluate Yi.
Import Q4B QQ QWH QZ QnP.
Import QdaL QRv.
Theorem YlFO {F} mark target(u s:state 64 F)tx p count widths:mapped s ->Ya s(strlit "tx")tx ->mark YaeS=false ->caller_path mark target u YaeS s ->eval s(YwQ 0)<>Some(ValWord(n2w 0)) ->Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word count ->list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros M Tx No Path Tag Base Num Len Keys Stored.
unfold YaeS in No,Path.
destruct(YRf _ _ _ _ _ _ _ _ _ No Path)as(pc&ls&rt&v&z& (vs&Args&L&_) &Calc&_).
assert(D:FLOOKUP Yi(strlit "validate_transaction")=Some([(tx_key,One);(Y2n,One)],(Yang,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
pose proof(Yb9Y s _ _ _ _ _ _ _ Args D(proj1 M)L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
refine(YlFN child z tx v p count widths Local M Calc _ Base Num Len Keys Stored).
rewrite(Yb9Z child s(eq_trans Local(eq_sym Tx))eq_refl eq_refl 0);exact Tag.
Qed.
End QdaM.
Module QdaN.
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
Import QG QJ QQ Qol QN QT Qac QY QU Qak QUL Qcz Q8G Qbp QRv QaN QD1 Qku Qaj ProtectedGlobal.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation price:= (Yfu "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import QdaM QnP QWH QZ QZ9.
Local Abbreviation charge:=(Yfu "intrinsic").
Definition YlFP {F}(s:state 64 F)tx:=Yj s tx 0<>panSem.Word(n2w 0) ->forall p n widths,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->list.LENGTH widths=w2n n ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->12000+1280*w2n n+2048*slots widths<=16777216.
Lemma YlFQ:first_before charge price(Ydm false)=Some YaeS/\ spine_slot price(strlit "tx")YaeS=true/\ Ymo validation(before_mark price YaeS)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlFR {F}(start m p:state 64 F)tx:mapped start ->reached QG.entry_call start(Ydm false)m ->caller_path price Yf1 p(Ydm false)m ->Ya p(strlit "tx")tx ->YlFP p tx.
Proof.
intros M R Path Name Tag a n widths Base Count Len Keys Stored.
destruct YlFQ as(First&Slots&Read).
destruct(YwO charge price _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in*;rewrite(Yym _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfM _ _ _ _ _ Tail)as(last&Before&Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact Yae3).
pose proof(Ygj _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold Yj in Tag,Base,Count;rewrite Mem in Tag,Base,Count,Stored.
refine(YlFO price Yf1 p s tx a n widths Ms Tx eq_refl Tail _ Base Count Len Keys Stored).
intro Zero;exact(Tag(YbCZ _ _ _ _ Tx Zero)).
Qed.
End QdaN.
Module QdaO.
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
Import QN QT QY.
Open Scope N_scope.
Import QU QaN Qak QJ QAN.
Local Opaque evaluate Yi.
Import QaZ Qfy Q4B QQ Qaj QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QnP Q7E Qa7X.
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
Import QN QT QY.
Open Scope N_scope.
Import QU QaN Qak QJ QAN.
Local Opaque evaluate Yi.
Import QaZ Qfy Q4B QQ Qaj QWH Qa7X QZ9 QZ QnP Q7E.
Import QRv.
Import QdaN Qa7X QZ9 Q4B.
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
Import QG QJ QQ Qol QN QT Qac QY QU Qak QUL Qcz Q8G QRv QaN QD1 Qku Qaj ProtectedGlobal.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation price:= (Yfu "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import QnP QWH QZ Q7E QZ9.
Local Abbreviation charge:=(Yfu "intrinsic").
Local Opaque evaluate Yi.
  Definition YlFS:N:=2144.
Theorem YlFT {F} (s t:state 64 F)tx ret p count widths auth:Ya s(strlit "tx")tx ->mapped s ->evaluate(Yang,s)=(Some(panSem.Return ret),t) ->Yj s tx 0=panSem.Word(n2w 4) ->Yj s tx 280=panSem.Word auth ->w2n auth<=YjW 16 ->Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word count ->list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths -> (forall off,In off[0;280] ->memaddrs s(tx+n2w off)%w) ->w2n auth<=YlFS.
Proof.
intros Tx M Run Tag Auth Bound Base Num Len Keys Stored Dom.
assert(Rd:forall off w,In off[0;280] ->Yj s tx off=panSem.Word w ->eval s(Q4B.YwQ off)=Some(ValWord w)).
{ intros off w I C;exact(QcX.YMI s _ _ w(Ybh s _ tx(n2w off)Tx)(Dom off I)C). }
destruct(YbAr s t ret auth M Run(Rd 0 _ ltac:(cbn;auto)Tag)(Rd 280 _ ltac:(cbn;auto)Auth))as(ch&u&_&_&ws&Receipt&_&gas&_&Cap).
pose proof(YbAQ _ _ Receipt)as Rows.
assert(Same:widths=ws).
{ destruct Receipt as[(_&Zero)|(q&m&Q&NumM&Cells)].
- pose proof(YbCZ _ _ _ _ Tx Zero)as Z;rewrite Tag in Z;discriminate Z.
- pose proof(YbCZ _ _ _ _ Tx Q)as Bq;pose proof(YbCZ _ _ _ _ Tx NumM)as Bm.
rewrite Base in Bq;injection Bq as<-;rewrite Num in Bm;injection Bm as<-.
eapply YbBr;[exact Cells|exact Stored|exact Len|intros;reflexivity]. }
subst ws;rewrite fixed_terms_value,YbAF in Cap;unfold YlFS.
change(YjW 16)with 1944059872 in Bound;change(YjW 24)with 1296039915 in Rows;change(dimword 64)with 18446744073709551616 in Cap.
specialize(Cap ltac:(lia));pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.
Definition YlFU {F}(s:state 64 F)tx:=Yj s tx 0=panSem.Word(n2w 4) ->forall p n widths auth,Yj s tx 280=panSem.Word auth ->w2n auth<=YjW 16 ->Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->list.LENGTH widths=w2n n ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->w2n auth<=YlFS.
Theorem YlFV {F} mark target(u s:state 64 F)tx:mapped s ->Ya s(strlit "tx")tx ->mark YaeS=false ->caller_path mark target u YaeS s -> (forall off,In off[0;280] ->memaddrs s(tx+n2w off)%w) ->YlFU s tx.
Proof.
intros M Tx No Path Dom Tag p count widths auth Auth Bound Base Num Len Keys Stored.
unfold YaeS in No,Path.
destruct(YRf _ _ _ _ _ _ _ _ _ No Path)as(pc&ls&rt&v&z& (vs&Args&L&_) &Calc&_).
assert(D:FLOOKUP Yi(strlit "validate_transaction")=Some([(tx_key,One);(Y2n,One)],(Yang,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
pose proof(Yb9Y s _ _ _ _ _ _ _ Args D(proj1 M)L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
exact(YlFT child z tx v p count widths auth Local M Calc Tag Auth Bound Base Num Len Keys Stored Dom).
Qed.
Theorem YlFW {F}(start m p:state 64 F)tx:mapped start ->reached QG.entry_call start(Ydm false)m ->caller_path price Yf1 p(Ydm false)m ->Ya p(strlit "tx")tx ->(forall off,In off[0;280] ->memaddrs p(tx+n2w off)%w) ->YlFU p tx.
Proof.
intros M R Path Name Dom Tag a n widths auth Auth Bound Base Count Len Keys Stored.
destruct YlFQ as(First&Slots&Read).
destruct(YwO charge price _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
pose proof(path_mapped _ _ _ _ Ms(cut_path_reaches _ _ _ _ _ Tail))as Mp.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in*;rewrite(Yym _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfM _ _ _ _ _ Tail)as(last&Before&Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact Yae3).
pose proof(Ygj _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold Yj in Tag,Auth,Base,Count;rewrite Mem in Tag,Auth,Base,Count,Stored.
refine(YlFV price Yf1 p s tx Ms Tx eq_refl Tail _ Tag a n widths auth Auth Bound Base Count Len Keys Stored).
intros off I;rewrite(proj2 Ms),<-(proj2 Mp);exact(Dom off I).
Qed.
End QdaO.
Module QdaP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcZ QQ QdB.
Import SourceSemantics.
Import Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qap QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import QQ Qap QaA QbQ FrameIterationWork QJ Qak QbY.
Import Qa5j QdKg QaN Qc8 QU QmH QdB QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qx7 QcL Qwz.
Open Scope N_scope.
Import QdB QHh.
Local Opaque evaluate source_work.
Import QdXC QdaI.
  Local Opaque Yza Yi Yqd sharp_rows Yfb paid_quote.
Section Counted.
Context {F:Type}.
Variable C:N.
Lemma auth_loop_counted root(start:state 64 F)price cap(s:state 64 F)count:YbF C root start Yza price ->reached root start YLk s ->mapped s ->has_heap s ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")count ->w2n count<=cap ->Yeh C s YLk(YF YLk+(YF YLk+price)*cap).
Proof.
intros Price Re M H I Count Cap.
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
set(d:=Ye6 count-Ye6(n2w 0)).
assert(P:Yeh C s(While g Yza)(YF(While g Yza)+(YF(While g Yza)+price)*d)).
{ refine(paid_rounds C root start g Yza(fun st j=>Ya st(strlit "n")count/\exists i,Ya st(strlit "i")i/\j=Ye6 count-Ye6 i)price Price _ d s Re M H _).
2:{ split;[exact Count|exists(n2w 0);auto]. }
intros st n v res u _ Map(Nn&i&Id& ->)G NZ Cl Run Ok.
pose proof(ProofBatch0020.Qa5j.signed_auth_guard _ _ _ _ Id Nn G NZ)as Small.
pose proof(YhZ(strlit "i")Yza 1 eq_refl(dec_clock st)i Id)as D;rewrite Run in D.
pose proof(YhZ(strlit "n")Yza 0 eq_refl(dec_clock st)count Nn)as Save;rewrite Run,(proj1 WORD_ADD_0)in Save.
assert(Upper:Ye6 count<dimword 64)by(apply N.mod_lt;discriminate).
pose proof(YQT i 1(Ye6 count)Small ltac:(lia))as Next.
destruct res as[rr|];[destruct rr|];try solve[lia|contradiction]; (exists(Ye6 count-Ye6(i+n2w 1)%w);split;[lia|split;[exact Save|eexists;split;[exact D|reflexivity]]]). }
assert(Le:d<=cap).
{ eapply N.le_trans;[|exact Cap];unfold d;change(Ye6(n2w 0))with 9223372036854775808;unfold Ye6.
pose proof(N.Div0.mod_le(w2n count+INT_MIN 64)(dimword 64));change(INT_MIN 64)with 9223372036854775808 in*;lia. }
change(Yeh C s(While g Yza)(YF(While g Yza)+(YF(While g Yza)+price)*cap)).
intros r t k E Nt W;destruct(P r t k E Nt W)as[X Y];split;[|exact Y].
eapply N.le_trans;[exact X|apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,Le].
Qed.
Definition capped_price item cap:=5+(2+(1+((4+(4+item)*cap)+2))).
Theorem count_site_paid root(start:state 64 F)price cap:YbF C root start Yza price -> (forall s w,reached root start YkeU s ->eval s YkeS=Some(ValWord w) ->w2n w<=cap) ->YbF C root start YkeU(capped_price price cap).
Proof.
intros Price Cap s Re M H.
refine(QiX.at_dec C s(strlit "n")One YkeS _ _ M H _);intros v Rd Sh.
destruct(Qc8.Yhi _ _ _ Rd)as(w& ->).
set(s1:=set_var(strlit "n")(ValWord w)s).
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ Rd Sh))as R1.
refine(QiX.at_dec C s1(strlit "i")One(Const(n2w 0))_ _ M H _);intros v E0 Sh0;injection E0 as<-.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run(strlit "i")One(Const(n2w 0))YkeT s1(ValWord(n2w 0))eq_refl Sh0))as R2.
set(s2:=set_var(strlit "i")(ValWord(n2w 0))s1)in*.
refine(QiX.at_seq C s2 YLk _ _ _ _ _).
- refine(auth_loop_counted root start price cap s2 w Price(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M H _ _(Cap s w Re Rd));unfold s2,s1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros u _ Hu r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn in E,W.
injection E as<- <-;injection W as<-;split;[cbn;lia|intros _;exact Hu].
Qed.
End Counted.
Definition cap_mark(n:N)(p:prog 64):option N:=if YaeT "n" p then Some n else None.
Example cap_regions n:marked_regions(cap_mark n)YXM=[(YkeU,n)].
Proof. reflexivity. Qed.
Section Quote.
Variable quote:prog 64 ->option N.
Definition capped_rate C m cap:option N:=match cheap_item quote C m with None=>None|Some n=>paid_quote C(Yx3 m)(YaN m)(Ykgp C m)(cap_mark(capped_price n cap))60 YXM end.
Local Opaque YXM.
Theorem capped_rate_ok {F} root(start:state 64 F)C m cap n:Yik root start(YaN m) -> (forall p k,quote p=Some k ->YbF C root start p k) -> (forall s w,reached root start YkeU s ->eval s YkeS=Some(ValWord w) ->w2n w<=cap) ->capped_rate C m cap=Some n ->YbF C root start(Yh guestFn_set_delegation)n.
Proof.
intros Env Parts Cap Q;unfold capped_rate in Q;destruct(cheap_item quote C m)as[k|]eqn:I;[|discriminate Q].
pose proof(cheap_item_ok quote root start C m Env Parts k I)as Item.
assert(N1:forall q j,List.In(q,j)(marked_regions(cap_mark(capped_price k cap))YXM) ->YbF C root start q j).
{ intros q j In;rewrite cap_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(count_site_paid C root start k cap Item Cap). }
exact(paid_quote_ok C(Yx3 m)(YaN m)(Ykgp C m)(cap_mark(capped_price k cap))root start(Y8g root start m Env)Env(Ykgu root start C m Env)60%nat YXM n N1 Q).
Qed.
End Quote.
End QdaP.
Module QdaQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP Q2W QU.
Import asm.
Import Q9U QeQ QaGH.
  Theorem YlFX {F}(s u:state 64 F)keys n:Ya s(strlit "nkeys")n ->52*w2n n+8<dimword 64 ->mapped s ->Yn s keys ->2701132496<=w2n keys ->w2n keys<=w2n Yy ->child_run YvF s Ybwj u ->w2n n<=4839567.
Proof.
intros Nk Small M H Bottom Fit Edge.
destruct(YlU _ _ _ _ _ _ _ _ s u Ybwu(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-.
destruct(YBi _ _ _ _ V)as(p&r&Prod&Eight& ->).
cbn[eval]in Eight;injection Eight as<-.
cbn[eval extra.OPT_MMAP]in Prod;rewrite Nk in Prod;injection Prod as<-.
assert(Bytes:w2n((n*n2w 52)+n2w 8)%w=52*w2n n+8).
{ rewrite<-(n2w_w2n n)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;lia. }
unfold lookup_code in L;rewrite(proj1 M),Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st z _ ret(proj1 M)eq_refl Call)as(h&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite Bytes in Space;change(w2n Yy)with 2952790016 in Lim;lia.
Qed.
End QdaQ.
Module QdaR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qar Qay Qat Qaa QZ Qab QU QaP.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import QSG Qg2 Qku QHG QiG Qpl Q0d QUL.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY.
Import QcG6 QcG7 Qb3K Qaz QcG9 QcGA QcG2 QbXm QcG8 Qg2 Q0d QSG QTL QcG4 QoT Qlj QQK QcFq QbV QcG5 Qgs Qbg QaV QcEj QRv QHG Qp8 QUL QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbX Qc0 QZ Qae Qab Qol QiG Qat QaN.
Import Parameters.
Import Qat QG QN QT QJ QQ QY Qae.
Import QHG Qak Qol Qc0 Qaz Qai QcG6 QbV QcGB QcGN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(Yfu "price")YeU(Ydm false)=Some Yf1/\ spine_slot YeU(strlit "tx")(Ydm false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YlFY input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->Yhlh e bs pl rows n bo arr/\Ypz e bs bo arr/\ (forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YD bs)+52<=w2n a ->memory e a=memory en a) /\ YU7 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ (YgOL e decoded(fun key=>w2n YG<=w2n key) /\Yhlc e decoded ts) /\2701132496<=w2n decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycn _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhmb _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhkz start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhmc input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhlb input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Ydk bo arr) ->Ynn(Yhla bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YHD e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhli e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhlV e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Ydk bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YA,Ydk;lia)Lo After).
apply PriceWords;lia. }
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yym _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YA;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yhlg start e lower M B U P(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yn in H;rewrite(proj1 Ep)in H;injection H as<-.
split;[|change(2701132496<=w2n bs)in Sponge;lia].
exact(Yhlf en e decoded hp next ef esp _(YhlR start en lower decoded M At Te Input Named) (proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End QdaR.
Module QdaS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3f QSE QbX QT QU Qaw QH3 Qpl QtM Qah QaJ QcHx QQ Qai QJ QoC Qab QXx QY QN QG QcI0 QcI4 Qk4 Q7H Q2M QKZ Qc3e QkH QZ QiG.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QUK Q6c QcGL Q97 QSV Q2O.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdaR QdOi.
Import Qbs QER QaP Qdr Qah Qai QQ QG QN QJ QY Qae QaT Qau Qat QZ Qab QU ProtectedGlobal Qaw QT QaJ Q7R Q6X QaN QD1 Qku Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QcEs QaXW QWH QiY QcGL QcGC Qro QaR.
Import QQK QaX Qby QoC QwN Qk4 Q5u QIY Q4s QVQ Qb13 Qh6.
Definition YlFZ {F}(u:state 64 F) :=exists m,Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\ (0<m ->exists tx,2701132496<=w2n tx/\YcpV u tx/\Yj u tx 216=panSem.Word(n2w m)).
Theorem YlFa input ctxt s0 k cut u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Ymx start(cut+1) ->Yfx start(cut+1) ->Yg8 start(cut+1) ->reached QG.entry_call start Yn8 u ->cut+1<=clock u ->Yn u array ->YlFZ u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B.
destruct(Ykpl start u M Ru)as(en&mid&e&Ren&Fresh&Way&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(YjM8 input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))as(b&bo&arr&pl&rows&n&bs&ws&Rb&Pl&_&_&Places&Sponge&Cat&St).
pose proof Places as(b2&_&_&_&_&Sw&Low&_&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YIB start en M Ren)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YK9 start init0 M Seen)as(b3&At&ToLoop).
pose proof(Yfl start b b3(proj1 M)Rb At)as<-.
pose proof(Yay _ _ _ _ ToEn).
pose proof(Yay _ _ _ _(YdG _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist&Gap&Span).
pose proof St as(((Cat2&_) &_) &_).
destruct(Ykpk input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)ltac:(pose proof(proj2 Cat2)as((idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&_& (N&_) &_) &_);exact N)Hist Gap)as(Init&Body&Mb&Seed&Sp&BsBo&BoArr&KeyEnd& (KW&RetAt) &Bs88&BeforeKey&KeyBound&Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(proj1(Span iter T R))).
destruct(YlFY input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)as(_&_&_&_&tx&ts&Name&Ne&H&_&Keep& (Keys&Band) &Floor).
assert(Re:reached QG.entry_call start Yee e).
{ eapply reached_trans;[exact Ren|rewrite Yh7X;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YhmV start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)as(Nu&Ku&m&Nal&Size&Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx;exact(conj Floor(conj(proj1 Ku)Field)).
Qed.
End QdaS.
Module QdaT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import QWH QaXW.
Lemma YlFb {F}(s:state 64 F)tx hp n:2701132496<=w2n tx ->YcpV s tx ->Yj s tx 216=panSem.Word(n2w n) ->Yn s hp ->w2n hp+(n+1)*8<=2952790016 ->n<=7864300.
Proof.
intros Low(p&c&ws&_&H&_&_&_& (a&f&sp& (A&_) &_&_&Top) &Bot)N Hptr Fit.
unfold Yn in Hptr;rewrite Hptr in A;injection A as<-.
rewrite N in H;injection H as<-.
destruct(N.le_gt_cases n 7864300)as[Yes|No];[exact Yes|].
assert(V:w2n(@n2w 64 n)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
rewrite V in Top,Bot.
pose proof(Top(n2w 0)ltac:(change(0<n);lia))as BaseP.
specialize(Bot(n2w 0)ltac:(change(0<n);lia)).
specialize(Top(n2w 7864300)ltac:(change(7864300<n);lia)).
unfold YlR in Bot,Top,BaseP.
rewrite<-(n2w_w2n p),word_mul_n2w,!word_add_n2w,w2n_n2w in Bot,Top,BaseP.
change(2701132496<=w2n tx)in Low.
change(w2n tx+400<=(w2n p+16)mod 18446744073709551616)in Bot.
pose proof(w2n_lt p)as L;change(w2n p<18446744073709551616)in L.
assert(B:w2n p+16<18446744073709551616).
{ destruct(N.lt_ge_cases(w2n p+16)18446744073709551616);[assumption|].
rewrite N.mod_eq in Bot by discriminate.
pose proof(N.div_le_lower_bound(w2n p+16)18446744073709551616 1 ltac:(discriminate)ltac:(lia));lia. }
rewrite N.mod_small in Bot by exact B.
change((w2n p+16)mod 18446744073709551616+8<=w2n hp)in BaseP;rewrite N.mod_small in BaseP by exact B.
change((w2n p+188743216)mod 18446744073709551616+8<=w2n hp)in Top.
destruct(N.lt_ge_cases(w2n p+188743216)18446744073709551616).
- rewrite N.mod_small in Top by assumption;lia.
- lia.
Qed.
End QdaT.
Module QdaU.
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
Import QJ QN QT Qak QaN QD1 Qae ProtectedGlobal.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation price:= (Yfu "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import QnP QWH QZ QdaN Qaa QaXW Q1s.
Definition priced_rows {F}(s:state 64 F)tx:=exists a n widths,Yj s tx 208=panSem.Word a/\Yj s tx 216=panSem.Word n/\ list.LENGTH widths=w2n n/\stored_widths(memory s)a 0 widths/\ (Yj s tx 0<>panSem.Word(n2w 0) ->12000+1280*w2n n+2048*slots widths<=16777216).
Lemma price_before {F}(p en:state 64 F)tx hp:YcpV en tx ->Yn en hp -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->YlFP p tx ->priced_rows en tx.
Proof.
intros(a&n&widths&Base&Num&Len&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words Fund.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=216 ->Yj p tx i=Yj en tx i).
{ intros i B;unfold Yj;apply Words;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact S|]]]].
intros Tag;refine(Fund _ a n widths _ _ Len K _);try(rewrite Header by lia;assumption).
apply(YbCA(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End QdaU.
Module QdaV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QZ QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa6 QaN.
Import panProps.
Import Q4J QaX QJ Q2W QnP QWH Qb2c QdaU.
Import Q4s QaXW Qad Qae.
Theorem YlFc {F}(s t:state 64 F)tx records array n be key:code s=Yi ->Yn s array ->w2n array<=w2n Yy ->(n+1)*8<dimword 64 ->Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->YTL s tx records array array n -> (priced_rows s tx/\Yj s tx 0<>panSem.Word(n2w 0) /\YcpV s tx/\Yj s tx 216=panSem.Word(n2w n)) ->follows_route(binding_tail::YbwD)Yn8 s YvF t ->exists k,Ya t(strlit "nkeys")(n2w k) /\k<=8186.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source(q&u& [= <-] &Edge&Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n/\slots ws<=8186/\stored_widths(memory s)records 0 ws/\ forall i,i<n ->w2n(YlR records(n2w i))+8<=w2n array).
{ destruct Source as((p&count&ws&P&Q&Len&Stored&Fund) &Tag& (p2&c2&ws2&P2&Q2&_&_&_& (h&fp&sp& (Heap&_) &_&_&Range) &_) &Slot).
rewrite P in P2;injection P2 as<-;rewrite Q in Q2;injection Q2 as<-.
specialize(Fund Tag);assert(Bound:slots ws<=8186)by lia.
unfold Yj in P;rewrite(proj1 Rows)in P;injection P as<-.
rewrite Slot in Q;injection Q as<-;unfold Yn in Hp;rewrite Hp in Heap;injection Heap as<-.
assert(Cast:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws&Len&Max&Widths&Region).
destruct(Ybwo s u array n C Hp Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
exists(slots ws);split;[|exact Max].
assert(Max0:slots ws<=92274688)by lia.
apply(Yek0 u t tx records array(Yac array(n2w((n+1)*8)))n be key ws);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold YTL in*;rewrite Mem;destruct Rows as(H&R&All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I)as(B&k&Cell&K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End QdaV.
Module QdaW.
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
Import QJ QN QT Qak QaN QD1 Qae ProtectedGlobal.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation price:= (Yfu "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import QWH QZ QdaN Qaa QaXW Q1s QdaU.
Lemma YlFd {F}(en p:state 64 F)tx hp:YcpV en tx ->Yn en hp -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->priced_rows en tx ->priced_rows p tx.
Proof.
intros(b&m&ws&B&M&L&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words(a&n&widths&Base&Num&Len&Rows&Fund).
rewrite Base in B;injection B as<-;rewrite Num in M;injection M as<-.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=216 ->Yj p tx i=Yj en tx i).
{ intros i Bound;unfold Yj;apply Words;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[|exact Fund]]]].
apply(YbCA(memory en));[exact Rows|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End QdaW.
Module QdaX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qar Qay Qat Qaa QZ Qab QU QaP.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import QSG Qg2 Qku QHG QiG Qpl Q0d QUL.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY.
Import QcG6 QcG7 Qb3K Qaz QcG9 QcGA QcG2 QbXm QcG8 Qg2 Q0d QSG QTL QcG4 QoT Qlj QQK QcFq QbV QcG5 Qgs Qbg QaV QcEj QRv QHG Qp8 QUL QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbX Qc0 QZ Qae Qab Qol QiG Qat QaN.
Import Parameters.
Import Qat QG QN QT QJ QQ QY Qae.
Import QHG Qak Qol Qc0 Qaz Qai QcG6 QbV QcGB QcGN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(Yfu "price")YeU(Ydm false)=Some Yf1/\ spine_slot YeU(strlit "tx")(Ydm false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Import QdaN QdaU QcG1.
Theorem YlFe input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->Yhlh e bs pl rows n bo arr/\Ypz e bs bo arr/\ (forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YD bs)+52<=w2n a ->memory e a=memory en a) /\ YU7 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ (YgOL e decoded(fun key=>w2n YG<=w2n key) /\Yhlc e decoded ts) /\2701132496<=w2n decoded/\ priced_rows en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycn _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhmb _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhkz start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhmc input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhlb input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Ydk bo arr) ->Ynn(Yhla bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YHD e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhli e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhlV e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Ydk bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YA,Ydk;lia)Lo After).
apply PriceWords;lia. }
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yym _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YA;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yhlg start e lower M B U P(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yn in H;rewrite(proj1 Ep)in H;injection H as<-.
split;[|split;[change(2701132496<=w2n bs)in Sponge;lia|]].
2:{ assert(TpName:Ya p(strlit "tx")decoded).
{ unfold Ya in Et|-*;rewrite(Yym _ _ _ _ _(strlit "tx")Tail eq_refl)in Et;exact Et. }
destruct(YhlP start en lower decoded M At Te Input Named)as(_&Pre&_).
refine(price_before p en decoded hp Pre(proj1 Ap)_(YlFR start m p decoded M Rm Head TpName)).
intros a Lo Hi;apply PriceWords;[lia|right;lia|exact Hi]. }
exact(Yhlf en e decoded hp next ef esp _(YhlR start en lower decoded M At Te Input Named) (proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End QdaX.
Module QdaY.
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
Import QG QJ Qaf QN QT QU QaN QbXS Q4s.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbc QZ QaX QbE Qc8 Qec QbB QP6 QbXk.
Lemma YlFf {F}(s z:state 64 F)val tx:Ya s(strlit "tx")tx ->evaluate(Yh guestFn_tx_has_access_list,s)=(Some(panSem.Return val),z) ->Yj z tx 0=panSem.Word(n2w 0) ->val=ValWord(n2w 0).
Proof.
intros Name E;unfold guestFn_tx_has_access_list,Yh in E.
rewrite evaluate_eqn in E;cbn[body evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;remember(panLang.Load One(Op Add[Var Local(strlit "tx");panLang.Const(n2w 0)]):exp 64)as arg in E;cbn[eval ValWord]in E.
destruct(eval s arg)as[[[w]| |]|]eqn:R;try discriminate E.
subst arg;destruct(YMu s(strlit "tx")0 w R)as(t&T&Cell).
unfold Ya in Name,T;rewrite Name in T;injection T as<-.
unfold ValWord in E;match type of E with context[negb ?x]=>destruct(negb x)eqn:D end;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold fix_clock in E;cbn beta iota in E.
- injection E as<- <-;intro G;change(Yj s tx 0=panSem.Word(n2w 0))in G;rewrite Cell in G;injection G as ->;vm_compute in D;discriminate D.
- rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as<- <-;intros;reflexivity.
Qed.
Theorem YlFg {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start Yn8 s ->Ya s(strlit "nal")(n2w 0) \/exists tx n,Ya s(strlit "tx")tx/\Ya s(strlit "nal")n/\Yj s tx 216=panSem.Word n/\ Yj s tx 0<>panSem.Word(n2w 0).
Proof.
intros C At;destruct(YeO _ _ _ _ _ _ access_count_route C At)as(en&Seen&b&a& [= <-] &D&f&u& [= <-] &Call&q&last& [= <-] &Edge&_& <-).
pose proof(YJ _ _ C _ _ Seen)as Ce.
pose proof(YgOH _ _ _ _ D)as ->.
destruct(YlU _ _ _ _ _ _ _ _ _ _(proj2 access_count_route) (Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yi)Call)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Eval& ->).
assert(Ne:YgOE<>Yn8)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(YcGP YgOE Yn8 _ _ Ne Edge)as Run.
unfold YgOE in Run;destruct(Yq3 _ _ _ _ Run)as[(w&Test&Non&SetRun)| ->].
- destruct(YcZ _ _ _ _ SetRun)as(v&Read& ->);destruct(Yhi _ _ _ Read)as(n& ->).
destruct(YMu _ _ _ _ Read)as(tx&Tx&Cell).
right;exists tx,n;split;[unfold Ya in Tx|-*;cbn[set_var set_locals locals]in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply YaT|split;[exact Cell|]]].
intro G;change(Yj z tx 0=panSem.Word(n2w 0))in G.
unfold Ya in Tx;cbn[set_var set_locals locals]in Tx;repeat rewrite FLOOKUP_UPDATE in Tx;change(FLOOKUP(locals en)(strlit "tx")=Some(ValWord tx))in Tx.
change(OPT_MMAP(eval(set_var(strlit "nal")(ValWord(n2w 0))en))[Var Local(strlit "tx")]=Some vs)in Args.
assert(Arg:eval(set_var(strlit "nal")(ValWord(n2w 0))en)(Var Local(strlit "tx"))=Some(ValWord tx))by exact Tx.
cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "tx_has_access_list")=Some([(strlit "tx",One)],(Yh guestFn_tx_has_access_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yi),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(V:val=ValWord(n2w 0)).
{ eapply YlFf;[|exact Eval|exact G]. unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
subst val.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as Eq;apply Non;exact(eq_sym Eq).
- left;unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdaY.
Module QdaZ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3f QSE QbX QT QU Qaw QH3 Qpl QtM Qah QaJ QcHx QQ Qai QJ QoC Qab QXx QY QN QG QcI0 QcI4 Qk4 Q7H Q2M QKZ Qc3e QkH QZ QiG.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QUK Q6c QcGL Q97 QSV Q2O.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdOi.
Import Qbs QER QaP Qdr Qah Qai QQ QG QN QJ QY Qae QaT Qau Qat QZ Qab QU ProtectedGlobal Qaw QT QaJ Q7R Q6X QaN QD1 Qku Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QcEs QWH QiY QcGL QcGC Qro QaR.
Import QQK QaX Qby QoC QwN Qk4 Q5u QIY Q4s QVQ Qb13 Qh6 QdaU QdaW QdaX QdaY QbXs QcG1.
Definition funded_count {F}(u:state 64 F) :=exists m,Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\ (0<m ->exists tx,Ya u(strlit "tx")tx/\priced_rows u tx/\Yj u tx 0<>panSem.Word(n2w 0) /\Yj u tx 216=panSem.Word(n2w m)).
Theorem YlFh input ctxt s0 k cut u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Ymx start(cut+1) ->Yfx start(cut+1) ->Yg8 start(cut+1) ->reached QG.entry_call start Yn8 u ->cut+1<=clock u ->Yn u array ->funded_count u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B.
destruct(Ykpl start u M Ru)as(en&mid&e&Ren&Fresh&Way&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(YjM8 input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))as(b&bo&arr&pl&rows&n&bs&ws&Rb&Pl&_&_&Places&Sponge&Cat&St).
pose proof Places as(b2&_&_&_&_&Sw&Low&_&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YIB start en M Ren)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YK9 start init0 M Seen)as(b3&At&ToLoop).
pose proof(Yfl start b b3(proj1 M)Rb At)as<-.
pose proof(Yay _ _ _ _ ToEn).
pose proof(Yay _ _ _ _(YdG _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist&Gap&Span).
pose proof St as(((Cat2&_) &_) &_).
destruct(Ykpk input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)ltac:(pose proof(proj2 Cat2)as((idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&_& (N&_) &_) &_);exact N)Hist Gap)as(Init&Body&Mb&Seed&Sp&BsBo&BoArr&KeyEnd& (KW&RetAt) &Bs88&BeforeKey&KeyBound&Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(proj1(Span iter T R))).
destruct(YlFe input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)as(_&_&_&_&tx&ts&Name&Ne&H&_&Keep& (Keys&Band) &Floor&Price).
assert(Re:reached QG.entry_call start Yee e).
{ eapply reached_trans;[exact Ren|rewrite Yh7X;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YhmV start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)as(Nu&Ku&m&Nal&Size&Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx;split;[exact Nu|split].
- destruct(YhlP start en(cut+1)tx M Ren ltac:(lia)Input Name)as(_&Pre&_).
pose proof(YlFd en e tx ts Pre H Keep Price)as Pe.
pose proof(proj1 Keys)as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
exact(YlFd e u tx old(proj1 Keys)(proj1 Ptr) (fun a _ End=>YgOU start e u a old M Re Tail(proj1 Ptr)End(proj1(proj2 OrdE)))Pe).
- split;[|exact Field].
destruct(YlFg start u(proj1 M)Ru)as[Zero|(t&w&Tx&_&_&Tag)].
+unfold Ya in Zero,Nal;rewrite Nal in Zero;injection Zero as Eq;rewrite N.mod_small in Eq by lia;change(m=0)in Eq;lia.
+unfold Ya in Tx,Nu;rewrite Nu in Tx;injection Tx as<-;exact Tag.
Qed.
End QdaZ.
Module Qdaa.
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
Import QG QJ QQ Qan QaX QU QN QT Qad Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qah Qaw QY QaJ Qol Qan QIY Qb2X Qb2W Qlf Qae Qb16 Qku QiG Qa4 Qb1L QD1 QaN Qai Qlj QA1 Qb2i Qb36 Qcb QGU Qb3K QRL Qb3J QZ Qaa.
Import Parameters.
Import QcFB QdaO.
  Definition YlFi {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart/\w2n te+200<=w2n msg/\ Yj s msg 8=Word te/\(exists h,Yn s h/\w2n msg+176<=w2n h/\w2n YG<=w2n te) /\exists n,Yj s te 152=Word n/\w2n n<=YlFS.
Definition YlFj {F}(e:state 64 F)lower:=forall a,caller_path Yl4 Ykh a Yee e ->lower<=clock a ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\ (forall mv,Yn a mv ->w2n te+200<=w2n mv) /\exists c,Yj a te 152=Word c/\w2n c<=YlFS.
Theorem YlFk {F}(e site:state 64 F)msg first fence:Yn e fence ->YNR site msg fence first ->warming_origin e site msg ->YlFj e(clock site) -> (forall a u,caller_path Yl4 Ykh a Yee e ->Yn a msg -> (forall h,Yn e h ->w2n h<=w2n msg) ->reached Ykh a YQa u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall y,88<=w2n y ->w2n y+8<=w2n msg ->memory u y=memory a y) ->Yeis u(clock site)(fence+n2w 152)%w) ->YlFi site msg fence.
Proof.
intros Hp(top&warm&Hw&_&High&_&Fit&End&_) (a&Path&Visit&M&Ha&Limit&Order&Header&Older&_)Count Read.
destruct(Count a Path(Yay _ _ _ _ Visit))as(te&Hte&Floor&Named&Below&cnt&Z&Size).
unfold Yn in Hte,Hp;rewrite Hp in Hte;injection Hte as<-.
specialize(Below msg Ha).
assert(Cap:w2n msg+176<=scratchStart).
{ change(w2n top<=2952790016)in High;change(w2n msg+176<=2952790016);lia. }
split;[exact Cap|split;[exact Below|split]].
- apply(Header 8(Word fence)ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(Yell a sn s1 msg tab M Ha Limit At Edge Htab)fence Named).
- split;[exists top;split;[exact Hw|split;[lia|exact Floor]]|];exists cnt;split;[|exact Size];unfold Yj in*;apply eq_trans with(memory a(fence+n2w 152)%w);[|exact Z].
apply Older;[rewrite Yo|rewrite Yo|intros u R Send Mem;exact(Read a u Path Ha Order R Send Mem)];change(dimword 64)with 18446744073709551616 in*;change scratchStart with 2952790016 in*;lia.
Qed.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qat Qaa QZ Qab QU Qad Qac QcQ QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qpl QUL.
Import extra.
Import SiteTracker QbJ.
Import QIY QXx Qb2l QcF7 Qw9 QHG QAM QAy Qb2 Qlj QRL Qlf Qb2W Qb2X Qb36 Qb2v QcF8 Qb3K QGU QcFB Qdr Qan QaT Qau Qaa QcQ QaP.
Import Qp8 QUL QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaJ Qak QbX Qc0 Qcb QZ Qae Qad Qab Qol QiG Qat QaN Qa4.
Import Parameters.
Import Qc0 Qak Qol QHG.
Import Qb2v QRL Qat Qcb Qan Qae QG QJ Qa4 QY QaJ Qai QU QN QT QQ Qah Qac QIY Qlf Qb3K Qad QZ QGU QcFX QcFY QcFa QhX.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdaO.
Theorem YlFl input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylp bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e) ->forall pre m site,reached QG.entry_call start Yag pre ->inv pre ->Yj pre bo 24=Yj first bo 24/\Ypz pre bs bo arr ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->caller_path YnH YcO site(Ydm false)m ->lower<=clock site ->inv m ->YeXz bo arr pl rows n bs cells m -> (forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->YU7 e/\YlFj e lower) ->exists msg te,Ya site(strlit "m")msg/\YlFi site msg te.
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YzT input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(YnR input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables Quota.
assert(Mid:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc0.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yei2 start pre m lower bs pl rows n bo arr c M(Yab _ _ _ D)U P ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yo;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykh a YQa u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,Yejl u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(YhkS input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(YelH start e a u bs pl rows n bo arr tx log buf key mv _ M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(Yel2 u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\((forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\ exists e,caller_path YeU Yee e(Ydm false)m/\lower<=clock e/\ inv e/\Yelw e site/\Yelv e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(_&_&_&e&ToE&TimeE&_&Data&AtMessage&_).
destruct(Quota e ToE TimeE)as(RecipientSeed&Count);pose proof Data as((fence&h&Fence&Limit) &_).
destruct(AtMessage fence Fence RecipientSeed)as(msg&YhkU&Named&WarmTables&_&Origin).
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
exists msg,fence;split;[exact Named|].
apply(YlFk e site msg YhkU fence Fence WarmTables Origin).
- intros a PathA TimeA;apply(Count a PathA);lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0&Name0&Pair).
exact(Yejs u key0(clock site)_(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA))Vis)Name0(Pair _)). }
assert(InvE:forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhkR input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152/\YbW site msg 160) /\inv site/\ ((forall e,caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Ypz e bs bo arr) ->Ypz site bs bo arr) /\ exists e,caller_path YeU Yee e(Ydm false)m/\ lower<=clock e/\ Yelw e site/\Yelv e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yab _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhjm e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(Yelu start e a sn s1 mv tab M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qdaa.
Module Qdab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbQU QCX QaI Qag Qjq Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qad Qah QU Q9X Qbt Qaw QoN Qaa QaX Qa4 QjL Qt2 Qgm QdR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY Qbt QaJ Qx5 Qwo Qlf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbQU Qaa QCX QaI Qag Qjq Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qad Qah QU Qaw QBb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbQU Qaa QCX QaI Qag Qjq Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qad Qah QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfx Qdj QaJ QaG QbQX QBb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbQU QCX QaI Qag Qjq Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qad Qah QU Q9X Qaw QoN Qaa QaX Qa4 QjL Qt2 Qgm QdR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbQU QCX QaI Qag Qjq Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qad Qah QU Q9X Qbt Qaw QoN Qaa QaX Qa4 QjL Qt2 Qgm QdR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY Qbt QaJ Qx5 Qwo Qlf QbQX Qdaa.
  Import alignment.
Import Qao QaG Qfx.
Definition heap_ready {F}(s:state 64 F):=exists hp,Yn s hp/\sourceBase<=w2n hp/\w2n hp<=w2n Yy/\aligned 3 hp.
Theorem YlFm {F}(start sc e w o:state 64 F)msg te lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcO sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YlFi sc msg te ->reached YcO sc YhF e ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx o=Yx w ->YlFi o msg te.
Proof.
intros M B U P Rc Time Mc(Sized&Gap&Link& (top&H&Cap&Tl) &cnt&Cell&Size)Entry G0 Route Out.
assert(Reg:Ypy sc msg).
{ apply(Ybdp start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLI start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y15 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypg++[seq_first;conditional_no])YhF e(YrI(strlit "process_message"))w)in Route.
destruct(YG9 _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVy e mid r C Pre)as(_& ->).
pose proof(YecW _ _ _ Tail)as ->.
destruct(YMB e mid YdO top fp sp C Ptr Ord Pre)as(New&_&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
split;[exact Sized|split;[exact Gap|]];split;[unfold Yj;rewrite Mo,Keep,Me;[exact Link|rewrite Yo by(pose proof(w2n_lt top);lia);lia]|].
split;[exists(Yac top(n2w 96));split;[unfold Yn;rewrite Go;exact(proj1 New)|split;[lia|exact Tl]]|].
exists cnt;split;[|exact Size];unfold Yj;rewrite Mo,Keep,Me;[exact Cell|rewrite Yo by(pose proof(w2n_lt top);lia);lia].
Qed.
Theorem YlFn input ctxt s0 k o ls rt t child(depth:state 64 HostMemory.HostMemory)lower msg te:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yx depth=Yx t ->Ya o(strlit "msg")msg ->YlFi o msg te ->Yj depth child 112=Word msg/\YlFi depth msg te/\heap_ready depth.
Proof.
intros D start U P Ro Enter Run Time Same Arg(Sized&Gap&Link& (hp&H&Cap1&Tl) &cnt&Cell&Size).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in*.
assert(V:reached QG.entry_call start YfJ en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(YWU en t _ Run)as Step.
destruct(Y5L start en(lower+1)Map(Yab _ _ _ D)U P V ltac:(lia))as(h&fp&sp& (Ptr&_) &Lo0&Hi0&_&_&_&Al0&_).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
assert(Range:sourceBase<=w2n hp/\w2n hp<=w2n Yy/\aligned 3 hp)by exact(conj Lo0(conj Hi0 Al0)).
destruct(YSU input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg Sized)as(Field&Keep).
assert(C:code o=Yi)by exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Ro).
pose proof(Yap _ _ opening_heap_table(YfJ,set_locals ls(dec_clock o))C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold Yj;rewrite M;exact Field|].
split;[|exists hp;split;[unfold Yn;rewrite G,Heap;exact H|exact Range]].
split;[exact Sized|split;[exact Gap|]];split;[unfold Yj;rewrite M,Keep;[exact Link|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|].
split;[exists hp;split;[unfold Yn;rewrite G,Heap;exact H|split;[exact Cap1|exact Tl]]|].
exists cnt;split;[|exact Size];unfold Yj;rewrite M,Keep;[exact Cell|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
Definition YlFo {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->exists msg te,Ya sc(strlit "m")msg/\YlFi sc msg te.
Definition YlFp {F}(start:state 64 F)lower:=forall w msg,reached QG.entry_call start Yfn w ->lower<=clock w ->Ya w(strlit "msg")msg ->exists te,Yht w msg te.
Theorem YlFq input ctxt s0 k o msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YlFo start lower ->YlFp start lower ->reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->exists te,Yht o msg te \/YlFi o msg te.
Proof.
intros D start U P Invoked Created Ro Time Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yg33 input ctxt s0 k o msg lower D U P Ro Time Name)as[(te&Empty)|(en&w&Path&Same& [Creation|Call])];[exists te;now left| |];pose proof(Yay _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw&Mw&Pw);pose proof(Yay _ _ _ _ Pw).
destruct(Created w msg Rw ltac:(lia)Mw)as(te&Empty).
exists te;left;unfold Yht,Yj;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
- destruct Call as(sc&e&Rc&Mc&Entry&Me&G&Route&Pw).
pose proof(Yay _ _ _ _ Pw);pose proof(YOg _ _ _ _ _ Route);pose proof(Yay _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Invoked sc Rc T)as(m&te&Mm&Q);unfold Ya in Mc,Mm;rewrite Mc in Mm;injection Mm as<-.
exists te;right;exact(YlFm start sc e w o msg te lower M(Yab _ _ _ D)U P Rc T Mc Q Entry G Route Same).
Qed.
Theorem YlFr input ctxt s0 k depth lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YlFo start(lower+1) ->YlFp start(lower+1) ->reached QG.entry_call start Ya0 depth ->lower<=clock depth ->exists ev msg te,YE depth ev/\YH ev/\Yj depth ev 112=Word msg/\(Yht depth msg te \/YlFi depth msg te/\heap_ready depth).
Proof.
intros D start U P Invoked Created At Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg2z start depth C At)as(prep&o&ls&rt&child&t&m&Prep&Path&Same&Ro&Enter&Run& -> &Named&Route).
assert(T:lower<=clock t)by(pose proof(Yay _ _ _ _ Path)as L;change(clock depth<=clock t)in L;lia).
change(Yx depth=Yx t)in Same.
destruct(Y1K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&Fr&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
assert(Active:YE depth child)by(unfold YE;rewrite G;exact Ev).
pose proof(YWU _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
destruct(YlFq input ctxt s0 k o m(lower+1)D U P Invoked Created Ro To Named)as(te& [Empty|Quota]);exists child,m,te;(split;[exact Active|split;[exact Fr|]]).
- destruct(Yd1e input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m te Named Empty)as(Link&Rest).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
split;[unfold Yj in*;rewrite M;exact Link|left;unfold Yht,Yj in*;rewrite M;exact Rest].
- destruct(YlFn input ctxt s0 k o ls rt t child depth lower m te D U P Ro Enter Run T Same Named Quota)as(Link&Q).
split;[exact Link|now right].
Qed.
End Qdab.
Module Qdac.
Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QbV QcK QUT QEl QJ QTC QF2 Qwg QQt Qyc QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QXz Qao.
Import alignment.
Import QSh QcvS Q19 QQt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwg QQ8 Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qcw0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QJq QQ8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 Ql6.
Import Qau QX6 Qcwc Qcwd Qcwe QcxB QcxC Q97 QSh Qcw0 QdR QaX QYQ Qm9 Qh6 QkH Qby QaJ QRf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qyc QcxD QYQ QdR QcW QcxZ Qcx8 Qcwc QcxC Qns QkZ Qau Qcxa QaN QmW Qrq QcxW QcxY QSh Qcxd.
Local Opaque evaluate Yi guestAst.
Import Qcxe Qcxf Qyc QbV Qcxg.
  Theorem YlFs input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ymx start(lower+1) ->Yfx start(lower+1) ->Yg8 start(lower+1) ->forall w msg,reached QG.entry_call start Yfn w ->lower<=clock w ->Ya w(strlit "msg")msg ->exists te,Yht w msg te.
Proof.
intros D start U0 P0 Systems Txs Rest w msg Rw TimeW Mw.
destruct(Ycn _ _ _ U0 P0)as(U&P).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YjN2 start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&mid&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(YjNG c w(path_mapped _ _ _ _ M Rc)Path)as Early.
assert(ToC:reached site sc QcW.creation_body c).
{ exact(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdG _ _ _ _ _ Steps) (reached_trans _ _ _ _ _ _(YdG _ _ _ _ _ Pick)DC))). }
pose proof(Yay _ _ _ _ ToC)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YLy input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YJP input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YCT start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjN6 input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YQw input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y3w input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&Seed&Ln&FeeC&Bag&Before&Reg&_&_).
assert(Origin:Qyc.wrapper_packet_origin start lower QcW.creation_body c msg packet).
{ destruct Src as(site0&ls0&ret0&Re&Ent&Eq&Time&Rem).
exists site0,ls0,ret0;refine(conj Re(conj Ent(conj Eq(conj _ Rem))));lia. }
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
exists fence.
exact(YjNH input ctxt s0 k lower c w bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U0 P0 Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo Origin Rc Room Mc Seed Ln Path TimeW Reg).
Qed.
End Qdac.
Module Qdad.
Import Qae QbJe QaWP QbJa QbJd Qbc Qdt.
Import alignment.
Import Qxh QbE QaX.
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
Import QN QT.
Open Scope N_scope.
Import Qa1 QU QaN Qak Qa4 QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QaD Qfy Qaa QQ Qfv Qbq Qba QZ.
Import Parameters SourceSemantics.
Import Qad Qax QhF Qa2 ProtectedGlobal Qbq.
Import Q6F Q7U QWH Qa6 Qgv QhP QfC Qas Q52 QtE QbJ Q9j Q9z QAo Qbp Qmr QbJY QbJc QxW.
Local Example read_path:prefix_target Y4c[strlit "tx";strlit "lst"]YKq=Some(Seq Y9v(Seq YfjN YfjO)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark Y4c YKq)=true/\ call_global_check heap_key(enabled YbCx)(before_mark Y4c YKq)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match YKq with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq Y9v(Seq YfjN YfjO).
Local Example arr_path:unique_route(spine_route Y4c after_arr)Y4c after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F)arr count:code s=Yi ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->caller_path Y4c at_recipient t YKq s ->Ya t(strlit "arr")arr.
Proof.
intros C L P;pose proof(Y60 _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route Y4c after_arr)YKq s at_recipient t)in Path.
destruct Path as(q&u& [= <-] &Edge&Tail).
assert(A:Ya u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn[eval]in H;rewrite L in H;injection H as<- end;apply YaT. }
unfold Ya;rewrite(YmY _ _ _ _(strlit "arr")u t arr_path eq_refl(YfB _ _ _ _ C Edge)Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F)arr count fields:FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->Ya s(strlit "nfields")fields ->caller_path Y4c at_recipient t YKq s ->count=fields.
Proof.
intros L N P;pose proof(Y60 _ _ _ _ _ P)as Path.
destruct Path as(q&u& [= <-] &Edge&q' &v& [= <-] &Check&Tail).
assert(Names:forall name,name<>strlit "arr" ->FLOOKUP(locals u)name=FLOOKUP(locals s)name).
{ inversion Edge;subst;intros name Ne;cbn[set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
inversion Check;subst;match goal with H:evaluate(If _ _ _,_)=(None,_)|-_=>rename H into Test end.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
rewrite(Names(strlit "lst")ltac:(discriminate)),(Names(strlit "nfields")ltac:(discriminate)),L,N in Test.
destruct(classical_dec(count=fields))as[Eq|Ne];[exact Eq|].
change((if negb(bool_decide((if negb(bool_decide(count=fields))then n2w 1 else n2w 0)= (n2w 0:word 64)))then evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)else evaluate(Skip,u))=(None,v))in Test.
destruct(bool_decide(count=fields))eqn:C in Test;[apply bool_decide_spec in C;contradiction|].
change(evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)=(None,v))in Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test;repeat match type of Test with context[match ?x with _=>_ end]=>destruct x in Test end;discriminate.
Qed.
Local Lemma materialized_args {F}(en:state 64 F)name body pc params sh(p rem:word 64):FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->lookup_code Yi name[ValWord p;ValWord rem]=Some(pc,(params,sh)) ->Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F)args params sh h f sp p rem out:mapped en ->YaH en h f sp ->YbA h f sp ->w2n p+w2n rem<=w2n h ->args=[ValWord p;ValWord rem] ->lookup_code Yi YbAx args=Some(Yh guestFn_rlp_list_to_slices,(params,sh)) ->evaluate(Yh guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->exists count,out=panSem.RStruct[ValWord h;ValWord count] /\Ysv mid h(w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound ->Look Run.
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args(dec_clock en)_ _ _ _ _ p rem Fn Look)as(Par&Length).
exact(Ycls(set_locals params(dec_clock en))mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(Yfu "tx")[strlit "p";strlit "len"]YzL=Some YbCz.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled YbCx)(before_mark(Yfu "tx")YzL)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcFe QcFf QcFh.
Import Q9j Q9z.
  Definition YlFt {F}(t:state 64 F)(tx:word 64):=exists n,Yj t tx 280=panSem.Word n/\w2n n<=YjW 16.
Local Example seed_path:prefix_target YbBi[strlit "tx";strlit "t"] (Seq Y9v(Seq YfjN YfjO))=Some(Seq YXp YbBj).
Proof. vm_compute;reflexivity. Qed.
Theorem YlFu {F}(b fin:state 64 F)ret tx:mapped b ->evaluate(Seq Y9v(Seq YfjN YfjO),b)=(Some(panSem.Return ret),fin) ->Ya b(strlit "tx")tx ->Ya b(strlit "t")(n2w 4) ->YlFt fin tx.
Proof.
intros M Run Tx0 Tag0.
destruct(Yg9 _ _ _ _ seed_path _ _ _ _ _(reached_root _ b)Run)as(branch&last&Path&R&Slots&E).
destruct(Ysm _ _ _ _ _ Path _ _ E)as(exit&Exit&MG);rewrite Run in Exit;injection Exit as<-.
assert(Tx:Ya branch(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Tx0).
assert(Tag:Ya branch(strlit "t")(n2w 4))by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Tag0).
destruct(YaE YXp YbBj branch last ret eq_refl E)as(after&Branch&Tail).
assert(Mb:mapped branch)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YXp eq_refl _ _ _ Branch Logic.I);exact Tx).
destruct(YbC4 _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Branch)(proj1 Mb))Ta Tail)as(Ptr&Saved).
unfold YXp in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
assert(G:eval branch YbBh=Some(ValWord(n2w 1)))by(unfold YbBh;cbn[eval];rewrite Tag;reflexivity).
rewrite G in Branch;change(evaluate(YbBg,branch)=(None,after))in Branch.
destruct(Yhl _ _ _ _ _ _ _ Branch)as(vs&pc&ls&sh&val&mid&fin0&Args&L&Call&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Mu:mapped u)by exact(YI _(set_locals ls(dec_clock branch))_ _ Call Mb).
assert(Tu:Ya u(strlit "tx")tx)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
destruct(YbBk _ _ _ Mu Tu Body)as(cnt&Cell&Size&Room).
exists cnt;split;[|exact Size].
pose proof(f_equal fst MG)as Mem;change(memory fin=memory last)in Mem.
unfold Yj in*;rewrite Mem,Saved;exact Cell.
Qed.
Theorem YlFv {F}(s t:state 64 F)ret:mapped s ->Y7 s ->evaluate(YzL,s)=(Some(panSem.Return ret),t) ->exists b pre tx arr count j,reached YzL s YbD0 b/\reached YzL s Y9v pre/\Ya pre(strlit "tx")tx/\ FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\ Ya pre(strlit "arr")arr/\Ya pre(strlit "k")(n2w j) /\3<=j<=5/\j<w2n count/\(forall p len base,Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx/\w2n tx+400<=w2n arr/\Yfk0 b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->Ysv pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi(tab:word 64),Ysv pre arr(w2n count)lo hi ->hi+7<=w2n tab ->exists key,ret=ValWord tx/\Yj t tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab) /\ (Yj t tx 0=Word(n2w 4) ->lo<=w2n key/\w2n key+27<=w2n tab/\YlFt t tx).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as(First&Second&_&Heap2&_);destruct read_checks as(Third&Heap3).
destruct(Yg9 _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(Ysm _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(Ymf _ _ _ _ R1);apply M|rewrite(YbJ _ _ _ _ R1);apply M]).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAp _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yg9 _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(Ymf _ _ _ _ Rb);apply M|rewrite(YbJ _ _ _ _ Rb);apply M]).
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD1 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yac tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBD(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&BelowSlice) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(Yg9 _ _ _ _ read_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbD1 _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yac h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(Ysm _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ysm _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
  destruct(Ybd _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct Yfjy as(_b&Fields& ->).
destruct(Fields F first b Logic.I Path2)as(nf&Name&NF).
assert(NF2:Ya second(strlit "nfields")nf)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct Yfjx as(_b&Index& ->).
destruct(Index F second pre Logic.I Path3)as(i&Ki&IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _(or_intror(or_introl eq_refl)));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:Ya pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n(proj1 M2));[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+intros src bytes base PS LS Base Pos Bound.
pose proof(Yfk5 _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "p")(or_introl eq_refl));exact PS).
assert(LF:Ya first(strlit "len")bytes)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(YbD1 _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(Yfk9 F first b src bytes M1 PF LF Pos Bound Path2)]].
+intros p rem V1 V2 Range;cbn[extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence)Known Slices)as(num&Num&Rows);injection Num as<-.
apply(Yfjc second pre tx h(w2n n) (Yac h(n2w(w2n n*16)))f sp' _ _ M2 P2 O2);[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(Yfjh pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as(key&Ret&W&Bounds).
pose proof(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold Yj;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(Yhkf pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as((tag&NameTag) &Field&Fixed).
assert(Tsecond:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(Yhkc second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite<-Hp)Path3)as(Header&Local).
assert(TagB:Ya b(strlit "t")tag).
{ unfold Ya in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(Yhka first b tx tag(proj1 M1)Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold Yj in Is4;rewrite EndMem in Is4.
change(Yj last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite Yo by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(Yj b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' &_&W' &Lower&Upper);rewrite W in W';injection W' as<-;split;[exact Lower|split;[exact Upper|]].
destruct(YlFu pre last ret tx Mp End Tp NameTag)as(cnt&Cnt&Size);exists cnt;split;[unfold Yj in*;rewrite EndMem;exact Cnt|exact Size].
Qed.
Theorem YlFw {F}(s t:state 64 F)ret src bytes base:mapped s ->Y7 s ->Ya s(strlit "p")src ->Ya s(strlit "len")bytes ->Yn s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->evaluate(YzL,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord base/\Yj t base 152=panSem.Word key/\ (key=n2w 0 \/w2n src<=w2n key/\w2n key+27<=w2n src+w2n bytes+7) /\ (Yj t base 0=Word(n2w 4) ->w2n src<=w2n key/\YlFt t base).
Proof.
intros M A P L H Pos Fit Run;destruct(YlFv s t ret M A Run)as(b&pre&tx&arr&n&j&_&_&_&_&_&_&_&_&Origin&Cells&Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> &Room&flag&data&sz&tail&Top&Lower&End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _(n2w limit)(Cells data sz V1 V2 ltac:(lia))ltac:(rewrite End,Cast;reflexivity||lia))as(key&Ret&W&Bounds&Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag)as(T1&T2&T3);split;[lia|exact T3]]]];destruct Bounds as[Z|(D&E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
Import Qae QbJe QaWP QbJa QbJd Qbc Qdt.
Import alignment.
Import Qxh QbE QaX.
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
Import QN QT.
Open Scope N_scope.
Import Qa1 QU QaN Qak Qa4 QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QaD Qfy Qaa QQ Qfv Qbq Qba QZ.
Import Parameters SourceSemantics.
Import Qad Qax QhF Qa2 ProtectedGlobal Qbq.
Import Q6F Q7U QWH Qa6 Qgv QhP QfC Qas Q52 QtE QbJ Q9j Q9z QAo Qbp Qmr QbJY QbJc QxW QcFi QcFj.
Theorem YlFx {F}(s t:state 64 F)rv p len base:mapped s ->Y7 s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->w2n p+w2n len<=w2n base ->evaluate(Ym3,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yj t base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7) /\ (Yj t base 0=Word(n2w 4) ->w2n p<=w2n key/\YlFt t base).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YzL,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YzL,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn[extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(ProofBatch0118.QcFj.Yhki(dec_clock caller)_ _ _ _ _ p len Fn L)as(Pin&Lin).
destruct(Aren)as(hp&fp&sp&Ptr&Ord).
assert(Ain:Y7(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(YlFw(set_locals ls(dec_clock caller))child _ p len base M Ain Pin Lin H(Yhkj _ _ _ _ Lin Call)Fit Call).
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ Qak Qa1 Qas QxW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX Qmr QaX QbE.
Import extra.
Import Qan QDM QcFj QcFk QQK QcFl.
Theorem YlFy {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLa u -> (forall iter,reached QG.entry_call start YdM iter ->reached YdM iter YLa u ->YzC iter) ->exists iter p len base key,reached YdM iter YLa u/\reached QG.entry_call start YdM iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\ (Yj u base 0=Word(n2w 4) ->w2n p<=w2n key/\YlFt u base) /\w2n YG<=w2n base/\exists next fp sp,YaH u next fp sp/\YbA next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(QcFl.Yhkp start u M R)as(iter&ls&rv&last&At&Path&Enter&Run&Tx&G&Mem&Dom&I).
destruct(Bounds iter At Path)as(arr&n&j&pl&base&Arr&Ord&J&Rows&Aren&Hp&Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs&Args&L&Tick);destruct(Yhko iter arr n j pl vs Arr Ord J Rows Args)as(p&len& -> &End).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym3,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(ProofBatch0118.QcFj.Yhki(dec_clock iter)_ _ _ _ _ p len Fn L)as(P&Len).
assert(Ain:Y7(set_locals ls(dec_clock iter)))by(destruct Aren as(h&f&sp&Gs&Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(YlFx(set_locals ls(dec_clock iter))last rv p len base Mi Ain P Len Hp ltac:(lia)Run)as(key& -> &Cell&Safe&Typed).
destruct Aren as(old&fp&sp&Ptr&OrdA);unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Rows j J)as(q&bytes&_&_&Low&High).
destruct(Ycpo(set_locals ls(dec_clock iter))last old fp sp _(n2w 0)Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia)Run)as(next&Last&OrdN&Room&_).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold Yj in*;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold YlFt,Yj in*;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold YaH;rewrite G;exact Last|auto].
Qed.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ Qak Qa1 Qas QxW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX Qmr QaX QbE.
Import extra.
Import asm.
Import lemmas.
Import QaJ QcFk QQK QVe QcFo Qan.
Theorem YlFz {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yag en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->Ya en(strlit "tx")tx ->Yj en tx 0=panSem.Word(n2w 4) ->YlFt en tx.
Proof.
intros M R Cut Input Name Is4.
destruct(Ycoj start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(Bounds:forall iter,reached QG.entry_call start YdM iter ->reached YdM iter YLa u ->YzC iter).
{ intros iter Site To;apply Input;[pose proof(Yay _ _ _ _ To);lia|exact Site]. }
destruct(YlFy start u M At Bounds)as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&_&Typed&_).
pose proof(Yhku u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold Ya in Name,Bound;rewrite Name in Bound;injection Bound as<-.
assert(I4:Yj u tx 0=Word(n2w 4))by(unfold Yj in*;rewrite<-Mem;exact Is4).
destruct(proj2(Typed I4))as(cnt&Cnt&Size);exists cnt;split;[unfold Yj in*;rewrite Mem;exact Cnt|exact Size].
Qed.
End Qdad.
Module Qdae.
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
Import QG QJ QQ Qol QN QT Qac QY Qah Qaw QU Qak QUL QRv QaN QD1 Qku QaJ Qai Qae Qan ProtectedGlobal.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation price:= (Yfu "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import QWH QZ QdaN Qaa QaXW Q1s.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qar Qay Qat Qaa QZ Qab QU Qac QaP.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN Qol Qas ProtectedGlobal Qak QD1.
Import QSG Qg2 Qku Q8x Q8y QHG QiG Qpl Q0d QUL Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ Qb7.
Import Qb31 QIY Qb32.
Import QcEz QcFd QcG6 QcG7 Qb3K Qaz QcG9 QcGA QcG2 QbXm QcG8 Qg2 Q0d QSG QTL Q69 QcG4 QcG3 QoT Qlj QQK QcFq QbV QcG5 Qb35 Qgs Qbg QaV QcEj QcF3 Q8z QRv QHG QcEv QbXZ Qp8 QUL QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaJ Qak QbX Qc0 QZ Qae Qab Qol QiG Qat QaN.
Import Parameters.
Import Qat QG QN QT QJ QQ Qac QY Qae.
Import QHG Qak Qol Qc0 Qaz Qai QcG6 QbV QcGB QcGN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdaN QdaU QcG1 QaXW.
Import QdaU QdaX QdaO Qdad.
  Definition YlG0 {F}(s:state 64 F)(tx:word 64):=Yj s tx 0=panSem.Word(n2w 4) ->exists n,Yj s tx 280=panSem.Word n/\w2n n<=YlFS.
Lemma YlG1 {F}(p en:state 64 F)tx hp:YcpV en tx ->Yn en hp -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->w2n tx+400<=w2n hp ->YlFU p tx ->(Yj en tx 0=panSem.Word(n2w 4) ->YlFt en tx) ->YlG0 en tx.
Proof.
intros(a&n&widths&Base&Num&Len&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words Room Fund Seed Is4.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=280 ->Yj p tx i=Yj en tx i).
{ intros i B;unfold Yj;apply Words;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(Seed Is4)as(c&Cell&Size);exists c;split;[exact Cell|].
refine(Fund _ a n widths c _ Size _ _ Len K _);try(rewrite Header by lia;assumption).
apply(YbCA(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
Local Example environment_path_slots:first_before(Yfu "price")YeU(Ydm false)=Some Yf1/\ spine_slot YeU(strlit "tx")(Ydm false)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YlG2 input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->Yhlh e bs pl rows n bo arr/\Ypz e bs bo arr/\ (forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YD bs)+52<=w2n a ->memory e a=memory en a) /\ YU7 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ (YgOL e decoded(fun key=>w2n YG<=w2n key) /\Yhlc e decoded ts) /\2701132496<=w2n decoded/\ (YlG0 en decoded/\forall h,Yn e h ->w2n decoded+400<=w2n h).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycn _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhmb _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhkz start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&Oo&Room) &Al&KR).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhmc input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhlb input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Ydk bo arr) ->Ynn(Yhla bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YHD e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhli e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhlV e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Ydk bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YA,Ydk;lia)Lo After).
apply PriceWords;lia. }
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yym _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YA;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yhlg start e lower M B U P(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yn in H;rewrite(proj1 Ep)in H;injection H as<-.
split;[|split;[change(2701132496<=w2n bs)in Sponge;lia|]].
2:{ assert(TpName:Ya p(strlit "tx")decoded).
{ unfold Ya in Et|-*;rewrite(Yym _ _ _ _ _(strlit "tx")Tail eq_refl)in Et;exact Et. }
destruct(YhlP start en lower decoded M At Te Input Named)as(_&Pre&_).
assert(Low0:2701132496<=w2n decoded)by(change(2701132496<=w2n bs)in Sponge;lia).
assert(Hcap:w2n hp<=2952790016)by(clear -Oo;unfold YbA in Oo;change scratchStart with 2952790016 in Oo;destruct Oo as(? & ? & ? &_);lia).
split;[|intros h1 H1;unfold Yn in H1;rewrite(proj1 Ep)in H1;injection H1 as<-;lia].
refine(YlG1 p en decoded hp Pre(proj1 Ap)_ Room(YlFW start m p decoded M Rm Head TpName _) (YlFz start en lower decoded M At Te Input Named)).
2:{ intros off I;rewrite(proj2(path_mapped _ _ _ _ M Rp));apply(QalW.Ydhv decoded off); [change sourceBase with 2701131776;lia|destruct I as[<-|[<-|[]]];reflexivity|change scratchStart with 2952790016;destruct I as[<-|[<-|[]]];lia|exact Al]. }
intros a Lo Hi;apply PriceWords;[lia|right;lia|exact Hi]. }
exact(Yhlf en e decoded hp next ef esp _(YhlR start en lower decoded M At Te Input Named) (proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End Qdae.
Module Qdaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QZ Qae QN QT QU QQ Qac QJ QbX QaX QVQ QaR Qab Qw9 QiG Qb13 Qlf Qb17 Qaf Qb16 Qb1K Qaq Qb14 QD1 Qb2H QbD Qbf QaN Qb1L.
Import alignment.
Import Qb2I Qaa.
Import SiteTracker QcT Qav Qrd Qad QbD Qdu Qag QaP Qcm QqB Qbb Qan.
Import Q7X Qb2J QA1 Qb2M Qb2K Qb2L Qaj Qb16 Qb13 Qb2H Qbf QD1 Qb14 Qb17 Qb1L Qb1K QaN Qdl Qc4.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QaI Qaj.
Import asm.
Import Qaf QU QhK QaN QaX QZ Qa3 Qa6 Qad Qaj Qaa Qbb QQ QbJ.
Import lemmas.
Import QhC QtE QnV Qh8 Qag QfC Qac QaP Qcm Q2W Qan Qaa QU QaGF.
Import SiteTracker Qws QeN QqW Q7X Qb17 Qb1J Qbc.
Import Qb1K QD1 Qdl Qae Qb1L QbD Qb1M Qb2I Qb2J Qb2K Qb2L Qlf QA1 QHG QiG Qb13 Qb16.
Import extra.
Import QJ Qav QQ QaX QU QN QT Qad Qac Qaq Qaf Qaj Qan Qcm Qlf Qae QiG Qb1L QD1 QaN Qbc Qb2x Qb2y Qb2v Qag Qb14 Qb16 Qaa.
Import Qb2i Qb2K Qb2M Qb2J Qb2I SiteTracker Q2W Qex QcT Qro Qb3e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb2E.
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
Import QU QcGC QcGD QaN Qan Qcm QQ Qae Qad Qaa Q2W Qlf Qro QZ QJ Qaf QN Qrd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGG QdaO.
  Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad:word 64)(X:word 64->Prop)(Rq:(word 64->word_lab 64)->Prop).
Hypothesis Agree:forall m m',(forall a,X a ->m' a=m a) ->Rq m ->Rq m'.
Hypothesis Mt:mapped t.
Hypothesis Ht:Yn t h.
Hypothesis Lt:w2n h<=w2n Yy.
Hypothesis Layout:Yb5 t st pad YG.
Hypothesis Te:Ya t(strlit "te")te0.
Hypothesis Above:forall x,X x ->w2n YG<=w2n x.
Hypothesis Below:forall x,X x ->w2n x+8<=w2n h.
Hypothesis Good:YsZ Yhll t.
Local Abbreviation body:=Y5A.
Local Abbreviation P:=(fun u:state 64 F=>Rq(memory u)).
Lemma slot_same(u v:state 64 F):Yx v=Yx u ->P u ->P v.
Proof. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.
Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof.
destruct listed_checks as(_&_&_&Root&_).
intros R Mk;destruct(YOX _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y6Z p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YBS no_mark Y6Z call_clean_calls _ _ _ _(YJ _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:Y6Z f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(YeL call_mark Y6Z call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaS call_mark Y6Z call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma listed_dest_fresh q f args u y:reached body t q u ->YN q f args ->Y9z f args=Some y ->memb y call_names=true ->exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n Yy.
Proof.
destruct listed_checks as(_&_&_&_&Fw&Fl&_).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->Yedb f=true ->exists hp,Yn s hp/\w2n h<=w2n hp<=w2n Yy).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(YpF Yedl body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(Yaa _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(YeeL body t(w2n h)(proj1 Mt)HA[]q u Fw(fun z I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.
Lemma listed_sponge q u:reached body t q u ->Yb5 u st pad YG.
Proof.
destruct listed_checks as(_&_&_&_&_&_&_&_&K&_).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yaj _ _ Cs body t q u(proj1 Mt)Bs At)as(_&Gs).
destruct(Yaj _ _ Cp body t q u(proj1 Mt)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
  Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybwb keys k.
Proof.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args&B).
rewrite B in Lex.
destruct(Yl2 _ _ _ _ _ _ _ _ Lex)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high); [exact(YI _ _ _ _ Run Mt)|apply YaT|exact Lt|exact Tail].
Qed.
Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->Yhln(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof.
destruct listed_checks as(_&_&_&_&_&_&Root&TeClean&_).
intros R Ft;destruct(YOX _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YBS no_mark clean clean_calls _ _ _ _(YJ _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(YeL Yhln clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaS Yhln clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk.
congruence.
Qed.
Lemma YlG3 q x:Yhln q=true -> (forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->w2n c<193 ->w2n te0+w2n c<dimword 64/\ (w2n te0+w2n c+8<=w2n x \/w2n x<w2n te0+w2n c)) ->forall u r w,reached body t q u ->evaluate(q,u)=(r,w) ->memory w x=memory u x.
Proof. clear Agree Ht Lt Layout Above Below.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_&_&_&Decls).
intros Ts Apart;destruct(Yhlq q Ts)as(c&v& -> &Lc&Vo).
destruct(Apart c v eq_refl Lc)as(Fit&Where).
intros u r w At Run.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(Yjk _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "te")te0)by(unfold Ya in*;rewrite Lte;exact Te).
assert(Off:Yzh(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))by(cbn[Yzh];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(YaeB _ _ _ u te0 Off Tu)as A.
destruct(YcM8 Yhll guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu&_).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _<-;reflexivity].
pose proof(Yhlp u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|reflexivity].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- exact(Yen1 _ _ _ _ W x ltac:(rewrite Ad;lia)).
- exact(YejD _ _ _ _ x W ltac:(rewrite Ad;lia)).
Qed.
Lemma slot_memcpy q args:List.In q Yhlj ->YeeN q=true ->YN q(strlit "memcpy")args ->YcQ body t P q(strlit "memcpy")args.
Proof.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&_&Copies&_).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:Yeeh q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeeh Yhlj))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high& ->).
assert(Ea:args=Qb1M.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(YeeG u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[YeeA map List.In];tauto)Enter Run Flow)as(ret& ->).
destruct(listed_copy_cursor u high At)as(keys&k&Keys&K&Room).
pose proof(proj1(YeeQ _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold YeeM in Sh;destruct(Yee8 d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:Y9z(strlit "memcpy")(d::rest)=Some y)by(unfold Y9z;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(YeeH u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(Yeei u keys k high vs dv nv Keys K Room Av D0 N2)as(Base&Room' &Fit);split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
exact(Agree _ _(fun x I=>Keep x(Below x I))Pu).
Qed.
Lemma slot_keccak q args:YeeN q=true ->YN q(strlit "keccak256")args ->YcQ body t P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(YeeG u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[YeeA map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(YeeQ q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y9z(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(listed_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(YeeI u v _ b ls rt ret st pad X(proj1 Mu)Enter Ks Kp As Ap ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a I;pose proof(Above a I)as Above1;change(w2n YG)with 2701132496 in Above1;lia)ltac:(intros vs o Av N2;rewrite(YeeR u y a1 a2 p vs o Ly Av N2);split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a I;pose proof(Below a I);lia])Run)as Keep.
exact(Agree _ _ Keep Pu).
Qed.
Theorem YlG4: (forall q,List.In q Yhlj ->Yhln q=true ->Yea body t P q) ->spine_ok body t P Yl4 body.
Proof.
intros Stores.
destruct listed_checks as(Check&Only&Shapes&_&_&Fl&_&_&_&_&_&_&Tracked&_).
apply(Yecz body t P slot_same prefix_leaf _ Yl4 _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only Yecs q)eqn:Ro.
+intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(YdA Yecs Yect q Ro u v r(YJ _ _(proj1 Mt)_ _ A)E).
+apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(Yecs f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YJ _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(Yect f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold YejQ in Cal;destruct(YedE f)eqn:Alloc.
*intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f Yed5).
{ unfold YedE in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[Yed5 map List.In];tauto. }
destruct(YedD u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
assert(Tr:Yedl q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YekI]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(YpF Yedl body t u q(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|lia])Rloc Tr)as(hu&Hu&Low&High).
destruct(Yeda u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_&Keep&_).
exact(Agree _ _(fun x I=>Keep x ltac:(pose proof(Below x I);lia))Pu).
*pose proof Shapes as Shq;apply List.forallb_forall with(x:=q)in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem YlG5 a: (forall q,List.In q Yhlj ->Yhln q=true ->Yea body t P q) ->caller_path Yl4 Ykh a YvF t ->P t ->P a.
Proof.
intros Stores Path Pt;pose proof(YlG4 Stores)as Ok.
exact(YeeW body t P Yl4 ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto) (fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)Ykh a _ t Path(reached_root _ _)Ok Pt).
Qed.
End Slots.
Local Example tx_kept:keeps_local(strlit "tx")Y5A&&nobind(strlit "tx")Y5A=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlG6 {F}(t a:state 64 F)h te tx c st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb5 t st pad YG ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+400<=w2n te ->w2n te+200<=w2n h ->YsZ Yhll t ->Yj t tx 280=panSem.Word c ->w2n c<=YlFS ->Yj t te 152=panSem.Word(n2w 0) ->caller_path Yl4 Ykh a YvF t ->exists n,Yj a te 152=panSem.Word n/\w2n n<=YlFS.
Proof.
intros M H Lim Layout Te Tx Low Old Room Good Cell Size Zero Path;set(x:=(te+n2w 152)%w);set(y:=(tx+n2w 280)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply Yo;pose proof(w2n_lt h);lia).
assert(Py:w2n y=w2n tx+280)by(unfold y;apply Yo;pose proof(w2n_lt h);lia).
set(X:=fun b:word 64=>b=x \/b=y).
set(R:=fun m:word 64->word_lab 64=>m y=panSem.Word c/\exists n,m x=panSem.Word n/\w2n n<=YlFS).
assert(Agree:forall m m',(forall b,X b ->m' b=m b) ->R m ->R m').
{ intros m m' E(A&n&B&C);split;[rewrite(E y(or_intror eq_refl));exact A|exists n;rewrite(E x(or_introl eq_refl));auto]. }
assert(Fin:R(memory a)).
{ apply(YlG5 t h st pad X R Agree M H Lim Layout)with(a:=a); [intros b[->| ->];lia|intros b[->| ->];lia| |exact Path|split;[exact Cell|exists(n2w 0);split;[exact Zero|vm_compute;discriminate]]].
intros q InQ Site u r z At Ru Run _.
assert(Ky:memory z y=memory u y).
{ apply(YlG3 t te X R M Te Good q y Site)with(r:=r);[|exact At|exact Run].
intros k v ->Sz;pose proof(w2n_lt h);split;[lia|right;lia]. }
destruct Ru as(Cu&Bound);destruct(Yhm7 q)eqn:Other.
- apply(Agree(memory u));[|split;assumption].
intros b[->| ->];[|exact Ky].
apply(YlG3 t te X R M Te Good q x Site)with(r:=r);[|exact At|exact Run].
intros k v ->Sz;cbn[Yhm7 Yzh]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>Yhln q&&negb(Yhm7 q))Yhlj)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
split;[rewrite Ky;exact Cu|].
pose proof(slot_te_in_root t M _ _ u At eq_refl)as Lr.
pose proof(Yjk _ _ _ _ _ tx_kept Lr)as Ltx.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_).
pose proof(Yjk _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya in*;rewrite Ltx;exact Tx).
assert(Eu:Ya u(strlit "te")te)by(unfold Ya in*;rewrite Lte;exact Te).
destruct r as[r|].
{   destruct Bound as(n&Bx&Bn);exists n;split;[|exact Bn];rewrite<-Bx;f_equal.
unfold copy_count in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u(increment _ _))as[[[ad]| |]|];try(injection Run as _<-;reflexivity).
destruct(eval u _);[|injection Run as _<-;reflexivity].
destruct(mem_stores _ _ _ _);[discriminate Run|injection Run as _<-;reflexivity]. }
destruct(Yhm1 u z Run)as(te' &n&Te' &Read&Store).
unfold Ya in Eu,Te';rewrite Eu in Te';injection Te' as<-.
exists n;split;[exact Store|].
assert(V:memory u y=panSem.Word n).
{ change(eval u(panLang.Load One(increment(strlit "tx")(n2w 280)))=Some(ValWord n))in Read;cbn[eval]in Read.
rewrite(Ybh u _ tx(n2w 280)Tu)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
fold y in Read;destruct(classical_dec _);[|discriminate Read];injection Read as E;destruct(memory u y);congruence. }
rewrite Cu in V;injection V as<-;exact Size. }
exact(proj2 Fin).
Qed.
End Qdaf.
Module Qdag.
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
Import QD1 QRv Qan Qae Qad Qaa Qro QUL QU QcGC Qak SiteTracker QeN Qku QaN QQ QY QJ QZ QN Qlf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGH QcGI QIY QcGJ QbXs QbXr Qb2F Q4s QaX QbXa Qb2O Qfm QG Qai Qac Qlf Q2W Qq7 Qaq QoF Qdn SiteTracker Qav Qd4 Qfa Qc4 QaJ QT.
Import QcGK QdaO Qdae Qdaf.
  Theorem YlG7 {F}(start e a:state 64 F)lower tx te:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YsZ Yo3 e ->YsZ Yhll start ->reached QG.entry_call start Yee e ->caller_path Yl4 Ykh a Yee e ->lower<=clock a ->Ya e(strlit "tx")tx ->Yn e te ->w2n YG<=w2n tx ->w2n tx+400<=w2n te ->YlG0 e tx -> (forall u array,caller_path YEd Yn8 u Yee e ->Yn u array ->exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->Ya a(strlit "te")te/\(forall mv,Yn a mv ->w2n te+200<=w2n mv) /\exists c,Yj a te 152=panSem.Word c/\w2n c<=YlFS.
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Quota Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1&F2&Off&_&_&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&_).
destruct(YwO _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
destruct(YwO _ _ _ _ _ _ _ PU F2)as(t&PT&PA).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YhmJ _ _ _ t Yn8 u Off address_array_route PT)as Route.
destruct(Ybwr start u Yn8 M Base eq_refl Ru)as(array&Hu&_).
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(YhmL start u lower array M Base U P Ru Tu Hu)as(_&Limit).
destruct(Count u array PE Hu)as(n&Nal&Fit).
pose proof(YhmR e u te Me Hte PE)as Teu.
destruct(YgNl start u array M Base Ru Hu)as(te' &Te' &Room).
unfold Ya in Te';rewrite Teu in Te';injection Te' as<-.
destruct(YbxC start e Yee M Base eq_refl Re)as(h0&H0&_&Limit0&Al).
unfold Yn in Hte;rewrite Hte in H0;injection H0 as<-.
assert(Hlim:w2n te<=w2n Yy)by exact Limit0.
pose proof(YhmH e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(YhmN u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht&_&_&End&EndLim).
assert(Tet:Ya t(strlit "te")te)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_&TxS&TeS).
assert(Txt:Ya t(strlit "tx")tx).
{ unfold Ya;rewrite(Yym _ _ _ _ _ _ PT TxS),(Yym _ _ _ _ _ _ PE QbXs.environment_tx_slot);exact Tx. }
assert(Head:forall off,off<=280 ->Yj t tx off=Yj e tx off).
{ intros off Hoff;unfold Yj;set(y:=(tx+n2w off)%w).
assert(Py:w2n y=w2n tx+off)by(unfold y;apply Yo;pose proof(w2n_lt te);lia).
destruct Route as(q&b& [= <-] &Edge&Build).
destruct(Ybwo u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Mb.
rewrite(YejI b t array y Mb Arr ltac:(lia)Build),Mem.
exact(YgOU start e u y te M Re PE Hte ltac:(lia)Hlim). }
pose proof(YejX start e YvF t M Base Re(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(YcM8 Yhll guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold Ya;rewrite(Yym _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_&Closed&_).
assert(NoInit:forall q st args,reached YvF t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaS _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
set(stop:=Yac array(n2w((n+1)*8)))in*.
assert(Ft:Yj9(Ylb(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(YnV YvF t(w2n stop)(proj1 Mt)NoInit(Yfu "m")ExM Marks Pure Ft Ykh a(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h&Hha&Lha&_).
unfold Yn in Ha;rewrite Ha in Hha;injection Hha as<-;lia. }
destruct(classic(Yj e tx 0=panSem.Word(n2w 4)))as[Is4|Tag].
- destruct(Quota Is4)as(c&Cell&Size).
exact(YlG6 t a _ te tx c _ _ Mt Ht EndLim Lay Tet Txt Low Old ltac:(lia)Gt ltac:(rewrite Head by lia;exact Cell)Size Zero PA).
- exists(n2w 0);split;[|vm_compute;discriminate].
exact(YhmB t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low ltac:(lia)ltac:(lia)ltac:(rewrite Head by lia;exact Tag)Zero PA).
Qed.
End Qdag.
Module Qdah.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qat Qaa QZ Qab QU Qad QcQ QaP.
Import panLang.
Import Qaw QT QaJ.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qpl.
Import extra.
Import SiteTracker QbJ.
Import QIY.
Import Qb3K QcGM QcGJ QcGL QcGC Qq7 Qro Qlf QawV QcG4 QoT QQK QcFq QXx QRv Qb2l QHG Qp8 QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbX Qc0 Qcb QZ Qae Qad Qab Qol QiG Qat QaN Qa4.
Import Parameters.
Import Qat QG QN QT QJ QQ QY Qae.
Import QHG Qak Qol Qcb Qc0 Qai QcFF QcGO.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdaO Qdae Qdag Qdaa.
  Theorem YlG8 input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->caller_path Yl4 Ykh a Yee e ->lower<=clock a ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\(forall mv,Yn a mv ->w2n te+200<=w2n mv) /\exists c,Yj a te 152=Word c/\w2n c<=YlFS.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(Yhme input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as((tx&key&te&Tx&_&Floor&Hp&Room&_)&decoded&top&Named&Te&Htop&_&Words&Keys&Band).
unfold Ya in Te;rewrite Tx in Te;injection Te as<-.
assert(Quota:YlG0 e tx/\forall h,Yn e h ->w2n tx+400<=w2n h).
{ destruct(YlG2 input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(_&_&_&_&tx1&ts1&_&Tx1&_&_&_&_&_&Qn&Hq).
unfold Ya in Tx,Tx1;rewrite Tx in Tx1;injection Tx1 as<-.
pose proof(proj1 Band)as Sz;pose proof(w2n_lt top).
assert(K:forall off,off<=280 ->Yj e tx off=Yj en tx off).
{ intros off Hoff;unfold Yj;apply Words;rewrite Yo by lia;lia. }
split;[unfold YlG0;rewrite !K by lia;exact Qn|exact Hq]. }
destruct Quota as(Quota&Hq);specialize(Hq te Hp).
assert(Gs:YsZ Yo3 start)by(change(gl_map Yo3(locals s0));rewrite(YhmW _ _ _ D);apply YcM1).
pose proof(proj1(YcM8 Yo3 guest_sizes_good QG.entry_call start Yee e(proj1 M)eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(YlG7 start e a lower tx te M B U P Ge(YhmX input ctxt s0 k D)Re Way Ta Tx Hp Floor ltac:(lia)Quota).
intros u array Ou H;destruct(YwO _ _ _ _ _ _ _ Way(proj1 lr_checks))as(u' &First&Rest).
pose proof(Y0N _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(YhmV start en e u lower tx top array M B U P Input At ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Named Htop Re Tx(proj1 Keys)Band Words Ou Tu H)as(_&_&naddr&Naddr&Size&_);exists naddr;auto.
Qed.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qat Qaa QZ Qab QU Qad QcQ QaP.
Import panLang.
Import Qaw QT QaJ.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qpl.
Import extra.
Import SiteTracker QbJ.
Import QIY QXx QRv Qb2l QcF7 Qw9 QHG Qb2 QRL Qlf Qb3K QcFB Qdr Qan QaT Qau Qay Qaa QcQ QaP.
Import Qp8 QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbX Qc0 Qcb QZ Qae Qad Qab Qol QiG Qat QaN Qa4.
Import Parameters.
Import Qc0 Qak Qol QHG.
Import QcFF QRL Qat Qan Qae QG QJ Qa4 QY QaJ Qai QU QN QT QQ Qah QIY Qlf Qb3K Qad QZ QiG Qcb.
Import words.
Import asm.
Import QT QN QJ QbX QQ Qai Qc4 Qaa Qak QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QHG Qol Qc0 Qa4 QaN Qak.
Import Qad QZ Qae QN QT QU QQ QG QJ Qak QbX QaX QVQ QY QaR Qab QaJ Qai Qw9 QiG Qcb Q2O QoT QcFF.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qat Qaa QZ Qab QU Qad QcQ QaP.
Import panLang.
Import Qaw QT QaJ.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qpl.
Import extra.
Import SiteTracker QbJ.
Import QIY QXx QRv Qb2l QcF7 Qw9 QHG Qb2 QRL Qlf Qb3K QcFB Qdr Qan QaT Qau Qay Qaa QcQ QaP.
Import Qp8 QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbX Qc0 Qcb QZ Qae Qad Qab Qol QiG Qat QaN Qa4.
Import Parameters.
Import Qc0 Qak Qol QHG.
Import QcFF QRL Qat Qan Qae QG QJ Qa4 QY QaJ Qai QU QN QT QQ Qah QIY Qlf Qb3K Qad QZ QiG Qcb.
Import words.
Import asm.
Import QT QN QJ QbX QQ Qai Qc4 Qaa Qak QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QHG Qol Qc0 Qa4 QaN Qak.
Import Qad QZ Qae QN QT QU QQ QG QJ QaX QVQ QY QaR Qab QaJ Qw9 QiG Q2O QcGM QcGJ QcGL QcGC Qq7 Qro Qlf QawV QcG4.
Import Qak Qol Qcb Qc0 Qai QcFF.
Import Qb3K QoT QcFq QQK QbX QcGP QcGR QcGQ QXx Qb3Y QcGS QcGY QcGa QcFB QcGO QcGh.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qdaa.
Theorem YlG9 input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylp bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygp first bo arr pl rows n bs ws u ->Ygp first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e) ->forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->exists msg te,Ya sc(strlit "m")msg/\YlFi sc msg te.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yh7c start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YevM start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUe start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
refine(YlFl input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables _).
intros e PathE TimeE.
assert(Body1:forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->Ygp first bo arr pl rows n bs ws u ->Ygp first bo arr pl rows n bs ws v)by(intros u v r Ru Ev Tv Gu;exact(Body u v r Ru Ev ltac:(lia)Gu)).
destruct(Yhmw input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init Body1 Spans Mf Seed Low Sponge BsBo BoArr Code en mid e Ren Fresh PathE TimeE)as(_&RS&_&_).
split;[exact RS|intros a Way Ta].
exact(YlG8 input ctxt s0 k first en mid e a lower bs pl rows n bo arr ws D U P Init Body1(fun iter T I=>proj1(Spans iter T I))Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code Way Ta).
Qed.
End Qdah.
Module Qdai.
Import Qc3f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT Qag Qan QaJ QQ Qac QJ QY QN Qak QiG.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaI QY Qab Qak Qac QaJ Qan Qay Qbx QaD Qg1 Qmo Qb2 QbX QdT Qa8 Qce Qdz QeO QiG Qpl QXx Q2O QoT QHv QUc Qk4 QqQ QRO QwK QH3 QtM QFd QcHr Q2n QcHs Q9q QHw QcHx QLg QcCl QbY0 QcCY QcI4 QkH.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdDv Qdah Qdab.
  Theorem YlGA input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhqP eligible start(lower+1) ->YlFo start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yhps input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yehx input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yei0 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9d input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhn3 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YevP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygp b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YO7 b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh7c start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXN start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YX5 input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaj _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydu YoY=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaj _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydu YoY=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjN,b)=(None,bret) ->lower+1<=clock bret -> (Ygp b bo arr pl rows n bs ws b/\Yky b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygp b bo arr pl rows n bs ws bret/\Yky bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjN b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4x input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylm b Yjo h ->evaluate(YgE,h)=(None,hret) ->lower+1<=clock hret -> (Ygp b bo arr pl rows n bs ws h/\Yky h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygp b bo arr pl rows n bs ws hret/\Yky hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjo h YgE h).
{ change(reached(Seq YgE YhP)h YgE h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4x input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yen YfA)init ->lower+1<=clock init ->Ygp b bo arr pl rows n bs ws init/\Yky init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhq8 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yeve b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yevb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp b bo arr pl rows n bs ws init/\Yky init bs bo)by(intros init R;pose proof(JointAt init R(Yevb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhpt start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfl start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yag x ->lower+1<=clock x ->Ygp b bo arr pl rows n bs ws x/\Yky x bs bo).
{ intros x Rx Tx.
exact(Yevd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Ygp b bo arr pl rows n bs ws u ->Ygp b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yevl start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yag pre ->lower+1+1<=clock pre ->Ylp bo arr pl rows n bs(fun c=>c=ws)pre ->Yky pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhpx input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(YlG9 input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem YlGB input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg8 start(lower+1) ->YlFo start(lower+1).
Proof.
intros D start U P Res.
refine(YlGA input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhRD input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgOh Yk3 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhg2 input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhfi Yk3 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qdai.
Module Qdaj.
Import Qat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qa7 Qar Qae Qaa QaT QZ QQ QG QJ Qab QU Qad QT QN Qo9.
Open Scope N_scope.
Import Qdr.
Import alignment.
Import Qca Qab.
Import Parameters SourceSemantics.
Import QaP QbIM Qxe QbJ Qli.
Import asm.
Import panLang.
Import Q1M QbIL Qao Qg9 Qf9.
Import extra.
Import QbIi Qlf Qd0 QbIk Qbf Qat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qa7 Qar Qae Qaa QaT QZ QQ QG QJ Qab QU Qad QT QN Qo9.
Open Scope N_scope.
Import Qdr.
Import alignment.
Import Qca Qab.
Import Parameters SourceSemantics.
Import QaP Qg9 Qf9 Qaz Qlf.
Import list.
Import extra.
Local Opaque evaluate Yi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfx Qaa QZ QaN QJ QG QQ QN QT Qfp QU Qab QaI QZE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QacZ Qbf Q1M Qxe Qae Qad.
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
Import QyQ.
Open Scope N_scope.
Import QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaI Qaz QG.
Import SourceSemantics.
Import Qak QhK Qdu Qbf Qao Qaa.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ QT QN QQ QZ Qxe QFK.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG QaI Qak Qab QQ.
Local Opaque evaluate Yi guestAst.
Import Qca Qar Qjc QaX QdKg QbIn Qao Qdab.
Local Opaque evaluate Yi guestAst.
  Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlGC {F}(s t:state 64 F)tab stop e te Q:mapped s ->Ya s(strlit "written")tab ->Yn s stop ->aligned 3 stop ->w2n stop<=w2n Yy ->YHX s stop tab 20 24 Q ->88<=w2n te ->w2n te+200<=w2n tab ->sourceBase<=w2n tab ->evaluate(Yffx e,s)=(None,t) ->locals t=locals s/\heap_ready t/\(exists h,Yn t h/\w2n stop<=w2n h) /\forall a,YA te 200 a ->memory t a=memory s a.
Proof.
intros M W Hp Al Lim Owned Lt Below Src Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(QbJ.YfC val(eq_sym Shape))as(k& ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(T:Ya en(strlit "t")tab/\Ya en(strlit "key")k/\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T&K&V).
destruct Owned as(ks&ns&ord&half&pos&next&_&Ready& (Nx0&Nx1) &Twice&Min&_&_&_&End).
pose proof Ready as((((TL&NR&ORoom) &KL&KN&_) &_) &_).
pose proof(YHv(w2n stop)en u _ M(ex_intro _ stop(conj Hp(conj(N.le_refl _)Lim)))Body Logic.I)as(h&Ph&Grow&Fit).
pose proof(Y0r en u _ M(ex_intro _ stop(conj Hp Al))Body Logic.I)as(h' &Ph' &Ah).
rewrite Ph in Ph';injection Ph' as<-.
split;[reflexivity|split;[exists h;split;[exact Ph|split;[|split;[exact Fit|exact Ah]]]|split;[exists h;split;[exact Ph|exact Grow]|]]].
{ assert(Tb:w2n tab<=w2n stop)by lia;exact(N.le_trans _ _ _ Src(N.le_trans _ _ _ Tb Grow)). }
intros addr In;refine(Yblh en u tab ks ns ord pos 20 24(2*half)next stop k(n2w 1)rv te 200 M Hp _ Lim _ T K V _ Lt _ _ _ Body addr In);try lia.
- right;split;[unfold Ylf;auto|split;[exact Ready|split;[exact Nx0|split;lia]]].
- unfold YoF,YU;repeat split;left;lia.
Qed.
Lemma YlGD {F}(s t:state 64 F)k sh e q r g:follows_route(declaration_tail::r)(Dec k sh e q)s g t ->exists v,eval s e=Some v/\shape_of v=sh/\follows_route r q(set_var k v s)g t.
Proof. intros(b&u& [= <-] &E&R);inversion E;subst;eauto. Qed.
Lemma YlGE {F}(s t:state 64 F)a b r g:follows_route(seq_second::r)(Seq a b)s g t ->a<>b ->exists mid,evaluate(a,s)=(None,mid) /\follows_route r b mid g t.
Proof. intros(c&u& [= <-] &E&R)Ne;inversion E;subst;[contradiction|eauto]. Qed.
Lemma YlGF {F}(s t:state 64 F)k sh f args q r g ps b0 rt0:follows_route(binding_tail::r)(DecCall k sh f args q)s g t ->code s=Yi ->FLOOKUP Yi f=Some(ps,(b0,rt0)) ->b0<>q ->exists ls rt v mid,QJ.entry_call s f args b0 ls rt/\evaluate(b0,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh/\follows_route r q(set_var k v(set_locals(locals s)mid))g t.
Proof.
intros(c&u& [= <-] &E&R)C D Ne.
assert(Body:forall p ls rt,QJ.entry_call s f args p ls rt ->p=b0).
{ intros p ls rt(vs&_&L&_);exact(Yak _ _ _ _ _ _ _ _ _ C D L). }
inversion E;subst.
- exfalso;match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Body _ _ _ H);congruence end.
- match goal with H:QJ.entry_call _ _ _ ?p _ _|-_=>pose proof(Body _ _ _ H)as X;subst p;eauto 10 end.
Qed.
Lemma YlGG {F}(s t:state 64 F)tab stop te Q:mapped s ->Ya s(strlit "written")tab ->Yn s stop ->aligned 3 stop ->w2n stop<=w2n Yy ->YHX s stop tab 20 24 Q ->88<=w2n te ->w2n te+200<=w2n tab ->sourceBase<=w2n tab ->w2n tab<=w2n stop ->evaluate(YfhF,s)=(None,t) ->locals t=locals s/\heap_ready t/\(exists h,Yn t h/\w2n stop<=w2n h) /\forall a,YA te 200 a ->memory t a=memory s a.
Proof.
intros M W Hp Al Lim Owned Lt Below Src Tb Run.
unfold YfhF in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s QbIk.recipient_guard)as[[[w]| |]|];try discriminate Run.
destruct(bool_decide(w=n2w 0));cbn[negb]in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
split;[reflexivity|split;[exists stop;split;[exact Hp|split;[exact(N.le_trans _ _ _ Src Tb)|auto]]|split;[exists stop;split;[exact Hp|apply N.le_refl]|reflexivity]]].
- exact(YlGC s t tab stop YfhE te Q M W Hp Al Lim Owned Lt Below Src Run).
Qed.
Definition YlGH:=[declaration_tail;declaration_tail;declaration_tail;binding_tail;seq_second;binding_tail;seq_second;binding_tail;declaration_tail].
Definition count_mark(p:prog 64):=match p with|Dec n _(panLang.Load _(Op _[Var _ v;Const c]))_=>bool_decide(n=strlit "n") &&bool_decide(v=strlit "te") && (w2n c=?152)|_=>false end.
Example count_route_checked:unique_route YlGH count_mark Ycy YkeU.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YlGI:=Yh guestFn_u256_is_zero.
Definition Ybly:=Yh guestFn_htab_new.
Example count_bodies:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Ybly,One)) /\ exists ps,FLOOKUP Yi(strlit "u256_is_zero")=Some(ps,(YlGI,One)).
Proof. vm_compute;split;[reflexivity|eexists;reflexivity]. Qed.
Lemma YlGJ te a:w2n te+200<=dimword 64 ->a=(te+n2w 152)%w ->YA te 200 a/\w2n a+8<=w2n te+200.
Proof. intros B ->;unfold YA;rewrite Yo by lia;lia. Qed.
Theorem count_at_site {F}(s u:state 64 F)ev msg te n hp:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=Word msg ->Yj s msg 8=Word te ->Yj s te 152=Word n ->heap_ready s ->Yn s hp ->w2n te+200<=w2n hp ->88<=w2n te ->follows_route YlGH Ycy s YkeU u ->forall w,eval u YkeS=Some(ValWord w) ->w=n.
Proof.
intros M Ev Cm Ct Cn(h&Hp&Src&Lim&Al)Hp' Room Lt Route w Rd.
unfold Yn in Hp,Hp';rewrite Hp in Hp';injection Hp' as ->.
assert(Dw:w2n te+200<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YlGJ te _ Dw eq_refl)as(In&Low).
unfold Yj in Cn.
rewrite written_prefix_shape in Route;unfold YlGH in Route.
destruct(YlGD _ _ _ _ _ _ _ _ Route)as(v1&E1&Sh1&R1);clear Route.
destruct(YfC v1 Sh1)as(m& ->).
destruct(QsY.Yb5F _ _ _ E1)as(a1&A1&_&V1).
assert(a1=(ev+n2w 112)%w).
{ change(eval s(Op asm.Add[Var Global(strlit "ev");Const(n2w 112)])=Some(ValWord a1))in A1.
cbn[eval extra.OPT_MMAP option.OPTION_BIND]in A1;rewrite Ev in A1;cbn in A1;injection A1 as<-;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
subst a1;unfold Yj in Cm;rewrite Cm in V1;injection V1 as<-.
destruct(YlGD _ _ _ _ _ _ _ _ R1)as(v2&E2&Sh2&R2);clear R1.
destruct(YfC v2 Sh2)as(m& ->).
destruct(YJJ _ _ _ _ E2)as(p&Lp&V2).
unfold Ya in Lp;cbn[set_var set_locals locals]in Lp;rewrite FLOOKUP_UPDATE in Lp;injection Lp as<-.
change(Yj s msg 8=Word m)in V2;rewrite Ct in V2;injection V2 as<-.
destruct(YlGD _ _ _ _ _ _ _ _ R2)as(v3&_&_&R3);clear R2.
match type of R3 with follows_route _ _ ?x _ _=>set(s3:=x)in*end.
assert(M3:mapped s3)by exact M.
assert(T3:Ya s3(strlit "te")te).
{ unfold Ya,s3;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct count_bodies as(New&ps&Zero).
destruct(YlGF _ _ _ _ _ _ _ _ _ _ _ _ R3(proj1 M3)New ltac:(vm_compute;discriminate))as(ls&rt&v4&mid&Enter&Run&_&R4);clear R3.
destruct(Yfg1 s3 _ ls rt(proj1 M3)Enter)as(_&K&C).
match type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct(Y4l en mid hp 20 24 4 v4 M Hp Src Lim Al eq_refl K C Run)as(-> &stop&Created).
pose proof(Qhi.YbjK en mid hp _(te+n2w 152)%w M Hp Lim ltac:(lia)Run)as Keep4.
match type of R4 with follows_route _ _ ?x _ _=>set(s4:=x)in*end.
assert(M4:mapped s4)by exact(YI _ en _ _ Run M).
assert(W4:Ya s4(strlit "written")hp)by(unfold Ya,s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T4:Ya s4(strlit "te")te)by(unfold Ya,s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T3).
rewrite written_first_site in R4.
destruct(YlGE _ _ _ _ _ _ R4 ltac:(vm_compute;discriminate))as(s5&First&R5);clear R4.
pose proof Created as(_&Al5& (Grow5&Lim5) &_).
destruct(Yffy s4 s5 hp stop _ M4 W4 Created First)as(G5&L5&H5&Owned&Keep5).
assert(M5:mapped s5)by exact(YI _ s4 _ _ First M4).
rewrite recipient_prefix_shape in R5.
destruct(YlGF _ _ _ _ _ _ _ _ _ _ _ _ R5(proj1 M5)Zero ltac:(vm_compute;discriminate))as(ls6&rt6&v6&mid6& (vs&_&Look&_) &Run6&_&R6);clear R5.
pose proof(Yb2 2 _ zero_reader vs _ ls6 rt6 ltac:(rewrite(proj1 M5)in Look;exact Look) (set_locals ls6(dec_clock s5))mid6 _(proj1 M5)Run6)as Data.
match type of R6 with follows_route _ _ ?x _ _=>set(s6:=x)in*end.
assert(M6:mapped s6)by exact(YI _(set_locals ls6(dec_clock s5))_ _ Run6 M5).
assert(Me6:memory s6=memory s5)by exact(f_equal fst Data).
assert(G6:globals s6=globals s5)by exact(f_equal snd Data).
assert(W6:Ya s6(strlit "written")hp).
{ unfold Ya,s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals s5)(strlit "written")=Some(ValWord hp));rewrite L5;exact W4. }
assert(T6:Ya s6(strlit "te")te).
{ unfold Ya,s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals s5)(strlit "te")=Some(ValWord te));rewrite L5;exact T4. }
assert(H6:Yn s6 stop)by(unfold Yn;rewrite G6;exact H5).
assert(Owned6:YHX s6 stop hp 20 24(Ywa YA5 hp 24)).
{ refine(QaNr.YcTV s5 s6 hp stop _ Owned _ _ _);[| |intros;now rewrite Me6].
- rewrite(proj2 M6),(proj2 M5);reflexivity.
- pose proof(evaluate_invariants _ _ _ _ Run6)as(_&_&B&_);exact B. }
destruct(YlGE _ _ _ _ _ _ R6 ltac:(vm_compute;discriminate))as(s7&Second&R7);clear R6.
destruct(YlGG s6 s7 hp stop te _ M6 W6 H6 Al5 Lim5 Owned6 Lt Room Src ltac:(lia)Second)as(L7&Ready7& (h7&H7&Grow7) &Keep7).
assert(M7:mapped s7)by exact(YI _ s6 _ _ Second M6).
rewrite second_binding_shape in R7.
destruct(YlGF _ _ _ _ _ _ _ _ _ _ _ _ R7(proj1 M7)New ltac:(vm_compute;discriminate))as(ls8&rt8&v8&mid8&_&Run8&_&R8);clear R7.
destruct Ready7 as(h8&H8&_&Lim8&_);unfold Yn in H7,H8;rewrite H7 in H8;injection H8 as<-.
pose proof(Qhi.YbjK(set_locals ls8(dec_clock s7))mid8 h7 _(te+n2w 152)%w M7 H7 Lim8 ltac:(lia)Run8)as Keep8.
match type of R8 with follows_route _ _ ?x _ _=>set(s8:=x)in*end.
assert(T8:Ya s8(strlit "te")te).
{ unfold Ya,s8;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals s7)(strlit "te")=Some(ValWord te));rewrite L7;exact T6. }
change(follows_route[declaration_tail](Dec(strlit "auths")One(panLang.Load One(increment(strlit "te")(n2w 144)))YkeU)s8 YkeU u)in R8.
destruct(YlGD _ _ _ _ _ _ _ _ R8)as(v9&_&_& (_& <-)).
destruct(YJJ _ _ _ _ Rd)as(p&Lp&V).
unfold Ya in Lp,T8;cbn[set_var set_locals locals]in Lp;rewrite FLOOKUP_UPDATE in Lp.
change(FLOOKUP(locals s8)(strlit "te")=Some(ValWord p))in Lp;rewrite T8 in Lp;injection Lp as<-.
change(memory mid8(te+n2w 152)%w=Word w)in V;rewrite Keep8 in V.
change(memory s7(te+n2w 152)%w=Word w)in V;rewrite(Keep7 _ In),Me6,(Keep5(te+n2w 152)%w ltac:(left;lia))in V.
change(memory mid(te+n2w 152)%w=Word w)in V;rewrite Keep4 in V.
change(memory s(te+n2w 152)%w=Word w)in V;rewrite Cn in V;now injection V.
Qed.
End Qdaj.
Module Qdak.
Import Qat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qa7 Qae QaT QZ QQ QG QJ Qab Qac QT QN.
Open Scope N_scope.
Import Qdr.
Import alignment.
Import Qab.
Import Parameters SourceSemantics.
Import QaP Qaq Qxe QbJ.
Import asm.
Import panLang.
Import Qao.
Import extra.
Import Qlf Qat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qa7 Qae QaT QZ QQ QG QJ Qab Qac QT QN.
Open Scope N_scope.
Import Qdr.
Import alignment.
Import Qab.
Import Parameters SourceSemantics.
Import QaP Qlf.
Import list.
Import extra.
Local Opaque evaluate Yi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaq Qcc Qbn Qfx QZ Qdj QaN QJ QG QQ QN QT Qac Qfp Qah Qai Qab QaI QZE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBT QacZ Q6C QcB Qxe Qae.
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
Import QyQ.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qbn QQ Qab.
Local Opaque evaluate.
Import QaI QG.
Import SourceSemantics.
Import Qah Qaq QhK Qac Qdu Qao Qdj Qcc.
Import asm.
Import panLang.
Import Parameters.
Import Qah.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdj QJ QT QN QQ QZ Qxe Qcc QFK.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QBT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdj QcB Qaq QaV QaI Qab QQ.
Local Opaque evaluate Yi guestAst.
Import QaX QdKg QbOe Q6C Qcc Qao QdaO Qdab.
Local Opaque evaluate Yi guestAst.
Import QaV QcB Qby QG Qdaj.
  Definition YlGK:=[seq_second;declaration_tail;declaration_tail;seq_first;conditional_yes;seq_first].
Definition YlGL:prog 64:=Call(Some(None,None))(strlit "set_delegation")[].
Example delegation_call_checked:unique_route YlGK Yd1h Ya0 YlGL/\ YeI Yd1h QG.entry_call=[YlGL].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlGM {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ycy en ->exists depth,reached QG.entry_call start Ya0 depth/\reached Ya0 depth Ycy en.
Proof.
intros C At;destruct delegation_body_origin as(Decl&Parents);destruct delegation_call_checked as(Way&Only).
destruct(Ygd Yf9X(fun _=>false)Yfz7 Decl Parents QG.entry_call start en Ycy C eq_refl eq_refl At eq_refl)as(site&caller&Prior&Edge& [No|(f&args&ls&rt&Tag&Here&Call&Eq)]);[discriminate No|].
assert(Inv:Yd1h site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Tag).
pose proof(Yc3 _ _ _ _ _ C Prior Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct(YeO _ _ _ _ start caller Way C Prior)as(depth&Rd&Steps).
exists depth;split;[exact Rd|].
exact(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Steps)Edge).
Qed.
Theorem YlGN input ctxt s0 k lower u w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YlFo start(lower+1) ->YlFp start(lower+1) ->reached QG.entry_call start YkeU u ->lower<=clock u ->eval u YkeS=Some(ValWord w) ->w2n w<=YlFS.
Proof.
intros D start U P Invoked Created At Time Rd.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YeO _ _ _ _ start u count_route_checked(proj1 M)At)as(en&Ren&Route).
pose proof(QaJ.Yay _ _ _ _(YdG _ _ _ _ _ Route))as T1.
destruct(YlGM start en(proj1 M)Ren)as(depth&Rdepth&Tail).
pose proof(QaJ.Yay _ _ _ _ Tail)as T2.
destruct(YlFr input ctxt s0 k depth lower D U P Invoked Created Rdepth ltac:(lia))as(ev&msg&te&Active&Frame&Cm&Cases).
pose proof(path_mapped _ _ _ _ M Rdepth)as Md.
assert(Cells:Yd4 ev)by(apply Ylw;rewrite<-(proj2 Md);apply(Qbn.Ycm depth ev _ Md Frame);[lia|reflexivity|lia|reflexivity]).
destruct Cases as[(_&_&Ct&Zero)|((Sized&Gap&Ct& (h&Hp&Room&Low) &n&Cn&Size) &Ready)].
- exfalso;destruct(Yf9Z depth en ev msg Md Active Cells Cm Tail)as(te' &c&T' &C' &Ne).
rewrite Ct in T';injection T' as<-;rewrite Zero in C';injection C' as<-;exact(Ne eq_refl).
- pose proof(Yfz8 depth en(proj1 Md)Tail)as Same.
pose proof(f_equal fst Same:memory en=memory depth)as Me;pose proof(f_equal snd Same:globals en=globals depth)as Ge.
assert(R2:heap_ready en).
{ destruct Ready as(h0&H0&Rest);exists h0;split;[unfold Yn in*;rewrite Ge;exact H0|exact Rest]. }
rewrite(count_at_site en u ev msg te n h(path_mapped _ _ _ _ M Ren)ltac:(rewrite Ge;exact Active)ltac:(unfold Yj in*;rewrite Me;exact Cm)ltac:(unfold Yj in*;rewrite Me;exact Ct)ltac:(unfold Yj in*;rewrite Me;exact Cn)R2 ltac:(unfold Yn in*;rewrite Ge;exact Hp)ltac:(lia)ltac:(change(w2n Qan.YG)with 2701132496 in Low;lia)Route w Rd);exact Size.
Qed.
End Qdak.
Module Qdal.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qau Qa7 QaP QaN QJ Qab Qw9 QiG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qtm Qmi QzZ Qaw QMq QSE Que QbV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QaN QcU QJ Qab Qaw Qtm Q7A QHI QBQ Que QUF Qfg.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QG QJ QaT Qau Qat Qab ProtectedGlobal Qaw QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QcN QcO Qdq Qfe Qu7 QcH Qb6 QbV QUF QdOm QdOn.
Open Scope N_scope.
Import QdKg QdaO Qdac Qdai Qdak.
  Definition YlGO(start:state 64 HostMemory.HostMemory):=forall s w,reached QG.entry_call start YkeU s ->eval s YkeS=Some(ValWord w) ->w2n w<=YlFS.
Theorem YlGP:covered_starts(fun _ _ s0 k=>YlGO(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k+2);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(YwP input ctxt s0(k+2) (0+1+1)D U1 P1 Seeds1)as Systems1.
intros s w Rs Rd.
refine(YlGN input ctxt s0(k+2) (0+1) (YdX 2 s)w D U1 P1 _ _(Yju 2 _ _ _ _ Rs)_ Rd).
- exact(YlGB input ctxt s0(k+2) (0+1)D U1 P1 Rest).
- intros x msg Rx Tx Nx;exact(YlFs input ctxt s0(k+2) (0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx).
- change(0+1<=clock s+2);lia.
Qed.
End Qdal.
Module Qdam.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QbP QQ.
Import SourceSemantics.
Import Qfy.
Import QaO Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qap QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import QQ Qap QaA QbQ QbP FrameIterationWork QJ QbY.
Import Qa5j QdKg QaN QU QmH Qfy QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qc6 QcL Qwz.
Open Scope N_scope.
Import Q7q QHh QdXA QdXB.
Local Opaque evaluate source_work.
Import QdXC.
  Section Split.
Context {F:Type}.
Variables C hi:N.
Variable slot:mlstring.
Variable root:prog 64.
Variable start:state 64 F.
Lemma bank_recover key args rest a y:let f:=strlit "recover_authority" in let test:=Cmp NotEqual(Var Local key)(panLang.Const(n2w 0))in let q:=If test rest panLang.Skip in key<>slot ->Yb0 root start Yk6 a ->YbF C root start rest y ->bank C hi slot root start(DecCall key One f args q) (YF(DecCall key One f args q)+(a+(y+hi-C*24)+(YF q+1))).
Proof.
intros f test q Ne P Q s Re M H Zs r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(body=Yk6)as ->.
{ unfold lookup_code in L;rewrite(proj1 M)in L;change(FLOOKUP Yi f)with(FLOOKUP Yi(strlit "recover_authority"))in L;rewrite recovery_entry in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(entry:=set_locals ls(dec_clock s))in*.
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key One f args q s Yk6 ls rt En))as Rb.
pose proof(Ys1 C root start Yk6 a recovery_floor P entry Rb M H)as Bd.
destruct(evaluate(Yk6,entry))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF Yk6 entry)as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);pose proof(P entry o z j Rb M B Good J)as Flat;change(room entry)with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|split;[try discriminate;intros _;exact(Y eq_refl)|discriminate]]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
match type of W with context[source_work _ q ?e0] =>set(next:=e0)in*end.
assert(Zn:Ya next slot(n2w 0))by exact(YlB1 slot(set_locals(locals s)z)key v Ne Zs).
assert(Kn:FLOOKUP(locals next)key=Some v)by(unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity]).
destruct v as[[w]|fs|nm fs];cbn[shape_of]in S1;try discriminate S1.
assert(Reach:reached root start q next)by exact(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)).
destruct(YaD YF q next)as[h Hw];rewrite Hw in W.
destruct(evaluate(q,next))as[o2 y0]eqn:Qe;injection E as<- <-;injection W as<-.
pose proof(evaluate_eqn q next)as Q1;rewrite Qe in Q1;unfold q in Q1;cbn[evaluate_body]in Q1.
assert(T0:eval next test=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1))).
{ unfold test;cbn[eval];rewrite Kn;cbn;destruct(bool_decide(w=n2w 0))eqn:Bw;[apply bool_decide_spec in Bw;subst w|];cbn;rewrite ?Bw;reflexivity. }
rewrite T0 in Q1.
unfold q in Hw;rewrite YaW in Hw;cbn[work_layer]in Hw;rewrite T0 in Hw;rewrite<-?YaW in Hw.
destruct(bool_decide(w=n2w 0))eqn:Bw.
- cbn in Q1,Hw;rewrite evaluate_eqn in Q1;cbn[evaluate_body]in Q1;injection Q1 as -> ->.
injection Hw as<-.
split;[lazymatch goal with|-_+owed C _ ?w<=_=>change(owed C None w)with(C*room z)end;change(YF q)with 4;lia|split;[intros _;exact(Y eq_refl)|intros _;left]].
exact(YlB2 slot next key _ Ne Zn).
- assert(N1:bool_decide((n2w 1:word 64)=n2w 0)=false)by(vm_compute;reflexivity).
cbv beta iota in Q1,Hw,T0;try match type of Q1 with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Q1;cbn[negb]in Q1 end;try match type of Hw with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Hw;cbn[negb]in Hw end.
assert(Edge:reached root start rest next).
{ pose proof(branch_run test rest panLang.Skip next(n2w 1)T0)as Br;match type of Br with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Br;cbn[negb]in Br end;exact(reached_child _ _ _ _ _ _ Reach Br). }
destruct(YaD YF rest next)as[j2 J2];rewrite J2 in Hw;assert(Hh:h=4+j2)by(change(Some(4+j2)=Some h)in Hw;clear -Hw;congruence);clear Hw;subst h.
destruct(Q next Edge Mz(Y eq_refl)o2 y0 j2(eq_sym Q1)good J2)as(X2&Y2).
assert(W0:ValWord w<>ValWord(n2w 0))by(intro Bad;injection Bad as Bad;pose proof(proj2(bool_decide_spec(w=n2w 0))Bad)as Bt;congruence).
pose proof(YlAz entry z(ValWord w)M H B W0)as Took;change(room entry)with(room s)in Took.
assert(Mul:C*room z+C*24<=C*room s)by(rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact Took).
change(room next)with(room z)in X2.
split;[lazymatch goal with|-_+owed C _ ?w0<=_=>change(owed C o2 w0)with(owed C o2 y0)end;try(change(YF q)with 4);lia|split;[exact Y2|intros ->;right]].
cbn[owed resumes]in X2;lazymatch goal with|-_+C*room ?w0<=_=>change(room w0)with(room y0)end;try(change(YF q)with 4);lia.
Qed.
End Split.
Local Abbreviation slot:=(strlit "authority").
Section Alternate.
Variable quote:prog 64 ->option N.
Definition cheap_item C m:option N:=match YaN m(strlit "u256_is_zero"),YaN m(strlit "u256_fits_word"),YaN m(strlit "recover_authority")with Some z,Some w,Some v=>match YlB9 C m check_one,YlB9 C m YlB6,quote recovered,quote closing,YlB9 C m advance with Some a,Some b,Some y,Some hi,Some s=>Some(60+z+w+v+a+b+s+(y+hi-C*24)) |_,_,_,_,_=>None end|_,_,_=>None end.
Definition low_rate C m:option N:=match cheap_item C m with None=>None|Some n=>paid_quote C(Yx3 m) (YaN m) (Ykgp C m) (loop_mark(YF YLk+(YF YLk+n)*YjW 120))60 YXM end.
Local Opaque Yqd sharp_rows Yfb Yi paid_quote.
Example flat_floors:floor_ok(Yh guestFn_u256_is_zero)=true/\floor_ok(Yh guestFn_u256_fits_word)=true.
Proof. split;vm_compute;reflexivity. Qed.
Example flat_decls:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_is_zero"))=Some(Yh guestFn_u256_is_zero) /\ option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "u256_fits_word"))=Some(Yh guestFn_u256_fits_word).
Proof. split;vm_compute;reflexivity. Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:YoP.
Hypothesis Env:Yik root start(YaN m).
Lemma part_ok p n:YlB9 C m p=Some n ->YbF C root start p n.
Proof.
intro Q;unfold YlB9 in Q.
assert(N0:forall q j,List.In(q,j) (marked_regions no_mark p) ->YbF C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(Yx3 m) (YaN m) (Ykgp C m)no_mark root start(Y8g root start m Env)Env(Ykgu root start C m Env)60%nat p n N0 Q).
Qed.
Lemma flat_callee f body n:option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some body ->floor_ok body=true ->YaN m f=Some n ->forall ps b rt,FLOOKUP Yi f=Some(ps,(b,rt)) ->YbF C root start b n.
Proof.
intros D Fl Q ps b rt L;pose proof L as L0;rewrite L in D;injection D as ->;exact(Ys1 C root start body n Fl(Env f ps body rt n L0 Q)).
Qed.
Hypothesis Pay:forall p n,quote p=Some n ->YbF C root start p n.
Lemma cheap_item_ok n:cheap_item C m=Some n ->YbF C root start Yza n.
Proof.
unfold cheap_item;intro Q.
repeat match type of Q with match ?o with Some _=>_|None=>_ end=_=>let E:=fresh "E" in destruct o eqn:E;[|discriminate Q]end.
destruct Ybkc as(S1&S2&S3&S4&S5);destruct item_strides as(T1&T2&T3).
set(hi:=n6)in*.
assert(Tail:YlB0 C slot root start closing(1+(YF(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)+(1+0)+n7))).
{ rewrite S5;refine(zero_seq C slot root start _ _ _ _ _ _ _);[rewrite S5 in T3;exact T3|exact(zero_guard C slot root start commits 0)|exact(YlB4 C slot root start _ _(part_ok _ _ E6))]. }
pose proof(bank_recover C hi slot root start(strlit "rec")ej recovered n2 n5 ltac:(discriminate) (Env _ _ _ _ _ recovery_entry E1)(Pay _ _ E4))as Rec.
pose proof(YlB5 C hi slot root start eh _ _ _ _ Rec(YlB3 C hi slot root start))as Rec2.
pose proof(YlB5 C hi slot root start eg _ _ _ _ Rec2(YlB3 C hi slot root start))as Rec3.
rewrite<-S4 in Rec3.
pose proof(bank_seq C hi slot root start _ _ _ _ Rec3 Tail(Pay _ _ E5))as Q3.
pose proof(zero_seq C slot root start _ _ _ _ T2(YlB4 C slot root start _ _(part_ok _ _ E3))Q3)as Q2.
pose proof(zero_seq C slot root start _ _ _ _ T1(YlB4 C slot root start _ _(part_ok _ _ E2))Q2)as Q1.
rewrite<-S3 in Q1.
pose proof(zero_dec C slot root start(strlit "cid_ok")One ei _ _ ltac:(discriminate)Q1)as Q0.
pose proof(zero_bind C slot root start(strlit "cfit")One(strlit "u256_fits_word")ee _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj2 flat_decls)(proj2 flat_floors)E0)Q0)as P3.
pose proof(zero_bind C slot root start(strlit "cz")One(strlit "u256_is_zero")ed _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj1 flat_decls)(proj1 flat_floors)E)P3)as P2.
pose proof(zero_dec C slot root start(strlit "cid")eb ec _ _ ltac:(discriminate)P2)as P1.
pose proof(zero_open C slot root start One _ _ _ eq_refl P1)as P0;cbv zeta in P0;rewrite<-S2 in P0.
pose proof(paid_dec C root start(strlit "auth")One ea _ _ P0)as Pa;rewrite<-S1 in Pa.
refine(YZT C root start _ _ _ Pa _).
match type of Q with Some ?x=Some _=>assert(Qn:x=n)by(clear -Q;congruence)end;rewrite<-Qn;clear.
repeat match goal with|-context[YF ?p]=>let v:=eval vm_compute in(YF p)in change(YF p)with v end.
lia.
Qed.
End Low.
End Alternate.
Import QdaP.
Section Quote.
Variable quote:prog 64 ->option N.
Definition capped_rate C m cap:option N:=match cheap_item quote C m with None=>None|Some n=>paid_quote C(Yx3 m)(YaN m)(Ykgp C m)(cap_mark(capped_price n cap))60 YXM end.
Local Opaque YXM.
Theorem capped_rate_ok {F} root(start:state 64 F)C m cap n:Yik root start(YaN m) -> (forall p k,quote p=Some k ->YbF C root start p k) -> (forall s w,reached root start YkeU s ->eval s YkeS=Some(ValWord w) ->w2n w<=cap) ->capped_rate C m cap=Some n ->YbF C root start(Yh guestFn_set_delegation)n.
Proof.
intros Env Parts Cap Q;unfold capped_rate in Q;destruct(cheap_item quote C m)as[k|]eqn:I;[|discriminate Q].
pose proof(cheap_item_ok quote root start C m Env Parts k I)as Item.
assert(N1:forall q j,List.In(q,j)(marked_regions(cap_mark(capped_price k cap))YXM) ->YbF C root start q j).
{ intros q j In;rewrite cap_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(count_site_paid C root start k cap Item Cap). }
exact(paid_quote_ok C(Yx3 m)(YaN m)(Ykgp C m)(cap_mark(capped_price k cap))root start(Y8g root start m Env)Env(Ykgu root start C m Env)60%nat YXM n N1 Q).
Qed.
End Quote.
End Qdam.
Module Qdan.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY QY.
Open Scope N_scope.
Import QJ QY QBV.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import QGX QJl QcN QcO Qta Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 QHt.
Local Opaque grow YiY Yb8 known Yff.
Import QNz QdZo.
Import ListNotations.
Import QcL Qki QsT QdUC QdaH QdZR QdaG Qx7 QkB QdaJ QdaO QdaP Qdal Qdam.
  Local Opaque capped_rate.
Definition capped_flat:N:=Eval vm_compute in match capped_rate auth_walk auth_byte YlFI YlFS with Some n=>n|None=>0 end.
Print capped_flat.
Lemma capped_checked:Yei(capped_rate auth_walk auth_byte YlFI YlFS)capped_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem capped_delegation:YkhX ->covered_starts(fun _ _ s0 k=>YbF auth_byte QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)capped_flat).
Proof.
pose proof capped_checked as Q;intro O;refine(Ybn _ _ _(Yae _ _ YlGP(Yae _ _ O Yl5K)));intros input ctxt s0 k(Count&G&Clear)s At.
assert(Gm:List.Forall(Ya9(Yh guestFn_set_delegation)s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(Ya9(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(QdUh.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Env:Yik(Yh guestFn_set_delegation)s(YaN YlFI)).
{ refine(QkB.put_given _ _ _(strlit "recover_authority",YlDy) (Ykej _ _ _(YHA(Yh guestFn_set_delegation)s YlO Gm))_).
refine(Yeq _ _ "recover_authority" _ _ _(YdP _ _ _ _(YlFH _)));vm_compute;reflexivity. }
assert(Rb:List.Forall(Ycq lean_rate(Yh guestFn_set_delegation)s)base_rates).
{ unfold base_rates;apply Ynw;[exact(Yi1 _ _ _ Ge)|apply YjR|].
constructor.
- intros ps body sh D sx vs Re M H _ _ _.
assert(E:body=Yh guestFn_htab_set)by exact(f_equal body_of(eq_trans(eq_sym D)QdXd.set_declared)). subst body.
exact(Ys1 lean_rate _ _(Yh guestFn_htab_set)_ ltac:(vm_compute;reflexivity)(YdP _ _ _ _(QdVM.YVW _))sx Re M H).
- constructor;[|constructor;[exact(QdZv.better_entry _ _ Ge)|constructor]].
intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Ys1 lean_rate _ _(Yh guestFn_get_code)_ ltac:(vm_compute;reflexivity)(YdP _ _ _ _ QdaE.code_budget)sx Re M H). }
assert(Bw:forall p n,base_walk p=Some n ->YbF lean_rate(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold base_walk in W;exact(QiX.walk_ok lean_rate _ Yfb _ _ _(Yi1 _ _ _ Ge) (YjR _ _)Rb 200%nat p[]n z W Re M H(Qfc.knows_none _ z)). }
assert(Rs:List.Forall(Ycq lean_rate(Yh guestFn_set_delegation)s)auth_rates).
{ constructor;[|constructor;[|exact Rb]];intros ps body sh D sx vs Re M H _ _ _;cbn[fst snd]in*.
- assert(E:body=Yh guestFn_set_code)by exact(eq_trans(f_equal body_of(eq_sym D))code_code);subst body.
exact(QdaF.YlF9 lean_rate _ _ _ _(fun ps0 b0 rt0 D0=>Env _ _ _ _ _ D0 alloc_checked)(Bw _ _ tail_checked)sx Re M H).
- assert(E:body=Yh guestFn_increment_nonce)by exact(eq_trans(f_equal body_of(eq_sym D))nonce_code);subst body.
refine(QdaF.YlFA lean_rate _ _ account_price _ _ _(QHh.Y8g _ _ _ Env _ _ copy_checked)(Bw _ _ nonce_checked)sx Re M H).
intros ps0 b0 rt0 D0;assert(E0:b0=Yh guestFn_get_account)by exact(eq_trans(f_equal body_of(eq_sym D0))account_code);subst b0;exact(Bw _ _ account_checked). }
refine(capped_rate_ok auth_walk(Yh guestFn_set_delegation)s auth_byte YlFI YlFS _ _ _ _(YeG _ _ Q)s(reached_root _ _)).
- exact Env.
- intros p n W z Re M H;unfold auth_walk in W;exact(QiX.walk_ok lean_rate _ Yfb _ _ _(Yi1 _ _ _ Ge) (YjR _ _)Rs 200%nat p[]n z W Re M H(Qfc.knows_none _ z)).
- intros z w Rz Rd;exact(Count z w(reached_trans _ _ _ _ _ _ At Rz)Rd).
Qed.
End Qdan.
Module Qdao.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIH QJd Qbg QaI QXw.
Lemma YlGQ {F} outside mark p(sys s t:state 64 F):forallb(YaG mark outside)(functions guestAst)=true ->forallb(YaG(fun q=>negb(separated mark outside q))(outside_names YB6))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark outside q))(outside_names YB6)(Yh guestFn_process_transaction)=true ->mark p=true ->code sys=Yi ->reached(Yh guestFn_process_transaction)sys p s ->reached(Yh guestFn_process_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaS(fun q=>negb(separated mark outside q)) (outside_names YB6)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdYv mark outside Closed root sys p s(YVr mark outside Closed root sys p s C Safe A Live)Hit C p t(YVr mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Import QaI.
End Qdao.
Module Qdap.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIH QJd Qbg QXw Qbt Qak QaI Qdao.
Definition YlGR(p:prog 64):=match p with|Seq panLang.Skip(DecCall k One f _(Seq _(Dec j One _ _)))=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(j=strlit "frame") |_=>false end.
Definition outside_process:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YB6).
Definition YlGS:=outside_names(map strlit["process_message_call";"process_unchecked_system_transaction"]++YB6).
Example wrapper_tables:forallb(YaG YlGR YlGS)(functions guestAst)=true/\ forallb(YaG(fun q=>negb(separated YlGR YlGS q))(outside_names YB6))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated YlGR YlGS q))(outside_names YB6)Yag=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlGT {F}(sys s t:state 64 F):code sys=Yi ->reached Yag sys Ybe s ->reached Yag sys Ybe t ->s=t.
Proof. destruct wrapper_tables as(A&B&C);exact(YlGQ YlGS YlGR Ybe sys s t A B C eq_refl). Qed.
End Qdap.
Module Qdaq.
Import Qaa Q4f.
Import QhC QtE Qba QeA QbE Qgm QGw QCu QnV QcW QY.
Import Qwo Qby QGc Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaI QG Qak.
Import asm.
Import Qaf QU QhK QaN QcW QdR QaX QZ Qa3 Qa6 Qgm Qbb QQ Qbt QbJ QoN QjL Qba Q4f Qaa Qwo Qco6.
Import Qa4 QHf.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN QQ Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaI Qba Qaf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qwo Qy8 QGc Qby QdR QcT8 Qac Qa3 Qbt Qa4 QU QHf Qfg QcoG QcTC QcoH.
Open Scope N_scope.
Import ListNotations.
Import QAO Qcy8 Qwo Qco6 Qgm QaX.
Local Opaque evaluate Yi guestAst.
Import QI3 Qdap.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yag sys).
Hypothesis Sources:Ybdr start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcO u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YOR start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")ptr ->YY2 s ptr.
Proof. intros T R N;exact(proj1(Yj0X start s ptr lower Map Sources(fun z=>Warm z ptr)T(YOM _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yag sys YhF wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=Ybk s msg 40=Ybk wrapper base 40.
Lemma route_low s ptr:lower<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlGT _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")msg ->YY2 s msg/\low s msg) ->reached Yag sys(YrI(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypg++[seq_first;conditional_no])YhF entry(YrI(strlit "process_message"))last)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(YVy entry u p C Prefix)as(Slot& ->);apply YbSA in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypy entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd61 entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybk,Yj in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")m ->YY2 s m) ->reached Yag sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yag sys YhF en/\Ya en(strlit "msg")msg/\Yj last msg 40=Yj en msg 40.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YOM _ _ Top _ _ At0)as At.
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypg++[seq_first;conditional_yes;binding_tail;seq_second])YhF en creation_call last)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVy en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdO u)by(exact(reached_trans _ _ _ _ _ _ At(YdG _ _ _ _ _ Prefix))).
rewrite(proj2 YrR)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrR)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YJ _ _(proj1 Map)_ _ Inside)|rewrite(YbJ _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YKA c)in Bind.
change(child_run YKA c creation_call z)in Guard.
destruct(YlU _ _ _ _ _ _ _ _ b c YbVx(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKA in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCM Ytp panLang.Skip,_)=(None,_) |- _=>apply YbVw in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Ypy en msg)by(exists hp,fp,sp;auto).
pose proof(Yd61 en b _ msg(YJ _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yj;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yag sys Yfn s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yag sys creation_body en/\Ya en(strlit "msg")msg/\Yj s msg 40=Yj en msg 40.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YOM _ _ Top _ _ R0)as R.
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YJ _ _(proj1 Map)_ _ R)|rewrite(YbJ _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(YmY _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(Yts _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj0u _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yj;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yag sys Ycl s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl25 start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl25 start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yj en msg 40=Yj v msg 40)by(unfold Yj;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybk in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybk,Yj in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End Qdaq.
Module Qdar.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 Qhh Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork QJy.
Import Qc6 QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import QMO.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->Ymw u ->source_work YF YR(dec_clock s)=Some k ->exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/p'+98<=p \/(p'+32<=p/\k+rate*room u<=dear*32+rate*room s)).
Hypothesis Steps:YUF root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:YbF rate root start YR terminal.
Hypothesis Done:forall s t,reached root start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh rate s YR(dear*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
  Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~Ymw u ->rebate u<= (4+cheap)*(n-1)+dear*p.
Theorem refund_loop:forall n p s r t k,YeY s n ->P s p ->has_heap s ->reached root start Yb7 s ->mapped s ->Ymw s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yb7 s=Some k ->k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(YaxT s n Pot)as Positive.
assert(Idle:forall x h,~Ymw x ->has_heap x ->evaluate(Yb7,x)=(r,t) ->source_work YF Yb7 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkfR x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaW,J in W;change(YF(While Yaq YR))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YF Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9N _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Ymw u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Active Rest NT H)as(Sum&Ha);split;[|exact Ha].
apply(ledger_step n m(dear*(p')) (dear*(p))j(rate*room s) (rate*room u) (owed rate r t+(match r with None=>rebate t|_=>0 end))h terminal Less);[|exact Sum].
destruct Pay as[(Le&K)|[Le|(Le&K)]].
+assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=dear*98+rate*room s)in Charged;lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[|exact Ha].
pose proof(Final s u n p Site M On C Pot Second Heap B Off)as Cap.
replace n with((n-1)+1)at 1 by lia;rewrite N.mul_add_distr_l,N.mul_1_r.
destruct(idle_loop_end u r t Off Rest)as[(-> & ->)| ->];lia. }
destruct(YaD YF Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9N _ _ _ B)];change(While Yaq YR)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
End Ledger.
End Qdar.
Module Qdas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 Qhh Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork.
Import Qc6 QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import QMO Qdar QdUJ.
  Definition liquid {F}(s:state 64 F)ev:=Ybk s ev 64+Ybk s ev 192.
Lemma YlGU {F}(s:state 64 F)n p ev:YeY s n ->YXP s p ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->liquid s ev+1<=n/\n<=p.
Proof.
intros P(m&l&b&G&_&_&_& ->)Live.
pose proof(YEp _ _ _ P G)as<-.
split;[|lia].
destruct P as(e&rec&chain&H&R&Chain& ->).
rewrite Live in H;injection H as<-.
inversion Chain;subst;unfold liquid,YgY;cbn[List.fold_right];unfold YHP;cbn[fst snd];lia.
Qed.
Lemma YlGV {F}(s:state 64 F)n p ev cheap dear left:YeY s n ->YXP s p ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->left<=liquid s ev -> (4+cheap+dear)*left<=(4+cheap)*(n-1)+dear*p.
Proof.
intros P Q H L;destruct(YlGU _ _ _ _ P Q H).
rewrite N.mul_add_distr_r;apply N.add_le_mono;apply N.mul_le_mono_l;lia.
Qed.
Section Spend.
Context {F:Type} (root:prog 64)(start:state 64 F)(cheap dear terminal rate:N).
Hypothesis Steps:YUF root start.
Hypothesis Rounds:Qdar.ledger_rounds root start YXP cheap dear rate.
Hypothesis Dear:YbF rate root start YR terminal.
Hypothesis Done:forall s t,reached root start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh rate s YR(dear*98).
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~Ymw u ->left u<=liquid s ev.
Theorem YlGW s t k n p gas:YeY s n ->YXP s p ->n<=gas+2 ->p<=gas+130 ->has_heap s ->reached root start Yb7 s ->mapped s ->Ymw s ->evaluate(Yb7,s)=(None,t) ->source_work YF Yb7 s=Some k ->k+rate*room t<=4+(4+cheap)*2+terminal+dear*130+(4+cheap+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Done Close left.
intros Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yb7 x ->mapped x ->Ymw x ->clock x<>0 ->YeY x m ->YXP x q ->has_heap x ->evaluate(YR,dec_clock x)=(None,y) ->~Ymw y -> (4+cheap+dear)*left y<=(4+cheap)*(m-1)+dear*q).
{ intros x y m q R Map Run Time G Bank Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
exact(YlGV x m q ev cheap dear(left y)G Bank Global(Close x y ev R Map Run Time Global Mem Step Stop)). }
destruct(refund_loop root start YXP cheap dear terminal rate Steps Rounds Dear Done(fun y=>(4+cheap+dear)*left y)Final n p s None t k Pot Q Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _(4+cheap)A)as L;pose proof(N.mul_le_mono_l _ _ dear B)as U.
pose proof(N.mul_le_mono_l gas(gas-left t+left t) (4+cheap+dear)ltac:(lia))as V.
rewrite N.mul_add_distr_l in L,U,V;rewrite N.mul_add_distr_r in V at 1;lia.
Qed.
End Spend.
End Qdas.
Module Qdat.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Ql3 QaI Qab QlO QcF Qn6 QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 QaB Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB.
Import QcdD QcT QdQ QgB QcX.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(Ye2,YaX(dec_clock x))=(None,a) ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->evaluate(Yf8,ep)=(None,b) ->eval(YcU(dec_clock x)b(strlit "done"))Yaq=eval x Yaq.
Proof.
intros Sel Epi Arm.
pose proof(YeJ(strlit "go") (Ye2,YaX(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "go") (QdQ.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeJ(strlit "go") (Yf8,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcU(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcU;cbn[set_locals locals];rewrite YcLV;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yg7(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yaq=eval x Yaq)by(unfold Yaq;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import Qa3.
End Qdat.
Module Qdau.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaI Qab QlO QcF QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB.
Import QcdD Qdat.
Import lemmas.
Import Qa3.
  End Qdau.
Module Qdav.
Import pan_commonProps.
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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.
Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.
Import Qwq Qfg QJ QcTF QuC QcU QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaI Qbr Qa5 QaR.
Import Qab FrameIterationWork.
Import Parameters.
Import Qao Qa3.
End Qdav.
Module Qdaw.
Import pan_commonProps.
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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.
Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.
Import Qwq Qfg QJ QcTF QuC QcU QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaI Qbr Qa5 QaR.
Import Qab FrameIterationWork.
Import Parameters.
Import Qao Qa3.
End Qdaw.
Module Qdax.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 QFX Qhh Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork QJy.
Import QdKn Qc6 QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QMO Qa3.
  Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Definition paid_rounds:=forall s u n p k,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->Ymw u ->source_work YF YR(dec_clock s)=Some k ->exists p' g,P u p' /\p'+g<=p/\k+rate*room u<=g+rate*room s.
Hypothesis Steps:YUF root start.
Hypothesis Rounds:paid_rounds.
Hypothesis Dear:YbF rate root start YR terminal.
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=b+e ->h+o<=4+4*m+x+a+e' ->4+(j+h)+o<=4+4*n+x+b+e.
Proof. intros;lia. Qed.
Theorem YlGX:forall n p s r t k,YeY s n ->P s p ->has_heap s ->reached root start Yb7 s ->mapped s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yb7 s=Some k ->k+owed rate r t<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YaxT s n Pot)as Positive.
assert(Idle:forall x h,~Ymw x ->has_heap x ->evaluate(Yb7,x)=(r,t) ->source_work YF Yb7 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkfR x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(Ymw s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaW,J in W;change(YF(While Yaq YR))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YF Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)+owed rate r t<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9N _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Ymw u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Le&K).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
assert(Step:j+p'+rate*room u<=p+rate*room s ->4+(j+h)+owed rate r t<=4+4*n+terminal+p+rate*room s).
{ intro A;exact(ledger_step n m(p') (p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
apply Step;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaD YF Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9N _ _ _ B)];change(While Yaq YR)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition YlGY cap tokens:=5+(4+4*cap+terminal+tokens).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem YlGZ cap tokens: (forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,YeY s n/\n<=cap/\P s p/\p<=tokens) ->YbF rate root start(Yh guestFn_run_frames)(YlGY cap tokens).
Proof using Steps Rounds Dear SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:4*n<=4*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:p<=tokens)by lia.
replace(YlGY cap tokens)with(2+(1+((4+4*cap+terminal+tokens)+2)))by(unfold YlGY;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb7 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(YlGX n p x q u i(YKV s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap(reached_child _ _ _ _ _ _ Rx(seq_left_run Yb7 _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End Qdax.
Module Qday.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QvH SiteTracker Qaq QdH QfH Qbx Qj6 QJ QT QQ QaT.
Import QDr Qao Qhq.
Import QbIR QtI Qy7 Qdu QfU QqW.
Import Qgi.
Import extra.
Import panProps.
Import QtI Qy7 QbIR QT FirstDirectRows Qb9c Qww Qao Qhq QqW QfH QdH QJ Qdu QfU SiteTracker Qbx.
Import Qaq QfC QfS QjF QQ.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QtI Qy7 QbIR QT FirstDirectRows Qb9c Qww Qao Qhq QqW QQ QfH QdH Qaq QJ Qdu QfU SiteTracker Qbx.
Import list.
Import QvH SiteTracker Qaq QdH QfH Qbx Qj6 QJ QT QQ QaT.
Import QDr Qao Qhq QbIR QtI Qy7 Qdu QfU QqW Qgi QfS QC6 QaA QbY Qap Qbe QbQ QHJ.
Open Scope N_scope.
Import ListNotations.
Import QsL Qny QdL1 QdIq QoO.
Definition YlGa:=List.fold_left YkNf[strlit "is_warm_storage_key"] (Yqd|+ (strlit "sk_make",1700)).
Lemma YlGb F:@Ydp F(YaN YlGa).
Proof.
refine(YkNi F _ _(YlN _ _[(strlit "addr",One);(strlit "key",One)]_ One _ YHT _(QdL1.key_budget F))).
vm_compute;reflexivity.
Qed.
Definition early_table(f:funname):=if bool_decide(f=strlit "get_storage") ||bool_decide(f=strlit "warm_storage_key")then None else YaN YlGa f.
  Lemma early_table_sound F:@Ydp F early_table.
Proof. intros f args p sh n L;unfold early_table;destruct(_||_)%bool;[discriminate|exact(@YlGb F f args p sh n L)]. Qed.
Definition load_early:=Eval vm_compute in match before Yp5 100 early_table YkfE[] (Yh guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Yp5 100 early_table YkfE[] (Yh guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Yp5 100 early_table YkfE[] (Yh guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before Yp5 100 early_table YkfE[] (Yh guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
  Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart -> (forall p u,reached(Yh fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->Yh4 h ev rec ->spendable h ev<100 ->before Yp5 100 early_table YkfE[] (Yh fn)=Some n ->evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YGv)by(unfold YGv;cbn[List.In]in*;tauto).
assert(Sites:forall o site f args,YkfE f=true ->YN site f args ->YhQ(Yh fn)h(YHY h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold YkfE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjTo _ h ev rec M Fr Gap o site f args _ Here).
unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjTp _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Yxa fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjTn h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeV(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLz(set_locals ls(dec_clock x))z rv kaddr C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YjTn h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(YkfD Yp5 100 early_table YkfE(Yh fn)h ev(YHY h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h) (conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(Y5V h ev rec o x y Eq).
- intros o x W;exact(YjTl h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.QfU.Ydg3(Yh fn)h(YHY h ev rec o)(Y5V h ev rec o)(proj1 M)YkfE(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
Print load_early.
Print store_early.
End Qday.
Module Qdaz.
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
Import ffi.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import list rich_list.
Import QuZ Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qh7 Qcn FrameIterationWork Qa5 QbU Qam Qah QaP Qn2 QaR QQ QdP QG5 QHb QJC QFG QJD QF7 QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QFE QgA Qac QaA Qp3 QJ QN Qht QG Qap Qa3.
Import Qet.
Import QkH.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QY QN QFG QF7 QFE QH0 QIK QIa QxV QyM Qay QCD Qa3 QaI.
Import Qap QaA QJ Qbd Qfr QbU FrameIterationWork Qcn Qlk.
Import QIQ Qp3 QaR Qy7 QfU Qgr QsL Qwv Qsk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qtw Qday.
Definition storage_cheap:=Eval vm_compute in N.max(YPJ 84+(4+load_early)) (YPJ 85+(4+store_early)).
Lemma load_route_steps:Yf6(n2w 84:word 64)dispatcher=Some(YPJ 84,Some(Yki(strlit "op_sload"))).
Proof. vm_compute;reflexivity. Qed.
Lemma store_route_steps:Yf6(n2w 85:word 64)dispatcher=Some(YPJ 85,Some(Yki(strlit "op_sstore"))).
Proof. vm_compute;reflexivity. Qed.
Lemma load_steps_bound:YPJ 84+(4+load_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma store_steps_bound:YPJ 85+(4+store_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_round input ctxt s0 k(x y:S)i j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR x ->evaluate(YR,x)=(None,y) ->source_work YF YR x=Some i ->~YbE x y i ->List.In(w2n b) [84;85] ->eval x(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX x)pc in eval en Yar=Some(ValWord(w2w b)) ->source_work YF dispatcher(YaY en(w2w b))=Some j ->YLM x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev&rec&Al&Fr&Gap&Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yka _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL x y i(proj1 Mx)Run W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaoT x y i(proj1 Mx)Run W)as[Clean|(p&b' &z&j2&P1&F1&J2&Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as<-.
pose proof(YgI x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YhzW input ctxt s0 k en D Site)as(bs&kb&Bs&Key&Fit&Fits).
change(w2n Qad.Yy)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,YaY en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv&E&_)|(exn&h&E&_)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r&Ran&Nt).
assert(One:forall v f body n,w2n b=v ->Yf6(n2w v:word 64)dispatcher=Some(YPJ v,Some(Yki f)) ->FLOOKUP Yi f=Some([],(Yh body,One)) ->List.In body[guestFn_op_sload;guestFn_op_sstore] ->before Yp5 100 early_table YkfE[] (Yh body)=Some n ->j<=YPJ v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in*.
pose proof(YPt _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w v))))in*.
assert(All:forall p u0,reached(Yh body)h p u0 ->FLOOKUP(globals u0)Qbx.sk_key=Some(ValWord(YD bs))).
{ intros p u0 Here;pose proof(reached_trans _ _ _ _ _ _ Body Here)as Path.
destruct(YkZ input ctxt s0 k en p u0 D Site Path)as(b1&B1&Sk).
rewrite(YwT en u0 _(proj1 Me)Path),Bs in B1;injection B1 as<-;exact Sk. }
pose proof(Yly _ _ _ Route(YaY en(n2w v))eq_refl)as(_&Eq&Price).
rewrite Eq in Ran.
destruct(YaD YF(Yki f)(YaY en(n2w v)))as(l&L);rewrite L,J in Price.
assert(j=YPJ v+l)by exact(YkeD _ _ Price);subst j.
destruct(YkeH f _ _ z r l(Me:mapped(YaY en(n2w v)))Fn Ran Nt L)as(r' &u' &h' &E' &Nt' &H' &Le).
pose proof(poor_handler body h u' ev rec kb(YD bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All(Ysb x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _(One 84 _ _ _(eq_sym H)load_route_steps _(or_introl eq_refl)load_early_checked)load_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 85 _ _ _(eq_sym H)store_route_steps _(or_intror(or_introl eq_refl))store_early_checked)store_steps_bound).
vm_compute;reflexivity.
Qed.
Definition storage_rounds root(start:S):=forall s t credit j b i,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s credit ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->source_work YF YR(dec_clock s)=Some j ->List.In(w2n b) [84;85] ->~YbE(dec_clock s)t j ->YpW(dec_clock s)t b i ->j<=139+i ->j<=139+storage_cheap \/exists m,YeY t m/\m+100<=credit.
Theorem storage_from_raised input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVq(set_clock(k+3)s0)1 ->storage_rounds QG.entry_call start.
Proof.
intros D start Prem s t credit j b i At M Act Tick Pot Run Act' W In NC(pc&Pc&Fetch&I)Le.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y70 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y7Z).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YKM;[exact Run|discriminate]).
assert(On:Yan Yaq x=true)by(apply YLF;[exists v;auto|lia]).
assert(On':Yan Yaq y=true)by(apply YLF;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(Y56 3 _ _ _ _ At)).
destruct(YLR _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
destruct(YaD YF YR(dec_clock x))as(j2&W2).
assert(NC2:~YbE(dec_clock x)y j2).
{ intro Clean;apply NC;rewrite Dx in Clean;exact(YkfS 3(dec_clock s)t j j2(proj1 M)Run W Clean). }
assert(Pc2:eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc)by(rewrite Dx,YF3;exact Pc).
assert(Fetch2:eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ rewrite Dx;change(Ybg(YaX(more 3(dec_clock s)))pc)with(more 3(Ybg(YaX(dec_clock s))pc));rewrite YF3;exact Fetch. }
destruct(YkfO input ctxt s0(k+3)1 x y credit j2 pc b D(YjVr _ _ Prem)Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s credit Pot)W2 NC2 In Pc2 Fetch2)as[(m&Pm&Deep)|Poor].
- right;exists m;split;[exact(YiA 3 t m Pm)|exact Deep].
- left.
assert(Poor':YLM(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ysb x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In Pc Fetch I Poor')as Small.
lia.
Qed.
End Qdaz.
Module Qdb0.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qaw Qe7 QfA Qwh Qzn Qxd.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 Qam Qah QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qfg QcU QoW Qsd QzS QN QFG QF7 QH0 QIK Qhh QaI Qap QaA.
Import QJ QbU FrameIterationWork Qcn.
Import QIQ QaR Qy7 Qgr Qwv Qcj QuZ Qp3 QFE Qas Qa3 QG8 QIE QKb Qdu Qc6 QcL QJ1 QLh QtY Qsk Qtw.
Import Qsk Qtw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qn9 QdUG QdUH QdUI QVO QdUJ QdUL QdUM QdUR QdUS QOv QdZg QdZi QdZm.
  Definition YlGc root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,w2n b<>71/\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Definition five_split root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Theorem priced_rounds input ctxt s0 k rate cheap dear:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVq(set_clock(k+3)s0)1 ->YUF QG.entry_call start ->five_split QG.entry_call start rate cheap ->YlGc QG.entry_call start rate(dear*5) ->139+Qdaz.storage_cheap<=cheap ->139+create_cheap<=cheap ->YLQ QG.entry_call start rate(dear*32) -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbE s t j ->j+rate*room t<=dear*32+rate*room s) ->QdZg.ledger_rounds QG.entry_call start YXP cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(Qdaz.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YEp s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y70 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y7Z).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YKM;[exact Run|discriminate]).
assert(On:Yan Yaq x=true)by(apply YLF;[exact Act|lia]).
assert(On':Yan Yaq y=true)by(apply YLF;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(Y56 3 _ _ _ _ At)).
destruct(YLR _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjVr _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YI7 s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YI7 y t i eq_refl eq_refl)).
destruct(YaD YF YR(dec_clock x))as(j2&W2).
destruct(classic(YbE(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkgI input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YvY x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YFV _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkfS 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbE(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkgJ 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YC6 _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Ygn s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y7 x).
{ destruct Drops as(_&U&P&_).
exact(Yma(set_clock(k+3)s0)x Yb7(1+1)Mu(Qaw.Yab _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YF3;exact Pc|].
rewrite Dx;change(Ybg(YaX(more 3(dec_clock s)))pc)with(more 3(Ybg(YaX(dec_clock s))pc));rewrite YF3;exact Fetch. }
pose proof(YkgF input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',YXP t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YFV _ _ _ Pm(Back _(Ygx _ x y l Bank Stay Fx)))|lia].
- pose proof(YvY x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFV _ _ _(YiA 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',YXP t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32/\exists n',YeY t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32/\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[| |contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgI(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgI(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlET input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlEV input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YiA 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yl5b input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YiA 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Yl5W(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yoj in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _ Pm3(Back _(Ygx _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiA 3 t m3 Pm3)]|lia]]].
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiA 3 t m3 Pm3)]|lia]]].
+pose proof(YvY x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YiA 3 t m3 Pm3)]|lia]]].
+apply Cheap.
assert(Poor':YLM(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ysb x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+pose proof(YvY x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YFV _ _ _(YiA 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End Qdb0.
Module Qdb1.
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
Import QeR QqN Q1j QOi QgT QBu QT Qa2 QmF QU QbZ QiP Qan Qaa Qao QbI QzK QDn QQ Qy6 Qbd Qfd Qir Qac Qaq QJ QbD Qaj QY QN QG QdY QHV QFO Qae Qak Qom Qas Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
    Definition YlGd {F}(P:state 64 F->Prop)(e:state 64 F)(ev rec hp0 st pad:word 64)x:=P x/\Yjw e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad).
Section Phrase.
Context {F:Type}(start e:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)(stmt:prog 64).
Hypothesis Cs:panSem.code start=Yi.
Hypothesis Root:reached QG.entry_call start stmt e.
Hypothesis M:mapped e.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Same:forall x z,Yx z=Yx x ->P x ->P z.
Hypothesis HS:forall site f args,(Yz7 f=true \/f=strlit "charge_gas") ->YN site f args ->YcQ stmt e P site f args.
Hypothesis HE:forall u z amount rv,reached QG.entry_call start Ydb u ->mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z.
Hypothesis HT:forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaB x ev rec ->YaB z ev rec ->P x ->P z.
Hypothesis Hf:w2n YG<=w2n hp0.
Hypothesis Hlim:w2n hp0<=w2n Yy.
Hypothesis As:aligned 3 st.
Hypothesis Ap:aligned 3 pad.
Hypothesis Sp:w2n st+200<=w2n pad.
Hypothesis Pf:w2n pad+136<=w2n YG.
Local Abbreviation Q:=(YlGd P e ev rec hp0 st pad).
Lemma YlGe:forall x z,Yx z=Yx x ->Q x ->Q z.
Proof.
intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDC e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)).
Qed.
Lemma YlGf:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z.
Proof. intros x z D _ _;exact(YlGe x z D). Qed.
Lemma YlGg:forall site f args,YfMx f=true ->YN site f args ->YcQ stmt e Q site f args.
Proof.
pose proof YlGf as T;pose proof YlGe as T2.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfMx in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfOG x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR stmt e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfOG x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR stmt e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfOH x z args Ydb ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
Qed.
Lemma YlGh:forall site f args,effect_function YfMx 5 f=true ->YN site f args ->YcQ stmt e Q site f args.
Proof using All. exact(YpQ _ _ Q YlGf YfMx YlGg M 5). Qed.
Lemma YlGi:forall q,YfNr q=true ->Yea stmt e Q q.
Proof.
pose proof YlGf as T;pose proof YlGe as T2.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfNs in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yjw e y' ev rec)by(apply(Y7B e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YSJ stmt e Q(strlit "stack_push")).
{ unfold YSJ;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YkR stmt e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfOJ y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbL(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YEa y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Ydbc(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfOI(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YQ9(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YSJ stmt e Q(strlit "pc_add")).
{ unfold YSJ;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfOG y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YkR stmt e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yjm y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHx y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfOE x z r Q stmt e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
Theorem YlGj p:Yjs YfNr(effect_function YfMx 5)p=true ->Yea stmt e Q p.
Proof using All. exact(YBq stmt e Q YlGf _ YlGh M YfNr YlGi p). Qed.
End Phrase.
End Qdb1.
Module Qdb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh0 QL4 Qy7 QbIA QZ Qan Qet Qaa Qa5 Qao QbI QDn QXH Qbr QaR QQ QaI Qbd QJ QN QG Qas Qad.
Open Scope N_scope.
Import Parameters.
Import QT QmF QbZ Qan Qaa Qao QbI QQ Qbd Qac Qaq QJ QN QG Qae Qom Qas Qad Qjr Qfd QU QBu QbD QDn Qir QY.
Import QfS QaR Qa5 Qab QbO.
Import IRLowerReadDebit(charge_call_exact,charge_never_returns).
Import Qdb1.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition kstate {F}(e:state 64 F)ev rec hp0:=YlGd(fun x=>Yie e x ev rec)e ev rec hp0 Yc2 Yc1.
Definition kallow:=effect_function YfMx 5.
Lemma YlGk {F}(start e:state 64 F)stmt ev rec hp0:mapped start ->reached QG.entry_call start stmt e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->Y5v e -> (forall site f args,kallow f=true ->YN site f args ->YcQ stmt e(kstate e ev rec hp0)site f args) /\ (forall p,Yjs YfNr kallow p=true ->Yea stmt e(kstate e ev rec hp0)p).
Proof.
intros M Root Me Fr Gap Rlo Hf Hlim((_&_&As&Ap&Sp&Pf) &_).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
assert(HT:forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaB x ev rec ->YaB z ev rec ->Yie e x ev rec ->Yie e z ev rec).
{ intros x z Limit G Keep Sx Sz((_&L) &B).
change(w2n Yy)with scratchStart in Limit.
assert(Cells:forall i,i<=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YsB x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YOH x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B. }
split.
- exact(YlGh start e ev rec hp0 _ _ _ stmt(proj1 M)Root Me Fr Gap Rlo(fun x z E=>Yny e x z ev rec E) (Yfeq _ e ev rec Me Fr Gap) (Y1E start e ev rec M Fr Gap)HT Hf Hlim As Ap Sp Pf).
- exact(YlGj start e ev rec hp0 _ _ _ stmt(proj1 M)Root Me Fr Gap Rlo(fun x z E=>Yny e x z ev rec E) (Yfeq _ e ev rec Me Fr Gap) (Y1E start e ev rec M Fr Gap)HT Hf Hlim As Ap Sp Pf).
Qed.
Lemma YlGl {F}(e x:state 64 F)ev rec hp0:kstate e ev rec hp0 x ->kstate x ev rec hp0 x.
Proof.
intros((A&_) & (_&Bf) &K).
exact(conj(conj A(N.le_refl _))(conj(conj(conj(proj1 A)(fun _ _=>eq_refl))Bf)K)).
Qed.
  Lemma YlGm {F} stmt(e s t:state 64 F)ev rec hp0 key sh f es q v:mapped e ->(forall site f args,kallow f=true ->YN site f args ->YcQ stmt e(kstate e ev rec hp0)site f args) ->kallow f=true ->reached stmt e(panLang.DecCall key sh f es q)s ->kstate e ev rec hp0 s ->evaluate(panLang.DecCall key sh f es q,s)=(Some(panSem.Return v),t) ->exists u last w,reached stmt e q u/\mapped u/\kstate e ev rec hp0 u/\locals u=locals s|+ (key,w) /\ evaluate(q,u)=(Some(panSem.Return v),last) /\Yl t=Yl last/\ (forall env i,QEt.fits env s ->QEt.Y4k f(List.map(QEt.erange 6 env)es)=Some i ->exists n,w=ValWord n/\QEt.YjTY n i).
Proof.
intros Me Calls Al Site K E.
pose proof(path_mapped _ _ _ _ Me Site)as Ms.
destruct(Yit stmt e s t key sh f es q _ Site E Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof(Calls(panLang.DecCall key sh f es q)f es Al(conj eq_refl eq_refl)s bd ls rt r0 z Site K Entry Body Fl0)as Kz.
destruct Cases as[(val& -> &Next&last&Tail&Ft)|(tag&ex& -> &Bad&_)];[|discriminate Bad].
exists(set_var key val(set_locals(locals s)z)),last,val.
split;[exact Next|split;[exact(path_mapped _ _ _ _ Me Next)|split;[exact Kz|split;[reflexivity|split;[exact Tail|split;[exact Ft|]]]]]].
intros env i Fit R;destruct Entry as(vs&A&L&_);exact(QC6.YjTi s z f es vs bd ls rt val env i Ms Fit A L Body R).
Qed.
Definition YlGn:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition YlGo:prog 64:=match Ysg with|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))))))=>q|p=>p end.
Definition word_cost:list(exp 64):=[panLang.Op asm.Add[panLang.Const(n2w 30);Panop Mul[panLang.Const(n2w 6);panLang.Var Local(strlit "w")]];panLang.RField 0(panLang.Var Local(strlit "x"))].
Lemma YlGp:Ysg=DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[] (DecCall(strlit "size")(Comb[One;One;One;One])(strlit "stack_pop")[] (DecCall(strlit "n")One(strlit "sat_word")[panLang.Var Local(strlit "size")] (DecCall(strlit "w")One(strlit "words_of")[panLang.Var Local(strlit "n")] (DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[panLang.Var Local(strlit "start");panLang.Var Local(strlit "size")] (DecCall(strlit "cost")One(strlit "add_sat")word_cost(Seq YlGn YlGo)))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlGq:Yjs YfNr kallow YlGo=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.
Lemma YlGr:Yjs YfNr kallow YlGn=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjUw:QEt.Y4k(strlit "add_sat")(List.map(QEt.erange 6[(strlit "w",(0,576460752303423487))])word_cost)=Some(30,18446744073709551615).
Proof. vm_compute;reflexivity. Qed.
Lemma YlGs:kallow(strlit "stack_pop")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlGt:kallow(strlit "sat_word")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlGu:kallow(strlit "words_of")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlGv:kallow(strlit "extend_memory_cost1")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlGw:kallow(strlit "add_sat")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlGx:QEt.Y4k(strlit "words_of")(List.map(QEt.erange 6[])[panLang.Var Local(strlit "n"):exp 64])=Some(0,576460752303423487).
Proof. vm_compute;reflexivity. Qed.
Local Opaque kallow YlGo Ysg.
Theorem YlGy {F}(start e y:state 64 F)ev rec v:mapped start ->reached QG.entry_call start Ysg e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->Y7 e ->Y5v e ->Yh4 e ev rec ->evaluate(Ysg,e)=(Some(panSem.Return v),y) ->spendable y ev+30<=spendable e ev.
Proof.
intros M Root Me Fr Gap Rlo Buf Arena Ready Live Run.
pose proof Ready as((Ste&Pde&_) &Fl).
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
destruct(YlGk start e Ysg ev rec hp0 M Root Me Fr Gap Rlo Hf Hlim Ready)as(Calls&Phrases).
assert(K0:kstate e ev rec hp0 e).
{ exact(conj(conj Live(N.le_refl _))(conj(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))(conj Ptr(conj Ste Pde)))). }
lazymatch type of YlGp with _= ?b=>assert(S0:reached Ysg e b e)by(rewrite<-YlGp;exact(reached_root Ysg e))end.
rewrite YlGp in Run.
destruct(YlGm _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlGs S0 K0 Run)as(u1&l1&w1&S1&M1&K1&L1&R1&F1&_).
destruct(YlGm _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlGs S1 K1 R1)as(u2&l2&w2&S2&M2&K2&L2&R2&F2&_).
destruct(YlGm _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlGt S2 K2 R2)as(u3&l3&w3&S3&M3&K3&L3&R3&F3&_).
destruct(YlGm _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlGu S3 K3 R3)as(u4&l4&w4&S4&M4&K4&L4&R4&F4&W4).
destruct(W4[] (0,576460752303423487)ltac:(intros x i Q;discriminate Q)YlGx)as(words& -> &Wr).
destruct(YlGm _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlGv S4 K4 R4)as(u5&l5&w5&S5&M5&K5&L5&R5&F5&_).
assert(Fw:QEt.fits[(strlit "w",(0,576460752303423487))]u5).
{ intros x i Q;unfold QEt.look in Q;cbn in Q.
destruct(bool_decide(strlit "w"=x))eqn:Ex in Q;[|discriminate Q].
apply bool_decide_spec in Ex;subst x;injection Q as<-.
exists words;split;[|exact Wr];unfold Ya;rewrite L5,FLOOKUP_UPDATE;cbn;rewrite L4,FLOOKUP_UPDATE;cbn;reflexivity. }
destruct(YlGm _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlGw S5 K5 R5)as(u6&l6&w6&S6&M6&K6&L6&R6&F6&W6).
destruct(W6 _ _ Fw YjUw)as(cost& -> & (Lc&_));cbn[fst]in Lc.
destruct(YlA _ e u6 l6 _ _ _ S6 R6)as[(o&E&Bad)|(u7&E&S7&R7)].
{ injection Bad as<-;exfalso;exact(charge_never_returns _ _ _ _ E). }
assert(Site:reached Ysg e YlGn u6)by(eapply reached_child;[exact S6|apply seq_left_run]).
pose proof(Phrases _ YlGr u6 None u7 Site K6 E Logic.I)as K7.
pose proof(path_mapped _ _ _ _ Me S7)as M7.
assert(Vc:eval u6(panLang.Var Local(strlit "cost"))=Some(ValWord cost)).
{ cbn[eval];rewrite L6,FLOOKUP_UPDATE;cbn;reflexivity. }
pose proof(charge_call_exact _ cost u6 u7 ev M6 Fr(proj1(proj1(proj1(proj1(proj1 K6)))))Vc E)as Exact.
pose proof(YlGl e u7 ev rec hp0 K7)as K8.
assert(Ready7:Y5v u7).
{ destruct Ready as((_&_&Rest) &_);destruct K7 as(_&_&Hp&St&Pd);split;[exact(conj St(conj Pd Rest))|].
intros hp Hh;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-;exact Hf. }
destruct(YlGk start u7 YlGo ev rec hp0 M(reached_trans _ _ _ _ _ _ Root S7)M7 Fr Gap Rlo Hf Hlim Ready7)as(_&Paid).
pose proof(Paid _ YlGq u7 _ l6(reached_root _ _)K8 R7 Logic.I)as K9.
pose proof(proj2(proj1 K9))as Tail.
pose proof(proj2(proj1 K6))as Before.
assert(Eq:Yl y=Yl l6)by congruence.
change(spendable(Yl y)ev+30<=spendable e ev);rewrite Eq;change(spendable l6 ev+30<=spendable e ev);lia.
Qed.
End Qdb2.
Module Qdb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcM QaF Qer Qcn FrameIterationWork Qa5 Qao QbU Qam QaR QQ QbF Qbd QaA QJ QN QG Qap Qa3 QfS Qas.
Import SourceSemantics.
Import QF7 QbTC Qh0 QeD Qy7 QbI9 QcM Qet QgA Qbd QaP QaI Qab Qbs QaF QaA Qap.
Import Qcn QDw Qj5 QbF QPa Qkh Qfb Qbr QG Qaw QaR Qah Qa5 QRx.
Import ProtectedGlobal.
Import Qam FrameIterationWork QbU Qer.
Import Qdu QkI QfJ Qwf QN QT Qao QQ QfS Qas Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx QaI Qa5 Qap QaA QaR.
Import QaF Qao FrameIterationWork Qbd.
Import Qbr Qcw QbU Qeg.
Import QZ6 QbCW QbCa QbCZ Q8R QbCR QbCg QgA Qom QAk Qfb QbF.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QaX Qah QaT QG Qaw Qam QgU Qas QbX Qab Qau Qfq Qa7 Qbb.
Import Ast HostMemory.
Import Qgi QfS.
Import QbZ4 QbsG Qbvf Qbvd QbZ3 Qbl7 QbYL QbiB QbiD QdU QT QaF QaN QQ QbF QJ Qab QN SiteTracker.
Import QcLA Qah QG.
Import panSem.
Import QgG QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA QjP Qap QoW.
Import QhE Qau Qah Qet QaF QbO QbF Qbd QG QfS.
Import BBCopy QaI.
Import Qat QT Qao QQ QJ Qab QN.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO QJ QN Qau QG Qab QfJ Qfb.
Import alignment.
Import SourceSemantics.
Import Qao QbO Qji QW0 QT1 QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qbd.
Import Qa5 Qas Qjv QkI QaF Qab QgA QfJ QmF Qm8 Qoc QgG Qa3 Qbr Qcn Qap QaA QaR QbU Qam Qet Qkn.
Import Qah Qaw QQ QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import BBPc QT1 QW0.
Import Qer QbTC QgA Q50 QD7.
Import QgG QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA QjP Qap QoW.
Import QhE Qau Qah Qet QaF QbO QbF Qbd QG QfS.
Import BBCopy QaI.
Import Qat QT Qao QQ QJ Qab QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO QJ QN Qau QG Qab QfJ Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QaF Qao Qah QQ QbO Qbd Qji QJ QN QG QW0 QT1 QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa5 Qas Qjv QkI QaF Qab QgA QfJ QmF Qm8 Qoc QgG Qa3 Qbr Qcn Qap QaA QaR QbU Qam Qet Qkn.
Import Qah Qaw QQ QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import BBPc Q50 QT1 QW0.
Import Qer.
Import Qww QpX Qa3 Qaw Qfb.
Import QZQ QbIP Qab SiteTracker.
Import QgG Qat QT Qet QbO QbF Qbd QfS.
Import QDr FirstDirectRows Qy7.
Import BBCopy QcM Qsd QcJr QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qah QT1 QcNk QcNa QcJq QcK8 QcJn Qbr QaR QQ QaI QaA QJ QN Q15 QG Qap QoW Qas.
Import QTt QcPU QcPj.
Import HostMemory.
Import QgG QcM Qsd Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaA QjP Qap QoW.
Import QhE Qau Qah Qet QaF QbO QbF Qbd QG QfS.
Import BBCopy QaI.
Import Qat QT Qao QQ QJ Qab QN.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QT Qao Qah QQ QbO QJ QN Qau QG Qab QfJ Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QaF Qao Qah QQ QbO Qbd Qji QJ QN QG QW0 QT1 QT Qh0 Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbd.
Import Qa5 Qas Qjv QkI QaF Qab QgA QfJ QmF Qm8 Qoc QgG Qa3 Qbr Qcn Qap QaA QaR QbU Qam Qet Qkn.
Import Qah Qaw QQ QcM BBCopy.
Import Qh0 QeD.
Import SourceSemantics.
Import BBPc Q50 QT1 QW0.
Import QcYn QFG QD7 QH6 QH0 Qap QaA.
Open Scope N_scope.
Import ListNotations.
Import QdZi QdZh Qoc Qm8 QDn Qdb2.
Local Opaque evaluate Yi guestAst dispatcher Ysg.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YlGz input ctxt s0 k(x y:S)pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Y7 x ->w2n b=32 ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->YlER start x y pc b.
Proof.
intros D start Ax Byte Fetch;unfold YlER;set(en:=Ybg(YaX(dec_clock x))pc)in*;intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(Op:w2w b=(n2w 32:word 64))by(unfold w2w;rewrite Byte;reflexivity).
rewrite Op in Fetch|- *.
assert(Ae:Y7 en)by exact Ax.
pose proof(YcS en ev rec(proj1 Al))as Low.
pose proof(YT4 start en M(Qaw.Yab guestAst _ s0 D)Site)as Ready.
split;[exact(YfW3 input ctxt s0 k en u ev rec D Site Fetch Me Fr Gap Low(proj1 Al)Buf Ae Ready Call)|].
pose proof(Yfem start en u _ _ _ YfVz YfVy Site Fetch Me Call)as Hit.
intros z rv Disp;refine(YlEP en z _ _ _ rv ev YfVz YfVy Me _ Disp).
intros v t Body.
pose proof(YlGy start _ t ev rec v M Hit Me Fr Gap Low Buf Ae Ready Al Body)as Drop.
change(spendable t ev+30<=spendable en ev)in Drop;lia.
Qed.
Theorem YlH0 input ctxt s0 k(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Y7 x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YbX start x ->Yli x ->YeY x n ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j ->w2n b=32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> (exists m,YeY y m/\m+5<=n) \/QdUG.cold y.
Proof.
intros D start Ax Loop On Run Bank Meter Pot W NC Byte Pc Fetch.
exact(YlES input ctxt s0 k b x y n j pc D ltac:(rewrite Byte;discriminate)Pc Fetch Bank Meter Loop On Run Pot W NC(YlGz input ctxt s0 k x y pc b D Ax Byte Fetch)).
Qed.
End Qdb3.
Module Qdb4.
Import QiV QZ Qgi Qcw QAm Qao QaG QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qaw Qe7 QfA Qwh Qzn Qxd.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 Qam Qah QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qfg QcU QoW Qsd QzS QN QFG QF7 QH0 QIK Qhh QaI Qap QaA.
Import QJ QbU FrameIterationWork Qcn.
Import QIQ QaR Qy7 Qgr Qwv QFX Qcj QuZ Qp3 QFE Qas Qa3 QG8 QIE QKb Qdu Qc6 QcL QJ1 QLh Qsk Qtw.
Import Qsk Qtw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qn9 QdUG QdUH QdUI QVO QdUJ QdUL QdUM QdUR QdUS QdZi QdZm.
  Import Qdb0.
Definition money {F} dear deposit last(s:state 64 F)q:=exists n l b,YeY s n/\frames s l/\(b=last \/b=0/\cold s) /\q=dear*n+deposit*N.of_nat l+b.
Lemma money_data {F} dear deposit last(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->money dear deposit last s q ->money dear deposit last t q.
Proof.
intros Me G(n&l&b&Pn&Fs&B& ->);exists n,l,b.
split;[exact(YKV s t n G Me Pn)|split;[exact(YI7 s t l Me G Fs)|split;[|reflexivity]]].
destruct B as[B|(B&C)];[left;exact B|right;split;[exact B|]].
intros ev rec A R;unfold YE in A;rewrite G in A,R;pose proof(C ev rec A R)as V;unfold Ygn,Qa3.Ybk,Yj in*;rewrite Me;exact V.
Qed.
  Definition hash_split root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32] /\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
  Definition whole_bytes:=[84;85;240;245].
Definition whole_split root(start:S)rate high:=forall s t k b j,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->~YbE s t k ->List.In(w2n b)whole_bytes ->YpW s t b j ->k+rate*room t<=high+rate*room s.
Theorem priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVq(set_clock(k+3)s0)1 ->YUF QG.entry_call start ->cheap<=dear ->five<=dear*5 ->middle<=last ->cheap<=middle ->middle+deposit<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->hash_split QG.entry_call start rate cheap ->five_split QG.entry_call start rate five ->YlGc QG.entry_call start rate five ->139+Qdaz.storage_cheap<=cheap ->139+create_cheap<=cheap ->YLQ QG.entry_call start rate middle -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbE s t j ->j+rate*room t<=clean+rate*room s) ->whole_split QG.entry_call start rate high ->Qdax.paid_rounds QG.entry_call start(money dear deposit last)rate.
Proof.
intros D start Prem Pay Lm1 Lm2 Lm3 Lm4 Lm5 Lm6 Lm7 Lm8 Split Hash Five Cs Cc Medium CleanPrice Done s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(Qdaz.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Status& ->);pose proof(YEp s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Loss:forall m' g,m'+g<=c ->dear*m'+dear*g<=dear*c)by(intros m' g A;rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact A).
assert(More:deposit*N.of_nat(Datatypes.S l)=deposit*N.of_nat l+deposit)by(rewrite Nat2N.inj_succ,N.mul_succ_r;reflexivity).
assert(Stays:forall m' g Q,YeY t m' ->frames t l ->bal=last ->m'+g<=c ->Q<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat l+last),Q;pose proof(Loss m' g A).
split;[exists m',l,last;auto 6|split;[lia|exact W']]. }
assert(Opens:forall m' g Q,YeY t m' ->frames t(Datatypes.S l) ->bal=last ->m'+g<=c ->Q+deposit<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat(Datatypes.S l)+last),Q;pose proof(Loss m' g A).
split;[exists m',(Datatypes.S l),last;auto 6|split;[lia|exact W']]. }
assert(Stops:forall Q,frames t l ->bal=last ->cold t ->Q<=last ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros Q Fq Eb Cold B W';exists(dear*m+deposit*N.of_nat l+0),Q;pose proof(Loss m 0 ltac:(lia)).
split;[exists m,l,0;auto 7|split;[lia|exact W']]. }
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y70 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y7Z).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YKM;[exact Run|discriminate]).
assert(On:Yan Yaq x=true)by(apply YLF;[exact Act|lia]).
assert(On':Yan Yaq y=true)by(apply YLF;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(Y56 3 _ _ _ _ At)).
destruct(YLR _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjVr _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YI7 s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YI7 y t i eq_refl eq_refl)).
destruct(YaD YF YR(dec_clock x))as(j2&W2).
destruct(classic(YbE(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkgI input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YvY x _ _ Fx Fa)as ->.
exists(dear*m+deposit*N.of_nat l'+last),clean;split;[exists m,l',last;pose proof(Back _ Fb);auto 6|split].
{ pose proof(Loss m 0 ltac:(lia))as Lo;rewrite Nat2N.inj_succ,N.mul_succ_r;lia. }
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkfS 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbE(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkgJ 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=last).
{ destruct Status as[B|(_&C)];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YC6 _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Ygn s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
assert(Arena:Y7 x).
{ destruct Drops as(_&U&P&_).
exact(Yma(set_clock(k+3)s0)x Yb7(1+1)Mu(Qaw.Yab _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YF3;exact Pc|].
rewrite Dx;change(Ybg(YaX(more 3(dec_clock s)))pc)with(more 3(Ybg(YaX(dec_clock s))pc));rewrite YF3;exact Fetch. }
pose proof(YkgF input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2)as Level.
assert(Cheap:j+rate*room t<=cheap+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intro Low;destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- refine(Stays m 1 cheap Pm(Back _(Ygx _ x y l Bank Stay Fx))Funded _ _ Low);lia.
- pose proof(YvY x _ _ Fx Fa)as<-.
refine(Opens m2 98 cheap(YiA 3 t m2 Pm2) (Back _ Fb)Funded _ _ Low);lia. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[exact(Cheap Low)| |contradiction].
assert(Whole:List.In(w2n b)whole_bytes ->j+rate*room t<=high+rate*room s).
{ intro Wb;exact(Done _ _ _ b i Iter M Heap Run W NC Wb Op). }
assert(Which:w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=middle+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgI(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]].
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Hash _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgI(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qdb3.YlH0 input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(Ygx _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yoj in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YgI(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlET input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(Ygx _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlEV input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(Ygx _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Yl5b input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yln 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(Ygx _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Yl5W(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stops middle(Back _(Ygx _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yoj in Mem;cbn[List.In]in Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In]in In2|-*;tauto).
destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stays m3 98 high Pm3(Back _(Ygx _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in In2,Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In];destruct Which as[H|H];rewrite H;auto 6).
destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+refine(Stays m3 98 high(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+pose proof(YvY x _ _ Fx Fa)as<-.
refine(Opens m3 196 high(YiA 3 t m3 Pm3) (Back _ Fb)Funded _ _(Whole Wb));lia.
+apply Cheap.
assert(Poor':YLM(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ysb x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+refine(Stays m3 98 middle(YiA 3 t m3 Pm3) (Back _(Ygx _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
+pose proof(YvY x _ _ Fx Fa)as<-.
refine(Opens m3 98 middle(YiA 3 t m3 Pm3) (Back _ Fb)Funded _ _ Mid);lia.
+refine(Stops middle(Back _(Ygx _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
Qed.
End Qdb4.
Module Qdb5.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Ql3 QaI Qab QlO QcF Qn6 QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 QaB Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB.
Import QcdD QcT QdQ QgB QcX.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(Ye2,YaX(dec_clock x))=(None,a) ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->evaluate(Yf8,ep)=(None,b) ->eval(YcU(dec_clock x)b(strlit "done"))Yaq=eval x Yaq.
Proof.
intros Sel Epi Arm.
pose proof(YeJ(strlit "go") (Ye2,YaX(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "go") (QdQ.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeJ(strlit "go") (Yf8,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcU(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcU;cbn[set_locals locals];rewrite YcLV;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yg7(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yaq=eval x Yaq)by(unfold Yaq;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import Qa3.
End Qdb5.
Module Qdb6.
Import pan_commonProps.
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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.
Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.
Import Qwq Qfg QJ QcTF QuC QcU QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaI Qbr Qa5 QaR.
Import Qab FrameIterationWork.
Import Parameters.
Import Qao Qa3.
Import QbF.
End Qdb6.
Module Qdb7.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 Qhh Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork QJy.
Import QdKn Qc6 QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QMO Qa3.
  Import Qdax.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Hypothesis Steps:YUF root start.
Hypothesis Rounds:Qdax.paid_rounds root start P rate.
Hypothesis Dear:YbF rate root start YR terminal.
  Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->P s p ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~Ymw u ->rebate u<=4*(n-1)+p.
Theorem refund_loop:forall n p s r t k,YeY s n ->P s p ->has_heap s ->reached root start Yb7 s ->mapped s ->Ymw s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YF Yb7 s=Some k ->k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(YaxT s n Pot)as Positive.
assert(Idle:forall x h,~Ymw x ->has_heap x ->evaluate(Yb7,x)=(r,t) ->source_work YF Yb7 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkfR x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF YR(dec_clock s))as[j J].
assert(Inside:reached root start YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaW,J in W;change(YF(While Yaq YR))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YF Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9N _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YI _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Ymw u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Cost&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Active Rest NT H)as(Sum&Ha);split;[|exact Ha].
lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[|exact Ha].
pose proof(Final s u n p Site M On C Pot Second Heap B Off)as Cap.
destruct(idle_loop_end u r t Off Rest)as[(-> & ->)| ->];lia. }
destruct(YaD YF Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9N _ _ _ B)];change(While Yaq YR)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k;apply Go;auto.
Qed.
End Ledger.
End Qdb7.
Module Qdb8.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ Qap QJ QaR QfC Qh7 Qhh Qa3 Qa5.
Import QaI QaA QbY QQ FrameIterationWork.
Import QdKn Qc6 QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import Qdar QdUJ Qdas Qbr Qdax Qdb7 Qdb4.
Section Spend.
Context {F:Type} (root:prog 64)(start head:state 64 F)(dear deposit last terminal rate:N).
Local Definition tracked(x:state 64 F)p:=money dear deposit last x p/\ Qbr.driver_prefix head x.
Hypothesis Steps:YUF root start.
Hypothesis Rounds:Qdax.paid_rounds root start(money dear deposit last)rate.
Hypothesis Dear:YbF rate root start YR terminal.
Lemma YlH1:Qdax.paid_rounds root start tracked rate.
Proof using Rounds.
intros x u n p k R M A C G(B&Pre)H E On Work.
destruct(Rounds x u n p k R M A C G B H E On Work)as(q&g&Q&Pay).
exists q,g;split;[split;[exact Q|]|exact Pay]. eapply prefix_next;[exact Pre| |exact E].
destruct A as(w&Eval&NZ). unfold Yan;rewrite Eval;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
now rewrite(proj2(N.eqb_neq _ _)C).
Qed.
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,Qbr.driver_prefix head s ->reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->evaluate(YR,dec_clock s)=(None,u) ->~Ymw u ->left u<=liquid s ev.
Theorem YlH2 s t k n p gas:Qbr.driver_prefix head s ->YeY s n ->money dear deposit last s p ->n<=gas+2 ->p<=dear*(gas+2)+deposit+last ->has_heap s ->reached root start Yb7 s ->mapped s ->Ymw s ->evaluate(Yb7,s)=(None,t) ->source_work YF Yb7 s=Some k ->k+rate*room t<=4+8+terminal+2*dear+deposit+last+(4+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Close left.
intros Prefix Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yb7 x ->mapped x ->Ymw x ->clock x<>0 ->YeY x m ->tracked x q ->has_heap x ->evaluate(YR,dec_clock x)=(None,y) ->~Ymw y -> (4+dear)*left y<=4*(m-1)+q).
{ intros x y m q R Map Run Time G(Bank&Past)Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
pose proof(Close x y ev Past R Map Run Time Global Mem Step Stop)as Rem.
destruct Bank as(m1&l&v&Pm&_&_& ->).
pose proof(YEp _ _ _ G Pm)as<-.
assert(S:liquid x ev+1<=m).
{ destruct G as(e0&rec0&c0&E0&R0&Ch& ->).
rewrite Global in E0;injection E0 as<-.
inversion Ch;subst;unfold liquid,YgY;cbn[List.fold_right];unfold YHP;cbn[fst snd];lia. }
nia. }
destruct(Qdb7.refund_loop root start tracked terminal rate Steps YlH1 Dear(fun y=>(4+dear)*left y)Final n p s None t k Pot(conj Q Prefix)Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _ dear A);nia.
Qed.
End Spend.
End Qdb8.
Module Qdb9.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ QJ QaR QfC Qa3 Qa5.
Import QaI QbY FrameIterationWork.
Import QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import Qbr.
End Qdb9.
Module QdbA.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QuM.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qvv QyQ QJ QaR QfC Qa3 Qa5.
Import QaI QbY FrameIterationWork.
Import QcL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Import Qbr.
  End QdbA.
Module QdbB.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ QaI.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI.
Import SourceSemantics.
Import QbJ.
Import list.
Import Parameters.
Import Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcoG QcTC QcoH.
Open Scope N_scope.
Import ListNotations.
Import Qcy8 QaX QI3.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QIH.
End QdbB.
Module QdbC.
Import QcTD.
Import Base.
Import extra.
Import QZ QT Qkh Qjd Qjt Qah QoS Qng Qo6 QbK QQ QbO QaI Qdj Qac Qai QaA Qbn QnL QjS Qob Qee Qaf Qfg QJ Qab Qcf QY QN QG Qap Qoj Qf0 Qak Qaz.
Import HostMemory.
Import BBCopy Qaw Qah QqA QQ Qai QN Qht QG.
Import Parameters SourceSemantics.
Import QU Qat.
Import FrameIterationWork.
Import Qa5 Qjv QnS QkI Qab QgA QfJ QmF QgG Qa3 Qbr Qap QaA QaR Qkn Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qaj Qao QbJ2 QY QJ Qaf QG QbEr QQ QN QT QbEs Qac Qaw Qah Qak Qdj QZ QE7 Q5S Q1p QaI Qai QcK QZE QFK Qxe.
Import panSem.
Import Qbn QJ Qab QY Qaf QN QT QQ Qak Qxe Quq QbK QhK QMb Qac Qdu Qao Qdj.
Import asm.
Import QY QbK Qah Qaw.
Import SourceSemantics Parameters.
Import Qxe QZE QFK.
Import ffi.
Import lemmas.
Import QyQ QZ QN QT QU Qap.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qbn QQ Qaj Qab QbK Quq QaI Qcf Qaz Qaf QG Qah Qak QbJ.
Import list.
Import QG QbK Qfp Qao QaI Qap QaA.
Import QhK Qdu QY QMb Qy8 Qdj QcT8 Qac Quq Qa3 QfS QqY Qx5 QcT9 Qee Qf0 QSk QacX QcH Qai Qaw Qgq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbn Quq Qaj QQ QT Qdu Qdj QN QJ Qab Qac Qaf Qak QZ QU.
Import SourceSemantics.
Import QcT2 QqY QQ QG Qab Qah Qaw QcH Qfg Qai QcTC QcSu Qcy9.
Import QhC QtE QnV QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcf QaI QG Qak Qaj.
Import asm.
Import Qaf QU QhK QaN QaX QZ Qa3 Qa6 Qaj QqY Qbb QQ QbJ Qai.
Import Qa4 QcT9 QHf.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN QQ Qah Qaw QcH Qa5.
Import Qai QY QJ QaI QbK Qer Qa3.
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
Import QyQ QZ QN QT QU Qap.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qbn QQ Qaj Qab QbK Quq QaI Qcf Qaz Qaf QG.
Import SourceSemantics.
Import Qah Qak QbJ.
Import list.
Import Parameters.
Import QG QbK Qfp Qao QaI Qap QaA.
Import QhK Qdu QY QMb Qy8 Qdj QcT8 Qac Quq Qa3 QfS QqY Qx5 QcT9 Qee Qf0 QSk QacX QcH Qai Qaw Qa4 QU QHf Qco8 QjJ QcoA Qfg QcoG QAu QcTC QcoH.
Open Scope N_scope.
Import ListNotations.
Import QAO Qux Qcy8 QaX QI3.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdbB.
Definition YlH3(sys post:S)ev rec gas:=exists u work,reached Yag sys(Seq preparation prepared)u/\evaluate(preparation,u)=(None,post) /\ source_work YF preparation u=Some work/\YiPD u ev rec gas.
Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yag sys -> (forall proc msg,lower<=clock proc ->reached Yag sys Ycl proc ->Ya proc(strlit "msg")msg ->YbQV proc msg/\Ybk proc msg 40<=budget) ->lower<=clock s ->reached Yag sys prepared s ->exists ev rec gas,YjS ev rec[] /\gas<=budget/\YlH3 sys s ev rec gas.
Proof.
intros D start Top Fund Time Site0;pose proof(YOM start sys Top _ _ Site0)as Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(Yl2A start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YOM start sys Top _ _ At0)as At;pose proof(YOM start sys Top _ _ Enter0)as Enter.
destruct(Yl2B start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbQW proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybk en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybk,Yj;rewrite Memory;exact Amount. }
pose proof(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(YeQ input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(YeQ input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiPC en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yx v=Yx z ->YiPD v child rec gas).
{ intros v Eq;apply(YiPE v child rec gas(YzM z v _ _ _ Eq Credit)).
unfold spendable,Ybk,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaD YF preparation u)as(work&W).
exists child,rec,gas;split;[exact Geo|split;[exact Bound|]].
exists u,work;exact(conj At0(conj Prep(conj W(Copy u Back)))). }
Qed.
Theorem YlH4 input ctxt s0 k lower(sys post:S)cap child rec gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower+1<=clock post ->cap<=200000000 ->YjPf start lower cap ->reached QG.entry_call start Yag sys ->YjS child rec[] ->gas<=cap ->YlH3 sys post child rec gas ->Quq.root_credit post child rec gas/\ exists u,reached Yag sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord child).
Proof.
intros D start U P Cut Cap Cases Top Geo Gas(u&work&To&Prep&Work&Meter).
pose proof(YOM start sys Top _ _ To)as Ready.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(At:reached QG.entry_call start preparation u)by(exact(reached_child _ _ _ _ _ _ Ready(seq_left_run _ _ _))).
destruct Meter as((Ev&Cur&Tag) &Value&_).
split;[|exists u;split;[exact(reached_child _ _ _ _ _ _ To(seq_left_run _ _ _))|exact Ev]].
assert(Fund:Quq.root_credit u child rec gas)by(split;[exact(conj Ev(conj Cur(spill_root u child rec Tag)))|lia]).
destruct(YCs u post work(YJ _ _(proj1 M)_ _ At)Prep Work)as[(Same&_)|(en&fin&ret&j&_&Same&Done&Grade&End&Price&Dom&Visit)].
- exact(YzM u post _ _ _ Same Fund).
- assert(Time:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
destruct(YcCv QG.entry_call start lower(lower+1)ltac:(lia)U P)as[U1 P1].
destruct(Yd7Q input ctxt s0 k lower u D U1 P1 At Time)as(actual&R&Low).
rewrite Cur in R;injection R as<-.
destruct(Yd7O input ctxt s0 k u child lower D U1 P1 At Time Ev)as(msg&Link&Ext).
assert(L:Yj en child 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst Same:memory en=memory u);exact Link).
pose proof(Yw5 _ _ _ _ Visit)as ToDepth;rewrite Prep in ToDepth;cbn in ToDepth.
exact(YzM fin post _ _ _ End(Cases u en fin child rec msg gas ret ltac:(lia)At Time ltac:(rewrite Prep;exact Cut)Visit Same(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Geo Low L Ext(YzM u en _ _ _ Same Fund)Done)).
Qed.
Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y1a start lower ->Yib start lower ->reached QG.entry_call start Yag sys ->budget<=16777216 -> (forall proc msg,lower<=clock proc ->reached Yag sys Ycl proc ->Ya proc(strlit "msg")msg ->Ybk proc msg 40<=budget) ->forall h,lower<=clock h+1 ->reached Yag sys driver h ->exists ev rec gas,gas<=budget/\ Quq.root_credit h ev rec gas/\ exists u,reached Yag sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev).
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YLI start lower M(Yab _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcO u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YOR start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjPh input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjPe input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Yl1y sys h(Yl20 start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YOM start sys Top _ _ At0)as At.
destruct(Yl1z sys x(Yl20 start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:exists ev rec gas,YjS ev rec[] /\gas<=budget/\YlH3 sys post ev rec gas).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj0z start proc msg lower M Sources Warm Deploy Child Cut(YOM start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct Meter as(ev&rec&gas&Geo&Cap&Setup).
destruct(YlH4 input ctxt s0 k lower sys post budget ev rec gas D U P ltac:(lia)ltac:(lia)Depth Top Geo Cap Setup)as(Fund&Link).
pose proof(YbOI z x ev rec w gas(YzM post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeQ input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qcf.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:Quq.root_credit last ev rec gas).
{ apply(Yj0Z entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(Yko x ev))as[Quiet|Busy].
- apply(YzM x t _ _ _);[|exact Launch].
exact(Yd8L x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj0b e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yl e));rewrite Frame;exact Mx).
assert(Ce:Quq.root_credit e ev rec gas)by(exact(YzM x e _ _ _(f_equal(@Yx _)Frame)Launch)).
exact(YzM e t _ _ _(Yj0c e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YCk _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (reached_trans _ _ _ _ _ _ Act Inside)Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(conj(YzM last h _ _ _ End Final)Link)).
Qed.
End QdbC.
Module QdbD.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaN QJ Qdc Qak QaI QN QT Qvv.
Open Scope N_scope.
Definition open_mark:=Yfu "child".
Definition root_open:=DecCall(strlit "child")One(strlit "frame_open") [loc "msg";Const(n2w 0)] (Seq Skip(Seq preparation prepared)).
Example YaxL:prefix_target open_mark[strlit "msg"]Ycl=Some root_open.
Proof. reflexivity. Qed.
Local Opaque Ycl preparation prepared Yi evaluate.
Local Lemma root_lookup tab(msg:word 64)pc ls sh:FLOOKUP tab(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)) ->lookup_code tab(strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->pc=Yh guestFn_frame_open/\FLOOKUP ls(strlit "msg")=Some(ValWord msg) /\FLOOKUP ls(strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
Import QcT8 Qfp.
End QdbD.
Module QdbE.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qdu QcL.
Open Scope N_scope.
Import ListNotations.
Import QI3 Qfg.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qa3 QaI.
Import Parameters.
Import words.
End QdbE.
Module QdbF.
Import QhC QtE QbE QCu QnV QcW QY.
Import QaJ Qwo.
Import Qby QGw QaL Qao Qac Qan Qai QaT Qah Qaw Qqk QxX QdR QxH QbW Qag QbS QT2 QaX QaN QQ QjL Qgm QoN Qbt QJ QN Qae Qbs Qba Qad Qt2 QDE QZF Qb3T QRW QTW QcH2 Qab Qdw QaE QbRB Qaj QcHW QPz Qaa QZ QU.
Import panSem.
Import QBb Qaw Qb4E Q7y QSP QjA QcF QT QG QQ QJ Qaf Qac Qae Qg2 Qar Qat QaC QbS.
Import SourceSemantics.
Import Qai Qd2 Qan QY QU Qad.
Import panProps.
Import QER Qah QjQ QOj QT9.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QgW QUl Qbl1 Qbfi QdU QeB Qat QT QU Qan Qah QQ QbO Qai QJ Qab Qaj QcRE QmM QfL Qpv QnN QY QN Qar QG QcTd Qag Qbg QaV Qaf QlU Qkf Qau Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG Qaj.
Import asm.
Import panLang.
Import Qaf QU QhK QaV QaN QcW QdR QaX QZ Qa3 Qa6 Qgm Qad Qaj Qaa Qbb QQ Qbt QbJ.
Import Parameters.
Import lemmas.
Import QoN QjL Qba Qt2 Qaa Qwo QxX Qgs Qb7 QcoE QcoD Qx1 Qago QC2 QjV QRO QcoF QAu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
  Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64), (Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\ (w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n log+YP<=w2n arr+128/\w2n arr+128<=floor) /\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\ w2n msg+176<=w2n packet/\ YDj mid bs tx log msg fence first(Yai base packet stop) /\ YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yai base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(YemW s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(YhnE s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold YbC in*;now rewrite Gl|].
split;[apply(Yhn9 s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yj in*;now rewrite Mem|].
split;[apply(YI0 s t msg);[unfold Yj;now rewrite Mem|exact Loc]|].
exact(Yg37 s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
  Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->Yft Yig Y3L YvT p=false ->reached QG.entry_call start p en ->YgM start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=YoR(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry Yig creation_child_mark before_creation)(functions guestAst)=true/\ Yft Yig creation_child_mark before_creation QG.entry_call=true/\ Yft Yig creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start creation_body en ->YgM start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybdr start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YEi deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\memory mid(msg+n2w 48)%w=memory caller(msg+n2w 48)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qaw.Yab _ _ _ D)as B.
destruct(Yj0h start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YJ _ _ C _ _ W)as Cw.
pose proof(Yay _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbdZ _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YJs start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yj w msg 24=Word ptr)by(unfold Yj;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj0g w caller msg ptr Cw Mw(Y15 u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:Ypy u msg).
{ apply(Ybdp start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y15 u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YMB w caller YdO hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yac hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YA6 key(Reflected key In)w caller YdO hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yn in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbJ _ _ _ _ At),(YbJ _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yj u msg 24=Word(n2w 0)).
{ pose proof(Yj0i w caller msg Cw Mw RegionW Path)as Z;unfold Yj in*;now rewrite<-Mem. }
assert(Zero:Yj caller msg 24=Word(n2w 0)).
{ unfold Yj in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YM1(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y80 u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yam caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YdZ caller bs tx msg fence first(Yai base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(YdU7 start w C W)as(d&Init&From).
pose proof(YJ _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaj _ _ JK _ _ _ _ Codeq StableJ(reached_trans _ _ _ _ _ _ From Branch))), <-(proj2(Yaj _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiQx input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(reached_trans _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:YgM start deploy x).
{ destruct(range_below_output start w Ybe C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(YhnD u caller(locals u)target bs tx msg fence first hp stop base(YJ _ _ C _ _ At) (Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(YemV u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhnH u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhnI u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg37 u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj0m input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 48)%w)x mid val hp stop D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a ->;lia)Incl ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YA;lia]) (conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhn4 caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a ->;lia) (Ygs caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
  Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\ QJ.entry_call b(strlit "account_deployable")YEi deploy ls rt/\ evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yx v=Yx mid.
Proof.
intros Map Site Msg;destruct(YeO _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(Ypg++[seq_first;conditional_yes;binding_tail;seq_second])YhF en creation_call v)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVy en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdO u)by(exact(reached_trans _ _ _ _ _ _ At(YdG _ _ _ _ _ Prefix))).
rewrite(proj2 YrR)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrR)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YKA c)in Bind.
change(child_run YKA c creation_call z)in Guard.
destruct(YlU _ _ _ _ _ _ _ _ b c YbVx(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKA in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCM Ytp panLang.Skip,_)=(None,_) |- _=>apply YbVw in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qch.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YEi p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->memory mid(m+n2w 48)%w=memory s(m+n2w 48)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(YoR(strlit "process_message"))Yfn s creation_body en ->lower<=clock s ->memory s(m+n2w 48)%w=memory en(m+n2w 48)%w.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybdr start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qch.entry_body s _ _ _ _ _(YJ _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybdr start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbdZ _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbJ _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YJ _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data) (eq_trans(YbJ _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop& (Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 48)%w=w2n m+48)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj0o input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 48)%w)en s packet stop D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YA;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End QdbF.
Module QdbG.
Import Qaa Q4f.
Import QhC QtE Qba QeA QbE Qgm QGw QCu QnV QcW QY.
Import Qwo Qby QGc Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaI QG Qak.
Import asm.
Import Qaf QU QhK QaN QcW QdR QaX QZ Qa3 Qa6 Qgm Qbb QQ Qbt QbJ QoN QjL Qba Q4f Qaa Qwo Qco6.
Import Qa4 QHf.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN QQ Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaI Qba Qaf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qwo Qy8 QGc Qby QdR QcT8 Qac Qa3 Qbt Qa4 QU QHf Qfg QcoG QcTC QcoH.
Open Scope N_scope.
Import ListNotations.
Import QAO Qcy8 Qwo Qco6 Qgm QaX.
Local Opaque evaluate Yi guestAst.
Import QI3 Qdap QdbF.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yag sys).
Hypothesis Sources:Ybdr start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcO u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YOR start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")ptr ->YY2 s ptr.
Proof. intros T R N;exact(proj1(Yj0X start s ptr lower Map Sources(fun z=>Warm z ptr)T(YOM _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yag sys YhF wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Ybk s msg 48=Ybk wrapper base 48.
Lemma route_low s ptr:lower<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlGT _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")msg ->YY2 s msg/\low s msg) ->reached Yag sys(YrI(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypg++[seq_first;conditional_no])YhF entry(YrI(strlit "process_message"))last)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(YVy entry u p C Prefix)as(Slot& ->);apply YbSA in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypy entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd61 entry u _ msg C Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybk,Yj in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")m ->YY2 s m) ->reached Yag sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yag sys YhF en/\Ya en(strlit "msg")msg/\Yj last msg 48=Yj en msg 48.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YOM _ _ Top _ _ At0)as At.
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypg++[seq_first;conditional_yes;binding_tail;seq_second])YhF en creation_call last)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVy en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdO u)by(exact(reached_trans _ _ _ _ _ _ At(YdG _ _ _ _ _ Prefix))).
rewrite(proj2 YrR)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrR)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YJ _ _(proj1 Map)_ _ Inside)|rewrite(YbJ _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YKA c)in Bind.
change(child_run YKA c creation_call z)in Guard.
destruct(YlU _ _ _ _ _ _ _ _ b c YbVx(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKA in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCM Ytp panLang.Skip,_)=(None,_) |- _=>apply YbVw in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Ypy en msg)by(exists hp,fp,sp;auto).
pose proof(Yd61 en b _ msg(YJ _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yj;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yag sys Yfn s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yag sys creation_body en/\Ya en(strlit "msg")msg/\Yj s msg 48=Yj en msg 48.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YOM _ _ Top _ _ R0)as R.
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YJ _ _(proj1 Map)_ _ R)|rewrite(YbJ _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(YmY _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(Yts _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj0u _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yj;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yag sys Ycl s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl25 start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl25 start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yj en msg 48=Yj v msg 48)by(unfold Yj;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybk in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybk,Yj in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdbG.
Module QdbH.
Import Qc3f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT Qag QU Qan QaJ QQ Qac QJ QY QN Qak QiG.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaI QY Qab Qak Qac QaJ QU Qan Qay Qbx QaD Qg1 Qmo Qb2 QbX QdT Qa8 Qce Qdz QeO QiG Qpl QXx Q2O QoT QHv QUc Qk4 QqQ QRO QcGj QwK QH3 QtM QFd QcHr Q2n QcHs Q9q QHw QcHx QLg QcCl QbY0 QcCY QaE Qa4 QHf QcI4 QkH QAy Qd2.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import QdDv.
Definition range_payload_catalogs {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,Yk3d start pl/\YOR start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs.
Theorem range_payload_for input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhqP eligible start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yhps input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yehx input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yei0 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9d input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhn3 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YevP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygp b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YO7 b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh7c start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXN start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YX5 input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaj _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydu YoY=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaj _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydu YoY=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjN,b)=(None,bret) ->lower+1<=clock bret -> (Ygp b bo arr pl rows n bs ws b/\Yky b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygp b bo arr pl rows n bs ws bret/\Yky bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjN b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4x input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylm b Yjo h ->evaluate(YgE,h)=(None,hret) ->lower+1<=clock hret -> (Ygp b bo arr pl rows n bs ws h/\Yky h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygp b bo arr pl rows n bs ws hret/\Yky hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjo h YgE h).
{ change(reached(Seq YgE YhP)h YgE h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4x input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yen YfA)init ->lower+1<=clock init ->Ygp b bo arr pl rows n bs ws init/\Yky init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhq8 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yeve b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yevb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp b bo arr pl rows n bs ws init/\Yky init bs bo)by(intros init R;pose proof(JointAt init R(Yevb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhpt start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfl start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yag x ->lower+1<=clock x ->Ygp b bo arr pl rows n bs ws x/\Yky x bs bo).
{ intros x Rx Tx.
exact(Yevd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Ygp b bo arr pl rows n bs ws u ->Ygp b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yevl start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yag pre ->lower+1+1<=clock pre ->Ylp bo arr pl rows n bs(fun c=>c=ws)pre ->Yky pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhpx input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
destruct(YnR input ctxt s0 k b(lower+1)D U P Tb Rb)as(pl' &hdr' &bo' &count' &_&Nibble&Front&Payload&_).
unfold Ya in Pl,Payload;rewrite Pl in Payload;injection Payload as<-.
pose proof Cat as((_&_&PlBs&_) &_).
exists bo,arr,pl,rows,n,bs,ws,bo;split;[destruct(OriginBeaconDispatchWorld.beacon_payload_world input ctxt s0 k b(lower+1)pl D U P Rb Tb Pl)as(? & ? & ? &O);exact O|].
split;[exact Wc|split;[lia|split;[exact JB|split;[exact Nibble|split;[exact Front|lia]]]]].
Qed.
Theorem range_payload_package input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg8 start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros D start U P Res.
refine(range_payload_for input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhRD input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgOh Yk3 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhg2 input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhfi Yk3 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QdbH.
Module QdbI.
Import QhC QtE QbE QCu QnV QcW QY.
Import QaJ Qwo.
Import Qby QGw QaL Qao Qac Qan Qai QaT Qah Qaw Qqk QxX QdR QxH QbW Qag QbS QT2 QaX QaN QQ QjL Qgm QoN Qbt QJ QN Qae Qbs Qba Qad Qt2 QDE QZF Qb3T QRW QTW QcH2 Qab Qdw QaE QbRB Qaj QcHW QPz Qaa QZ QU.
Import panSem.
Import QBb Qaw Qb4E Q7y QSP QjA QcF QT QG QQ QJ Qaf Qac Qae Qg2 Qar Qat QaC QbS.
Import SourceSemantics.
Import Qai Qd2 Qan QY QU Qad.
Import panProps.
Import QER Qah QjQ QOj QT9.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QgW QUl Qbl1 Qbfi QdU QeB Qat QT QU Qan Qah QQ QbO Qai QJ Qab Qaj QcRE QmM QfL Qpv QnN QY QN Qar QG QcTd Qag Qbg QaV Qaf QlU Qkf Qau Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG Qaj.
Import asm.
Import panLang.
Import Qaf QU QhK QaV QaN QcW QdR QaX QZ Qa3 Qa6 Qgm Qad Qaj Qaa Qbb QQ Qbt QbJ.
Import Parameters.
Import lemmas.
Import QoN QjL Qba Qt2 Qaa Qwo QxX Qgs Qb7 QcoE QcoD Qx1 Qago QC2 QjV QRO QcoF QAu QdDv QdbH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
  Definition YlH5(start s:S)(a:word 64):Prop:= (forall pl,Yk3d start pl ->w2n pl<=w2n a) /\ 88<=w2n a/\ (forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n a+24<=w2n bs).
Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),Yk3d start pl/\ (Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\ (w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n log+YP<=w2n arr+128/\w2n arr+128<=floor) /\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\ w2n msg+176<=w2n packet/\ YDj mid bs tx log msg fence first(Yai base packet stop) /\ YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yai base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Origin|].
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(YemW s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(YhnE s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold YbC in*;now rewrite Gl|].
split;[apply(Yhn9 s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yj in*;now rewrite Mem|].
split;[apply(YI0 s t msg);[unfold Yj;now rewrite Mem|exact Loc]|].
exact(Yg37 s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
  Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->Yft Yig Y3L YvT p=false ->reached QG.entry_call start p en ->YgM start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=YoR(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry Yig creation_child_mark before_creation)(functions guestAst)=true/\ Yft Yig creation_child_mark before_creation QG.entry_call=true/\ Yft Yig creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start creation_body en ->YgM start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybdr start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YEi deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\forall a,YlH5 start caller a ->memory mid a=memory caller a.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qaw.Yab _ _ _ D)as B.
destruct(Yj0h start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YJ _ _ C _ _ W)as Cw.
pose proof(Yay _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbdZ _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YJs start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yj w msg 24=Word ptr)by(unfold Yj;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj0g w caller msg ptr Cw Mw(Y15 u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Origin&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:Ypy u msg).
{ apply(Ybdp start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y15 u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YMB w caller YdO hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yac hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YA6 key(Reflected key In)w caller YdO hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yn in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbJ _ _ _ _ At),(YbJ _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yj u msg 24=Word(n2w 0)).
{ pose proof(Yj0i w caller msg Cw Mw RegionW Path)as Z;unfold Yj in*;now rewrite<-Mem. }
assert(Zero:Yj caller msg 24=Word(n2w 0)).
{ unfold Yj in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YM1(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y80 u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yam caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YdZ caller bs tx msg fence first(Yai base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(YdU7 start w C W)as(d&Init&From).
pose proof(YJ _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaj _ _ JK _ _ _ _ Codeq StableJ(reached_trans _ _ _ _ _ _ From Branch))), <-(proj2(Yaj _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiQx input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(reached_trans _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:YgM start deploy x).
{ destruct(range_below_output start w Ybe C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(YhnD u caller(locals u)target bs tx msg fence first hp stop base(YJ _ _ C _ _ At) (Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(YemV u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhnH u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhnI u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg37 u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
pose proof Regs as(? & ? & ? & ? &_&_&_&BX&XF&FM&_&_&Bkey&_).
destruct(Yj0m input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(YlH5 start caller)x mid val hp stop D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a(L&_);exact(L pl Origin))Incl ltac:(intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia]) (conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhn4 caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a(_&_&H);specialize(H bs Bkey);lia) (Ygs caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact Keep].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[exact Origin|].
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
  Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\ QJ.entry_call b(strlit "account_deployable")YEi deploy ls rt/\ evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yx v=Yx mid.
Proof.
intros Map Site Msg;destruct(YeO _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(Ypg++[seq_first;conditional_yes;binding_tail;seq_second])YhF en creation_call v)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVy en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdO u)by(exact(reached_trans _ _ _ _ _ _ At(YdG _ _ _ _ _ Prefix))).
rewrite(proj2 YrR)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrR)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YKA c)in Bind.
change(child_run YKA c creation_call z)in Guard.
destruct(YlU _ _ _ _ _ _ _ _ b c YbVx(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKA in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCM Ytp panLang.Skip,_)=(None,_) |- _=>apply YbVw in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qch.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YEi p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->forall a,YlH5 start s a ->memory mid a=memory s a.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(YoR(strlit "process_message"))Yfn s creation_body en ->lower<=clock s ->forall a,YlH5 start en a ->memory s a=memory en a.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybdr start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qch.entry_body s _ _ _ _ _(YJ _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybdr start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbdZ _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbJ _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YJ _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data) (eq_trans(YbJ _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin& (Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_&Bkey&_).
refine(Yj0o input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(YlH5 start en)en s packet stop D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg).
- intros a(L&_);exact(L pl Origin).
- intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia].
- intros a(_&_&H);specialize(H bs Bkey);lia.
- intros a(_&_&H);specialize(H bs Bkey);lia.
Qed.
End QdbI.
Module QdbJ.
Import Q4f.
Import QhC QtE Qba QeA QbE Qgm QGw QCu QnV QcW QY.
Import Qwo Qby QGc Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaI QG Qak.
Import asm.
Import Qaf QU QhK QaN QcW QdR QaX Qa3 Qa6 Qgm Qbb QQ Qbt QbJ QoN QjL Qba Q4f Qwo Qco6.
Import Qa4 QHf.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN QQ Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QaI Qba Qaf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qwo Qy8 QGc Qby QdR QcT8 Qac Qa3 Qbt Qa4 QU QHf Qfg QcoG QcTC QcoH.
Open Scope N_scope.
Import ListNotations.
Import QAO Qcy8 Qwo Qco6 Qgm QaX.
Local Opaque evaluate Yi guestAst.
Import QI3 Qdap QdbI.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yag sys).
Hypothesis Sources:Ybdr start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcO u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YOR start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")ptr ->YY2 s ptr.
Proof. intros T R N;exact(proj1(Yj0X start s ptr lower Map Sources(fun z=>Warm z ptr)T(YOM _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yag sys YhF wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Context(a:word 64) (Bound:w2n a+8<=w2n base+176) (Band:forall q u,reached Yag sys q u ->YlH5 start u a).
Definition low(s:S)msg:=msg=base/\memory s a=memory wrapper a.
Lemma route_low s ptr:lower<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlGT _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")msg ->YY2 s msg/\low s msg) ->reached Yag sys(YrI(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypg++[seq_first;conditional_no])YhF entry(YrI(strlit "process_message"))last)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(YVy entry u p C Prefix)as(Slot& ->);apply YbSA in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypy entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd61 entry u _ msg C Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Keep.
unfold low in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yag sys YhF s ->Ya s(strlit "msg")m ->YY2 s m) ->reached Yag sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yag sys YhF en/\Ya en(strlit "msg")msg/\memory last a=memory en a.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YOM _ _ Top _ _ At0)as At.
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypg++[seq_first;conditional_yes;binding_tail;seq_second])YhF en creation_call last)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVy en u p(YJ _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdO u)by(exact(reached_trans _ _ _ _ _ _ At(YdG _ _ _ _ _ Prefix))).
rewrite(proj2 YrR)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YrR)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YJ _ _(proj1 Map)_ _ Inside)|rewrite(YbJ _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YKA c)in Bind.
change(child_run YKA c creation_call z)in Guard.
destruct(YlU _ _ _ _ _ _ _ _ b c YbVx(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YKA in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCM Ytp panLang.Skip,_)=(None,_) |- _=>apply YbVw in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Ypy en msg)by(exists hp,fp,sp;auto).
pose proof(route_low en msg ltac:(lia)At0 Me)as Gas.
pose proof(Yd61 en b _ msg(YJ _ _(proj1 Map)_ _ At)Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
specialize(Keep a(Band _ _(reached_trans _ _ _ _ _ _ At0(YdG _ _ _ _ _ Prefix)))).
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yag sys Yfn s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yag sys creation_body en/\Ya en(strlit "msg")msg/\memory s a=memory en a.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl24 start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YOM _ _ Top _ _ R0)as R.
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YJ _ _(proj1 Map)_ _ R)|rewrite(YbJ _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(YmY _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(Yts _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj0u _ _ _ Path)Time a(Band _ _ R0))as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
exact Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yag sys Ycl s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl25 start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl25 start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Transfer).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:memory en a=memory v a)by(now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Transfer.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdbJ.
Module QdbK.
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
Import alignment.
Import Qb2 QT Qcb Qai QJ QN QG Qk4.
Import words.
Import Qai5 Qk4 Qbs QaI Qay Qai.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import QG Qaz Qak QQ Qdk Qgj QaX Qae Qac Qah QaT Qan QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qcb Qau Qfq Qa7 QbJ Qo4 Qr3 Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP Qcb Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qc0 QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QjB QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qcb Qau Qay Qbs Qai QN QT QJ QU QG QQ QaX Qae Qac Qah QaT Qan Qab QbJ Qo4 Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import QjB Qay Qc0 Qo4 QN1 QZY Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qae Qbs.
Import Base.
Import Qat Qan QaN Qfx Qfp Qau Qay QU Qbs QhK QcYT QcYU QT Qah QQ QaI Qac Qai QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qk4 Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qcb Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import Qay.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qan Qah Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QdT Qb2 QaI QT QU Qaz Qao QN QQ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qai Qet QRx.
Import Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qai Qof QUp Qhi Qhl Qj0 Qdk QBb Qah Qfp QTO Qf1 QbJ Qo4 QqB Qha Qa7 Qeg.
Import Qan.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qay Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab Qaz Qak QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qc0 Qfq Qay QKk QEz Qdr QDu QK5 QaN Qdk Qgj QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import Qan QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 Qae QbRb Qac Qah QU.
Import QO2 QPC Qof Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qaz Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qak Qaz QqA Qht Qay QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab Qac QgA QfJ QmF Qae Qan QgG Qa3 Qbr QaR Qkn Qah QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qss Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q6D Q8A.
Import QcHx QoT Qay Qk4 QiG QUK Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal Qgj QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt Qak Qac QeS Qev Qdr Qab Qdk Qdz QaP Qti QT QU Qcb Qan QQ QJ QN QjB Qaz QEx Qau Qiq Qat QG Qae Qai QaT Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h Qh6 QSE QeO QdT QEs Qc0 QbX QqP Qma QTp.
Import QQ1 QcqF QG QJ QN QT QU QQ Qac Qah Qai Qak Qdz QbX QqP Qma Qc0 Qcb Qvt QCW Qae QeS QwK QiG QcqB QcqC.
Import QjB Qc0 QCW Qvt Qti QEs Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi Qdr QqC Qmr QJ Qai QQ QG QN QT Qac Qev.
Import Qcpo Qsf QcvA QPS QcqA.
Import Qcb Qab QU Qa7 QaT Qau Qae QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA Qan ProtectedGlobal.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QUF QzZ Qtm Qh6 Qsb QTp Qk4 QdDx QdDy QdDz QdDc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition low_kept(start:S)(cell:word 64)(b u:S):=forall a,Yk3j start a ->w2n a<=w2n cell+16 ->memory u a=memory b a.
Definition low_count(start b u:S)bo arr pl rows n bs cell:=count_state start u bo arr pl rows n bs cell/\low_kept start cell b u.
  Definition beacon_low_words(start:S)lower:=forall b sys v z cell,reached QG.entry_call start YaO b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->YxO Yk3 b sys ->reached YaO b sysbody sys ->evaluate(sysbody,sys)=(Some(panSem.Return v),z) ->lower<=clock z ->low_kept start cell b z.
Definition transaction_low_words(start:S)lower:=forall bo arr pl rows n bs cell en last v,YHz start bo arr pl rows n bs cell ->reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return v),last) ->lower<=clock last ->count_state start en bo arr pl rows n bs cell ->low_kept start cell en last.
Definition beacon_entered(b:S)lower:=exists sys,reached YaO b sysbody sys/\lower<=clock sys.
Lemma low_kept_trans(start b s t:S)cell:low_kept start cell b s ->low_kept start cell s t ->low_kept start cell b t.
Proof. intros A B a L W;exact(eq_trans(B a L W)(A a L W)). Qed.
Lemma low_spot_88(start:S)a:Ydj start a ->88<=w2n a.
Proof. intros(L&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia. Qed.
Section Steps.
Variables(start:S)(bo arr pl rows:word 64)(n:word 64)(bs cell:word 64)(b:S).
Hypothesis CellBs:w2n cell+24<=w2n bs.
Hypothesis BlockLow:w2n bs+80<=w2n bo.
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Local Abbreviation W s:=(count_state start s bo arr pl rows n bs cell).
Local Abbreviation V s:=(low_count start b s bo arr pl rows n bs cell).
Lemma low_count_step s t:(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->V s ->W t ->V t.
Proof.
intros K(_&L)Wt;split;[exact Wt|];intros a Spot Le.
pose proof(low_spot_88 start a(proj1 Spot)).
rewrite(K a ltac:(lia)ltac:(lia));exact(L a Spot Le).
Qed.
Lemma low_count_frame s t:mapped s ->Yl t=Yl s ->V s ->V t.
Proof.
intros M E Vs;refine(low_count_step s t _ Vs(count_frame start bo arr pl rows n bs cell BlockLow KeyLo s t M E(proj1 Vs))).
intros a _ _;exact(f_equal(fun u:S=>memory u a)E).
Qed.
Lemma low_count_ancestor s t:mapped s ->evaluate(Yrv,s)=(None,t) ->V s ->V t.
Proof.
intros M Run Vs;refine(low_count_step s t _ Vs(Yj9N start bo arr pl rows n bs cell BlockLow KeyLo s t M Run(proj1 Vs))).
destruct(Yj9K start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(hp&H&Lim&Room&Low&Bs).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
intros a _ Hi;exact(proj2(YXK en last bs(n2w 1)a v AtBs Offset Fit ltac:(left;lia)Body)).
Qed.
Lemma low_count_balance_index s t:mapped s ->evaluate(YHF,s)=(None,t) ->V s ->V t.
Proof.
intros M Run Vs;refine(low_count_step s t _ Vs(Yj9M start bo arr pl rows n bs cell BlockLow KeyLo s t M Run(proj1 Vs))).
change YHF with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
reflexivity.
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YC QG.entry_call start lower.
Hypothesis Saved:YB QG.entry_call start lower.
Lemma low_count_fresh s t:lower<=clock t ->reached QG.entry_call start Qc0.fresh_tx_call s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->V s ->V t.
Proof.
intros Cut At Run Vs;refine(low_count_step s t _ Vs(Yj9O start bo arr pl rows n bs cell BlockLow KeyLo lower Mapped Base Paired Saved s t Cut At Run(proj1 Vs))).
destruct(Yj9K start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(q&Hq&_&Room&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ytq start s t lower Mapped Base At Paired Saved ltac:(lia)Run)as(hp&H&_&_&_&_&Keep).
unfold Yn in H,Hq;rewrite H in Hq;injection Hq as<-.
intros a Lo Hi;exact(Keep a Lo ltac:(lia)).
Qed.
Lemma low_count_decoder s t v:lower<=clock t ->reached QG.entry_call start Ym3 s ->evaluate(Ym3,s)=(Some(panSem.Return v),t) ->V s ->V t.
Proof.
intros Cut At Run Vs;refine(low_count_step s t _ Vs(Yj9P start bo arr pl rows n bs cell BlockLow KeyLo lower Mapped Base Paired Saved s t v Cut At Run(proj1 Vs))).
destruct(Yj9K start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(hp&H&_&Room&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ye9t start s t lower v hp Mapped Base Paired Saved ltac:(lia)At H ltac:(lia)Run)as(_&_&_&_&Words&_).
intros a Lo Hi;exact(Words a Lo ltac:(lia)).
Qed.
Lemma low_count_transactions s t: (forall en last v,reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return v),last) ->lower<=clock last ->V en ->V last) ->reached QG.entry_call start Yen s ->evaluate(Yen,s)=(None,t) ->lower<=clock t ->V s ->V t.
Proof.
intros Tx At Run Cut C.
set(inv:=fun u:S=>mapped u/\V u).
assert(Frame:forall u v,Yl v=Yl u ->inv u ->inv v).
{ intros u v Eq(Mu&Cu);split;[change(mapped(Yl v));now rewrite Eq|exact(low_count_frame u v Mu Eq Cu)]. }
assert(Decode:forall u v ret,reached QG.entry_call start Ym3 u ->evaluate(Ym3,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YI _ _ _ _ Eval Mu)|exact(low_count_decoder u v ret Time Site Eval Cu)]. }
assert(Body:forall u v ret,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YI _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time Cu)]. }
exact(proj2(Ye9q inv Frame start lower Decode Body s t Mapped At Run Cut(conj(path_mapped _ _ _ _ Mapped At)C))).
Qed.
End Steps.
Section Block.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let root:=QG.entry_call.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbO start high.
Hypothesis Txs:Yfx start lower.
Hypothesis BeaconLow:beacon_low_words start lower.
Hypothesis TxLow:transaction_low_words start lower.
Local Lemma M:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Local Lemma U:YC root start lower.
Proof. intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(unfold lower in Time;lia)A0). Qed.
Local Lemma P:YB root start lower.
Proof. intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(unfold lower in Time;lia)X Y). Qed.
Local Lemma Systems:Ymx start lower.
Proof. exact(YwP input ctxt s0 k high D U0 P0 Seeds). Qed.
  Lemma beacon_return b ret cell:reached root start YaO b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->evaluate(YjN,b)=(None,ret) ->lower<=clock ret ->beacon_entered b lower/\low_kept start cell b ret.
Proof.
intros Rb Ws Run Time.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&_&Eq).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(rewrite Eq in Time;exact Time).
pose proof(evaluate_clock _ _ _ _ Body)as Tick.
set(sys:=set_locals ls(dec_clock b))in*.
assert(Rs:reached YaO b sysbody sys).
{ assert(Rc:reached YaO b YjN b)by(change YaO with(Seq YjN Yoh);eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite(proj2 beacon_call_shape)in Rc;eapply reached_child;[exact Rc|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look(Ykw _ _ _ _ Run))). }
split;[exists sys;exact(conj Rs(N.le_trans _ _ _ Tm Tick))|].
intros a Spot Le;rewrite Eq;change(memory mid a=memory b a).
exact(BeaconLow b sys rv mid cell Rb Ws ltac:(exists vs,sysbody,ls,rt;exact(conj Vals(conj Look eq_refl)))Rs Body Tm a Spot Le).
Qed.
Lemma witness_room b cell bs:reached root start YaO b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->beacon_entered b lower ->w2n cell+128<=w2n bs/\Yk3i start(w2n cell+40).
Proof.
intros Rb Ws Bs(sys&Rs&Time).
destruct(Yk3k input ctxt s0 k b sys lower D U P Rb Rs Time)as(w&bs1&lo&hi&Ws1&Bs1&Room&_).
rewrite Ws in Ws1;injection Ws1 as<-;rewrite Bs in Bs1;injection Bs1 as<-.
split;[exact Room|].
intros b1 w1 Rb1 Ww;pose proof(Yfl start b b1(proj1 M)Rb Rb1)as<-.
rewrite Ws in Ww;injection Ww as<-;lia.
Qed.
  Lemma history_entry_low b h hargs ls rt vs:reached root start YaO b ->QUK.history_cache_origin b h hargs ->reached root start Yjo h ->extra.OPT_MMAP(eval h)hargs=Some vs ->lookup_code(panSem.code h)(strlit "process_unchecked_system_transaction")vs=Some(sysbody,(ls,rt)) ->clock h<>0 ->forall v z,evaluate(sysbody,set_locals ls(dec_clock h))=(Some(panSem.Return v),z) ->lower<=clock z ->let sys:=set_locals ls(dec_clock h)in reached root start sysbody sys/\beacon_entered b lower/\exists bo arr pl rows n bs cell,Yk39 s0 k b bo arr pl rows n bs cell/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ low_count start b sys bo arr pl rows n bs cell/\low_count start b z bo arr pl rows n bs cell.
Proof.
intros Rb Origin Rh Vals Look Fuel v z Run Cut sys.
destruct(Yi0I input ctxt s0 k lower D U P Systems b h hargs ls rt vs Rb Origin Rh Vals Look Fuel v z Run Cut)as(Rs&bo&arr&pl&rows&n&bs&cell&Facts&Cs&Cz).
pose proof Facts as(_&Places&_).
pose proof Places as(b1&Rb1&_&Ws&Bs&_).
pose proof(Yfl start b b1(proj1 M)Rb Rb1)as<-.
pose proof Origin as(_&_&z0&RunB&Thz&Fr).
pose proof(evaluate_clock _ _ _ _ Run)as Tick.
destruct(beacon_return b z0 cell Rb Ws RunB ltac:(change(clock z<=clock h-1)in Tick;lia))as(Entered&LowB).
destruct(witness_room b cell bs Rb Ws Bs Entered)as(Room&Top).
assert(LowS:low_kept start cell b sys).
{ intros a Spot Le;change(memory h a=memory b a).
exact(eq_trans(f_equal(fun u:S=>memory u a)Fr)(LowB a Spot Le)). }
split;[exact Rs|split;[exact Entered|]].
exists bo,arr,pl,rows,n,bs,cell;split;[exact Facts|split;[exact Ws|split;[exact Bs|split;[exact(conj Cs LowS)|split;[exact Cz|]]]]].
refine(low_kept_trans start b sys z cell LowS _).
intros a Spot Le.
exact(system_call_keeps_low input ctxt s0 k high D U0 P0 Seeds(Yk3g input ctxt s0 k high D U0 P0 Seeds)bo arr pl rows n bs cell sys z v Places Rs Run Cut(proj1 Cs)(w2n cell+40)ltac:(lia)Top a(proj1 Spot)ltac:(lia)).
Qed.
End Block.
End QdbK.
Module QdbL.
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
Import alignment.
Import QJW Qb2 QT Qcb Qai QJ QeF QY QN QG Qk4.
Import words.
Import Qai5 Qk4 Qbs QaI Qay QaW Qai.
Import QN QT QJ Qaf QaN Qc4 QbT QU ProtectedGlobal.
Import QG QaY QQ QY Qgj QaX Qac Qah QaT Qaw Qan QeS QgU QaJ Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qcb Qau Qfq Qa7 QbJ Qr3 Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP Qcb Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ Qat Qcb QeF Qau Qay Qbs Qcy QcC Qai QN QT QJ QU QG QQ QY QaX Qac Qah QaT Qaw Qan Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import Qay QaW QaJ QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QY QN Qbs.
Import Base.
Import Qaw Qat Qan QaN Qfx Qaf Qfp Qau Qay QU QaW Qbs QhK QcYT QcYU QT Qah QQ QaI Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ QJW QNW Qk4 Qdz QJX.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz Qcv Qcy QcfU QcfT QcfS QcfK QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Qew Qqx Qat Qcb QeF Qpe Q0K QlO QhE Qjw QcU QcF Qfp QbT Q5Q Q0v Qo2 Qd2 Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK QcC QTv.
Import QwG Qxp QhK.
Import Qng.
Import Qay.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qan Qah Qaw Qke QBE Qsu Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qaf QIH QJd QG QdT Qb2 QaI QT QU Qao QN QQ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai QaW Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6 QaY.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 QRs QbRT QgG Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import QbT Qai Qof QUp Qhi Qhl Qj0 QBb Qah Qaw Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import Qan.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN Qbgf QbO Qt4 QcQA Q7d QcQY QcQB Qay QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaY QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qaf Qa5 QaR Qab QU.
Import Qao FrameIterationWork.
Import QY Qer Qcw Qkc QcF Qbs QaW Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import QbT Qc4 QKw Qhl QaJ Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq Qay QKk QEz Qdr QDu QK5 QaN Qgj QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import Qan QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau Qcv.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Qaw.
Import Q73 QaW QbRb Qac Qah QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaX QT Qom Qaf QaMh Qzs QQ QCy Qcw QAm QaY QbLX QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ Qai QY QN QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qaf Qoj QaJ Qay QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY Qjv QkI Qab Qac QgA QfJ QmF Qan QgG Qa3 Qbr QaR Qkn Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qss Qg1 Qmo QSD.
Import QcXN.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qo7 Qpz QcQ8 QcR0 QhE QbF Qa3 Qtg Q0K QlO Qo2 QcSL Q0v Qoi Qd2 Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF QJX Q6D.
Import QbY0 QcCY Qc3f QSE Q9q QcHx Qay Qk4 QiG QTv QcpZ Q5I QTp Qcpa.
Import QbT QfA Qeg QaN Qc4 ProtectedGlobal Qgj QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QaY Qah Qaw.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qac QaJ QaW QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT QU Qcb Qan Qma QQ Qaf QJ QN QEx Qau Qiq Qat QG QY Qpb Qai QaT QHw Quo QtL QPI Qcy Qcv QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T QeF QcC Qa7 QqC QQ1 Qqx Qew QaI QwK QXm QPS QcqA Qtm QcU QdDe QdDh QdDi QdDs.
Import QdDh.TopKept QdDi.TopOpusRangeRequestReturn.
Import QbY0 QcCY Qc3f QHw Q9q QJX QdT Qc3j QcpZ Q5I QNW QcC Qqx Qcv Qcy QaY QaW Q5Q Qc2o QaCp QbT Qaw Qk4 Qcb.
Import QdDh QdE9 QdEC QdDz QdbK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem beacon_low_words_hold input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->beacon_low_words start(high+1).
Proof.
intros D start U0 P0 Seeds b sys rv fin cell Rb Wn Entry Site Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call E0 Time A0;exact(U0 p st f args bd ls sh Full R Call E0 ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Site)as Root.
assert(Tsys:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Tb:high+1<=clock b)by exact(N.le_trans _ _ _ Tsys(Yay _ _ _ _ Site)).
destruct(Yhmx input ctxt s0 k b sys(high+1)D Rb Site Tsys U P)as(bo&arr&pl&rows&n&bs&ws&Ws&Pl&Sw&Low&Cat).
rewrite Wn in Ws;injection Ws as<-.
destruct(YhRR input ctxt s0 k b sys(high+1)bo arr pl rows n bs cell D Rb Pl Root Entry Tsys U P Cat Sw Low)as(_&Frame&_).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yx4 b sys bo arr pl rows n bs cell Mb Frame Cat)as Prior.
pose proof(proj1(proj1 Prior))as Bs.
assert(Gs:globals sys=globals b)by exact(f_equal(fun st:state 64 HostMemory.HostMemory=>globals st)Frame).
assert(Ready:system_entry_ready start sys).
{ destruct(Yj5y input ctxt s0 k sys(high+1)D U P Root Tsys)as(b1&first&B1&F1&Fr1&Rd&_).
pose proof(Yfl start b b1(proj1 M)Rb B1)as<-.
destruct Rd as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&Ent1&Key1&Fit1&Same1).
assert(Eq:Yl sys=Yl first)by exact(eq_trans Frame(eq_sym Fr1)).
exists bo1,arr1,pl1,rows1,n1,bs1,c1.
split;[exact(Yx4 first sys bo1 arr1 pl1 rows1 n1 bs1 c1(path_mapped _ _ _ _ Mb F1)Eq Cat1)|].
split;[|exact(conj Key1(conj Fit1 Same1))].
change(YdQ start(Yl sys)bs1 arr1);rewrite Eq;exact Ent1. }
destruct(Yj6A input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys Ready)as(_&Seed&Index).
pose proof(Index bs Bs)as Link.
assert(KeyLo:w2n bs+80<=w2n(YD bs)).
{ destruct Ready as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&_&Key1&_).
pose proof(proj1(proj1 Cat1))as Bs1;rewrite Bs in Bs1;injection Bs1 as<-;exact Key1. }
assert(Bsb:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by exact(proj1(proj1 Cat)).
assert(Cache:YdQ start sys bs arr).
{ change(YdQ start(Yl sys)bs arr);rewrite Frame.
exact(Yipe input ctxt s0 k b sys(high+1)bs arr D U P Rb Site Tsys Bsb). }
pose proof(first_launch_operand input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys)as Miss.
destruct(QJW.placed_cache_at_beacon input ctxt s0 k sys(high+1)D Root Tsys U P)as(b0&hp&w0&bs0&bo0&item&At0&_&H&_&Bs0&Early&_&Held&_).
pose proof(Yfl start b b0(proj1 M)Rb At0)as<-.
rewrite Bsb in Bs0;injection Bs0 as<-.
pose proof Held as(W0& (_&Ptr0) &_&Above&R0).
rewrite Wn in W0;injection W0 as<-.
assert(Live:forall w q,Yaz sys w q ->q=item).
{ intros w q L;change(Yaz(Yl sys)w q)in L;rewrite Frame in L;change(Yaz b w q)in L.
destruct L as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
rewrite Wn in W;injection W as<-.
refine(Ya8 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
rewrite Ptr0 in Ptr;now injection Ptr. }
destruct(Yk3k input ctxt s0 k b sys(high+1)D U P Rb Site Tsys)as(w1&bs1&_&_&W1&Bs1&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Bsb in Bs1;injection Bs1 as<-.
set(top:=w2n cell+40).
assert(TopBs:top<=w2n bs)by(unfold top;lia).
assert(TopSys:Yk3F sys top)by(intros w q L;rewrite(Live w q L);unfold top;lia).
assert(TopWs:forall w,FLOOKUP(globals sys)(strlit "ws")=Some(ValWord w) ->top<=w2n w+40).
{ intros w Now;rewrite Gs,Wn in Now;injection Now as<-;unfold top;lia. }
assert(Order:forall key,FLOOKUP(globals sys)Ybt=Some(ValWord key) ->forall w q,Yaz sys w q ->Yiq bs key q).
{ intros key _ w q L c len Seg;rewrite(Live w q L)in Seg;left;exact(Early c len Seg). }
pose proof(first_top_words input ctxt s0 k b sys fin high bs pl rows n bo arr cell rv top D Rb Pl Site U0 P0 Cut Run TopBs TopSys Prior Cache KeyLo Low Miss Seeds Link Seed Order)as Kept.
destruct(YXN start b(high+1)M(Yab _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&_).
destruct(YX5 input ctxt s0 k(high+1)D U P before Rbefore ltac:(pose proof(Yay _ _ _ _ ToB);lia))as(be&hpe&Be&_).
rewrite Be in BeB.
pose proof(YhRD input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB)as Room.
pose proof(YgOh Yk3 sys input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)as Band.
destruct(first_join_words top input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhfi Yk3 sys j input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)TopBs TopWs)as(_&_& (_&Join&_& (en&mark&Seen&Inc&Words)) &_).
pose proof(YJ _ _(proj1 M)_ _ Root)as Csys.
assert(After:forall e,reached sysbody sys YeH e ->forall a,w2n YG<=w2n a ->Ybc start a ->w2n a+24<=top ->memory fin a=memory e a).
{ destruct Join as(e1&m1&last&packet&tx&log&buf&dir&floor&msg&fence&tab&stop&Seen1&Out&Inc1&Mark&Exit&Geo&_&Pk&_).
pose proof(YDO sys e1 en Csys Seen1 Seen)as ->.
rewrite Inc in Inc1;injection Inc1 as<-.
intros e At a Sa Na Fa.
pose proof(YDO sys e en Csys At Seen)as ->.
assert(Visit:reached sysbody sys YoD mark)by(eapply reached_child;[exact Seen|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yh8 _ _ _ _ Inc);exact Out).
assert(Ends:high+1<=clock last).
{ pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Mark in T;cbn[snd]in T;exact(N.le_trans _ _ _ Cut T). }
refine(eq_trans(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Exit:memory fin a=memory last a)_).
refine(eq_trans _(Words a(or_intror(conj Fa(conj Sa Na))))).
refine(YhPO start mark last(high+1)packet a rv M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Visit)OutM _ Ends Mark).
pose proof Prior as(_& (_&_&_&_&_&_&_&_&_&_&_&_&_&BoArr&_) &_);lia. }
intros a(Spot&_)Aw.
refine(eq_trans _(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Frame:memory sys a=memory b a)).
refine(low_system_return_passes_addresses input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell rv top D Rb Pl Root Site U P Cut Run Prior KeyLo Kept(ex_intro _ en Seen)After a Spot ltac:(unfold top;lia)ltac:(unfold top in TopBs;lia)).
Qed.
End QdbL.
Module QdbM.
Import Ql6.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat FrameIterationWork Qa5 QaR QQ QaI Qb8 Qai Qb9 QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QaQ QN QG Qa3 Qay Qcu.
Import Qrc Qo7 QcU Qgw QjE Qpe Qah Qh0 Qe4 Qbr QT QaE QsI Qjg.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qao.
Import SiteTracker.
Import Qgp QbF QdP Qcw Qkm QaX QiV Qcu Qkc QcF Qkq QcU QwA Qjw Qtg QjE Qjg QrX QrO QrM QrN Qay QaE.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qjv QkI QgA QfJ QmF QgG Qa3 Qb9 Qbr Qb8 QaR Qkn Qbg QlY QaV Qh0.
Import QT Qag Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob Qaf QJ Qab Qoj Qaw Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qkv Qrq Qe4.
Import panSem.
Import Qwq Qah QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qxl Qsb Qcv8 Qd76 QdZ QaQ QcF Qar.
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
Import QeB Qag Qaw QaV Qah QlY QaE Qce Qbg QQ Qdh Qaf QJ QN QG Qay Qbx.
  Definition YlH6(owns:word 64->N->Prop)(bs b:word 64)(len:N):Prop:=owns b len \/(88<=w2n b/\24<=len/\w2n b+len<=w2n bs+80).
Lemma YlH7 {F}(s:state 64 F)bs tx msg fence first owns:owns(n2w 88:word 64)(w2n bs+80-88) ->YZ s bs tx msg fence first owns ->YZ s bs tx msg fence first(YlH6 owns bs).
Proof.
intros Area(hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|(Lo0&Wd&Hi)]Piece;[exact(Away b len c k Owner Piece)|].
pose proof(Away _ _ c k Area Piece)as Gap.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Gap;destruct Gap;[left;lia|right;lia].
- intros b len[O|(Lo0&Wd&Hi)];[exact(Bounds b len O)|pose proof(Bounds _ _ Area)as(_&_&End);change(w2n(n2w 88:word 64))with 88 in End;lia].
Qed.
Lemma YlH8 k owns bs key:Yca k owns key ->Yca k(YlH6 owns bs)key.
Proof. intros(Fit&Own);split;[exact Fit|intros a Q;destruct(Own a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]]. Qed.
Example driver_after_init_checked:Yft Yd7 YeW1 YeW0 driver=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YlH9 input ctxt s0 k(s:state 64 HostMemory.HostMemory)bs log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n(YD bs)+64<=w2n log.
Proof.
intros D start Site Bs Jn.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&_).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init driver_after_init_checked Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Visit)as(buf&log0&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
destruct journal_globals_fixed as[J0 _];destruct J0 as[Stable All].
rewrite(proj2(Yaj _ _ All _ _ _ _ Cs Stable From)),J in Jn;injection Jn as<-;exact Pre.
Qed.
Theorem YlHA input ctxt s0 k c(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbO start c ->Yq4 start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~YmV s ->Yq6 s c ->exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ forall W:word 64->N->Prop,(forall b len,W b len ->Ydj start b/\88<=w2n b/\24<=len/\w2n b+len<=w2n bs) ->Yf2 W s ->forall x,Qbr.driver_prefix s x ->Yan Yaq x=true ->c<clock x ->forall b len a,W b len ->YA b len a ->memory x a=memory s a.
Proof.
intros D start U P Seeds Heads At Low Open Meter.
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
pose proof H10 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
exists bs;split;[exact Bs|];intros W Reg ClearW.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88))by(apply H6;left;left;right;right;right;right;right;auto).
assert(KeyBo:w2n(YD bs)+64<=w2n log+QaE.YP).
{ pose proof(proj1(H9 _(Qb8.YaxI s)))as Jn;change(FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))in Jn.
pose proof(YlH9 input ctxt s0 k s bs log D At Bs Jn);lia. }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
destruct Init as((Heap&Links) &Placed).
pose proof(YVh s c(fun s:state 64 HostMemory.HostMemory=>(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first(YlH6 owns bs)packet(w2n stop-w2n packet) /\Yaw s) /\Ycp s)Meter)as Fuel.
refine(Yjkx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(YlH6 owns bs)sel W input ctxt s0 k s c D U P Seeds Code At H1 H2 H3 H4 H5 _ H7 H8 H9(YlH7 s bs tx msg fence first owns Area H10)_ H12 H13 H14 H15(or_introl H16)H17 _ H19 Fuel Nib Under _ _ Cover ClearSel _ Sizes KeyBo _ ClearW).
- intros x len M;left;exact(H6 x len M).
- intros key K;exact(YlH8 20 owns bs key(H11 key K)).
- intros ev Ev;destruct(H18 ev Ev)as(cu&ta&A1&A2&A3&A4);exists cu,ta;exact(conj A1(conj A2(conj A3(YlH8 20 owns bs ta A4)))).
- intros b len M;left;exact(SubR b len M).
- exact(conj(conj(conj(YlH7 s bs tx msg fence first owns Area(proj1 Heap))(proj2 Heap))Links)Placed).
- intros p len M;left;exact(Incl p len M).
- intros b len M;destruct(Reg b len M)as(R1&R2&R3&R4);split;[right;repeat split;[exact R2|exact R3|lia]|split;[exact R3|right;exact(conj R1 R4)]].
Qed.
End QdbM.
Module QdbN.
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
Import QT QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qaa QN QT Qa6 QaZ Qao Qbb Qgv QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import Q8m QaBZ Qab Q6p QFf Qdg Qh8 Qaa QZ QaEU QaEV Qbb QaP QaEX.
  Definition YlHB(order:word 64)(cap:N):N:=w2n order+(cap+1)*8.
Lemma YlHC {F}(s t:state 64 F)tab keys nodes order cap rows(top:word 64):YKO s tab keys nodes order cap rows ->YlHB order cap<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->YKO t tab keys nodes order cap rows.
Proof.
unfold YlHB;intros Index Top Dom Endian Keep.
set(u:=set_memory(fun a=>if w2n a+8<=?w2n top then memory t a else memory s a)s).
assert(Low:forall a,w2n a+8<=w2n top ->memory u a=memory t a).
{ intros a La;change((if w2n a+8<=?w2n top then memory t a else memory s a)=memory t a).
rewrite(proj2(N.leb_le _ _)La);reflexivity. }
assert(Iu:YKO u tab keys nodes order cap rows).
{ apply(Ybmr s u tab keys nodes order cap rows Index eq_refl eq_refl).
intros a La;change((if w2n a+8<=?w2n top then memory t a else memory s a)=memory s a).
destruct(N.leb_spec(w2n a+8)(w2n top));[apply Keep;assumption|reflexivity]. }
assert(U1:memaddrs t=memaddrs u)by exact Dom;assert(U2:be t=be u)by exact Endian.
clearbody u.
assert(Du:memaddrs t=memaddrs u/\be t=be u ->YKO t tab keys nodes order cap rows).
{ intros(Dom' &En');destruct Iu as[(Rows&Empty&Lay)|(pos&next&Ready&Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay))as(Lo&R&Hi).
pose proof(proj1(proj2(proj1 Lay)))as K1;pose proof(proj1(proj2(proj2(proj1 Lay))))as K2.
assert(Header:forall off,off<88 ->Yj t tab off=Yj u tab off).
{ intros off O;unfold Yj;symmetry;apply Low;rewrite Yo by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold Yej;rewrite Header by lia;exact Empty|].
apply(Ybc9 u t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Lay].
intros off w Small _(D&V);split;[rewrite Dom';exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(Ybmj u t tab keys nodes order 32 32 cap pos next top 18446744073709551616 Ready);[left;unfold YbZ1;lia| |exact Dom'|exact En'].
intros a[Good|Bad];[symmetry;apply Low;exact Good|exfalso;pose proof(w2n_lt a)as B;change(w2n a<18446744073709551616)in B;lia]. }
apply Du;split;assumption.
Qed.
End QdbN.
Module QdbO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa19 Qa1C Qa0Z Qgn Qa0X QaB Qa18 Qa6 Qa1D.
  Definition due(mode:N):N:=if mode=? 1 then 875 else 221.
Definition pending(mode:N):N:=if mode=? 1 then 875 else if mode=? 2 then 1096 else 0.
Definition balance(bytes:N)fs mode:=242*bytes+439*chain_work fs+pending mode+221.
Lemma reserved_push p q floor fs f:floor<=q ->q+88<=p ->balance(q-floor) (f::fs)2+875<=balance(p-floor)fs 1.
Proof. unfold balance;cbn[chain_work];destruct f;cbn[Ya9y];change(pending 2)with 1096;change(pending 1)with 875;lia. Qed.
Theorem reserved_iteration {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv root ->Ya s YeK(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yis,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybv root' /\ Ya t YeK(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\ balance(w2n sp'-w2n fp)fs' mode+875<=balance(w2n sp-w2n fp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybv root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycw;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold balance;change(pending 1)with 875;change(pending 0)with 0;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAI entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycw;[discriminate|exact Top']|split;[apply Ycw;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|apply reserved_push;assumption]]]]].
Qed.
End QdbO.
Module QdbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qad QrZ QtE Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1 Qa1B Qa1A Qa19 Qa1C QaO Qa6.
  Corollary paid_list_node {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ (YaHS t out next fp sp top fs \/exists f,w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next/\ YaHN t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YaHQ s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)as[Br|(u&final&Frame&Mu&A&Src&Size&G&Mem&Pair)].
- exists(Yac(Yac hp(n2w 272)) (n2w 176));split;[|right;exists(BranchFrame 0);split;[cbn beta iota|exact Br]];destruct O as(_&Heap&_);change(w2n hp<=2952790016)in Heap;pose proof(YaHU hp 272 ltac:(change(w2n hp+272+7<18446744073709551616);lia))as H1;pose proof(YaHU(Yac hp(n2w 272))176 ltac:(change(w2n(Yac hp(n2w 272))+176+7<18446744073709551616);lia))as H2;lia.
- destruct Frame as(Room&Pu&Ou&_&High).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YFL _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n(Yac hp(n2w 32)))).
{ apply(YaHG _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply High,Low]. }
destruct(YaHT u final(Yac hp(n2w 32))fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)as(next&Rise& [Leaf|Ext]).
+exists next;split;[clear -Rise Room;lia|left];unfold YaHS,YaH in*;rewrite G,Mem;exact Leaf.
+exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame;split;[cbn beta iota;clear -Rise Room;lia|]];exact(YaHP final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
Definition paid_step_result {F} (t:state 64 F)out next fp sp top fs(hp:word 64) := (out=YaHY/\ YaH t next fp sp/\ YbA next fp sp/\ witness_chain(memory t) (w2n sp)scratchEnd top fs/\ branch_owners(memory t)top fs(w2n next)) \/YaHS t out next fp sp top fs \/exists f,w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next/\ YaHN t out next fp sp fs top f.
Theorem paid_step_state {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG6 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:QtE.framed s(set_locals ls(dec_clock entry))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHW _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
assert(Ch:witness_chain(memory body_entry) (w2n sp)scratchEnd top fs).
{ eapply(YFL _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];apply High,B|exact Chain]. }
assert(Own:branch_owners(memory body_entry)top fs(w2n hp)).
{ apply(YaHG _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[B _];apply High,B]. }
destruct(YaHZ _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(paid_list_node body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own(proj1 Src) (proj2 Src)List)as(next&Rise&Result).
exists next;split;[exact Rise|right];exact Result.
Qed.
Corollary paid_step_call {F} args pc ls rt(s t:state 64 F)hp fp sp top fs out:lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->mapped s ->YaH s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O Ch Own E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(paid_step_state _ _ hp fp sp top fs p n out)in E;[exact E|exact M|exact P|exact O|exact Ch|exact Own| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdbP.
Module QdbQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z Qgn Qa0X QaB Qa18 Qa6 Qa1D QdbP QdbO.
Definition due(mode:N):N:=if mode=? 1 then 545 else 171.
Definition pending(mode:N):N:=if mode=? 1 then 545 else if mode=? 2 then 716 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
  Definition frame_due f:=match f with ExtensionFrame=>0|BranchFrame i=>717*(15-i)+171 end.
Fixpoint stack_due(fs:list witness_frame):N:=match fs with[]=>0|f::rest=>frame_due f+stack_due rest end.
Definition tally bytes fs mode:=26*bytes+stack_due fs+pending mode+171.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+545<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 716;change(pending 1)with 545;destruct f;cbn[stack_due frame_due];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv root ->Ya s YeK(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yis,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybv root' /\ Ya t YeK(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\ tally(residual hp')fs' mode+545<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybv root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycw;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 545;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAI entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycw;[discriminate|exact Top']|split;[apply Ycw;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdbQ.
Module QdbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa19 Qa1C Qa0Z Qgn Qa0X QaB Qa18 Qa6 Qa1D.
  Definition due {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 545 else if mode=? 0 then if bool_decide(Ya t YeK(n2w 2))then 1 else 171 else 171.
Lemma YlHD {F}(t:state 64 F):due 0 t<=171.
Proof. unfold due;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 545 else if mode=? 2 then 716 else 0.
Definition balance(bytes:N)fs mode:=134*bytes+239*chain_work fs+pending mode+171.
Lemma reserved_push p q floor fs f:floor<=q ->q+88<=p ->balance(q-floor) (f::fs)2+545<=balance(p-floor)fs 1.
Proof. unfold balance;cbn[chain_work];destruct f;cbn[Ya9y];change(pending 2)with 716;change(pending 1)with 545;lia. Qed.
Theorem reserved_iteration {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv root ->Ya s YeK(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yis,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybv root' /\ Ya t YeK(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\ balance(w2n sp'-w2n fp)fs' mode+545<=balance(w2n sp-w2n fp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybv root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycw;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold balance;change(pending 1)with 545;change(pending 0)with 0;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAI entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycw;[discriminate|exact Top']|split;[apply Ycw;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|apply reserved_push;assumption]]]]].
Qed.
End QdbR.
Module QdbS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8t Q8U.
Import Ast.
Import Parameters.
Import Qa10 QbB Qa1I Qa1E Qgn Qa0X Qa19 QfC Qa1J QdbR QdbO QdbQ.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=26*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysa s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysa s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+QdbR.due 0 t<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFw s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHu s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 716.
assert(Z:QdbR.due 0 t=1)by(unfold QdbR.due;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(QdbR.YlHD t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHq in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Ysa s hp fp sp root fs mode ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+QdbR.due mode t<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold YoK in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(QdbR.due 2 t)with 171;change(pending 2)with 716;try change(pending 1)with 545;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAB s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists(26*residual hp);split;[unfold tally;match goal with|- context[QdbR.due 0 ?u]=>pose proof(QdbR.YlHD u)end;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG4 s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHk s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yac hp(n2w 56))<=2952790016)in Upper;unfold tally,residual;cbn[stack_due frame_due];match goal with|- context[QdbR.due 0 ?u]=>pose proof(QdbR.YlHD u)end;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split].
Qed.
End QdbS.
Module QdbT.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaO QQ Qap QaA QbY QsF Qbe.
Open Scope N_scope.
Local Opaque evaluate source_work.
  Fixpoint changed_quote key env(p:prog 64):option N:=if framed key p then Some 0 else match p with|Dec _ _ _ b=>option_map(N.add(YF p)) (changed_quote key env b) |Seq a b=>if framed key a then match Ydr env a,changed_quote key env b with|Some i,Some j=>Some(1+(i+j)) |_,_=>None end else Ydr env p|If _ a b=>match changed_quote key env a,changed_quote key env b with|Some i,Some j=>Some(YF p+N.max i j) |_,_=>None end|_=>Ydr env p end.
Lemma YlHE {F} key env: @Ydp F env ->forall p n,changed_quote key env p=Some n ->forall(s t:state 64 F)k,mapped s ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key<>FLOOKUP(locals s)key ->source_work YF p s=Some k ->k<=n.
Proof.
intros Prices;fix IH 1;intros p n Q s t k M E D W.
replace(changed_quote key env p)with(if framed key p then Some 0 else match p with|Dec _ _ _ b=>option_map(N.add(YF p)) (changed_quote key env b) |Seq a b=>if framed key a then match Ydr env a,changed_quote key env b with|Some i,Some j=>Some(1+(i+j))|_,_=>None end else Ydr env p|If _ a b=>match changed_quote key env a,changed_quote key env b with|Some i,Some j=>Some(YF p+N.max i j)|_,_=>None end|_=>Ydr env p end)in Q by(destruct p;reflexivity).
destruct(framed key p)eqn:Fr.
{ exfalso;apply D;exact(Ybf key p Fr s t None E Logic.I). }
destruct p;try exact(YeF _ Prices _ _ Q s None t k M E ltac:(discriminate)W).
- destruct(changed_quote key env p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try discriminate E.
rewrite<-YaW in W.
match type of W with context[source_work _ _ ?u] =>destruct(YaD YF p u)as[j J];rewrite J in W;destruct(evaluate(p,u))as[r z]eqn:B;injection E as -> <-;assert(L:j<=a)by(refine(IH _ _ A u z j M B _ J);intro Same;apply D;eapply(Ya7V key m s z);[exact Same|];intros Diff;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)end.
injection W as<-;lia.
- destruct(framed key p1)eqn:Left;[|exact(YeF _ Prices _ _ Q s None t k M E ltac:(discriminate)W)].
destruct(Ydr env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(evaluate(p1,s))as[[r|]u]eqn:L;[discriminate E|].
rewrite<-?YaW in W.
destruct(YaD YF p1 s)as[i I],(YaD YF p2 u)as[j J].
rewrite I,J in W;injection W as<-.
pose proof(YeF _ Prices _ _ A s None u i M L ltac:(discriminate)I).
rewrite<-(Ybf key p1 Left s u None L Logic.I)in D.
pose proof(IH _ _ B u t j(YI _ _ _ _ L M)E D J).
change(1+(i+j)<=1+(a+b));lia.
- destruct(changed_quote key env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s e)as[[[v]|xs|nm xs]|];try discriminate E.
destruct(negb _);rewrite<-YaW in W;match type of E with evaluate(?q,_)=_=>destruct(YaD YF q s)as[j J];rewrite J in W;first[pose proof(IH _ _ A s t j M E D J)|pose proof(IH _ _ B s t j M E D J)]end;injection W as<-;lia.
Qed.
End QdbT.
Module QdbU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1D Qgn Qa0X QfC Qap QaA Qbe.
Import QdbT QbY.
Definition other:=match snd Yis with If _ _ b=>b|_=>panLang.Skip end.
Definition get2:=match other with If _ a _=>a|_=>panLang.Skip end.
Definition get0:=match other with If _ _ a=>a|_=>panLang.Skip end.
Definition cheap:=changed_quote YeK(fun _=>None)get0.
Lemma YlHF:cheap=Some 88.
Proof. vm_compute;reflexivity. Qed.
Lemma YlHG {F} (s t:state 64 F)i a b j:Ya s YeK(n2w 0) -> (n2w 0:word 64)<>n2w i ->evaluate(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w i)))a b,s)=(None,t) ->source_work YF(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w i)))a b)s=Some j ->exists k,evaluate(b,s)=(None,t) /\source_work YF b s=Some k/\j=4+k.
Proof.
intros M Diff E W.
assert(G:eval s(Cmp Equal(Var Local YeK)(panLang.Const(n2w i)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(n2w 0=(n2w i:word 64)))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
rewrite(Ym2 _ _ _ _ G)in E.
destruct(YaD YF b s)as[k K].
exists k;split;[exact E|split;[exact K|]].
rewrite YaW in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaW in K;rewrite K in W;change(Some(4+k)=Some j)in W;congruence.
Qed.
Lemma YlHH {F}(s t:state 64 F)j:Ya s YeK(n2w 0) ->Ya t YeK(n2w 2) ->mapped s ->evaluate(snd Yis,s)=(None,t) ->source_work YF(snd Yis)s=Some j ->j<=96.
Proof.
intros S T Map E W.
destruct(YlHG s t 1 YaHd other j S ltac:(discriminate)E W)as[k[A[B ->]]].
destruct(YlHG s t 2 get2 get0 k S ltac:(discriminate)A B)as[h[L[R ->]]].
assert(P:@Ydp F(fun _=>None))by(intros f ps p sh n Eq;intros;discriminate).
assert(D:FLOOKUP(locals t)YeK<>FLOOKUP(locals s)YeK)by(rewrite S,T;discriminate).
pose proof(YlHE YeK _ P get0 88 YlHF s t h Map L D R);lia.
Qed.
End QdbU.
Module QdbV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z Qgn Qa0X QaB Qa6 Qa1D QdKX.
Definition residual(hp:word 64):N:=(2952790016-w2n hp)/8.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+8*(Ya9y f+2)<=w2n next ->YoK(residual next) (f::fs)2<YoK(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold YoK,residual;cbn[chain_work];lia.
Qed.
Theorem YlHI {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv root ->Ya s YeK(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yis,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybv root' /\ Ya t YeK(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ (mode=2 \/mode=0) /\ YoK(residual hp')fs' mode<YoK(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybv root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycw;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;reflexivity.
- unfold YoK,residual;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAI entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycw;[discriminate|exact Top']|split;[apply Ycw;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;reflexivity|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdbV.
Module QdbW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1D Qgn Qa0X QfC Qbu Qap QaA Qbe QbQ QcL.
Import QdIq QdZd QbY.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeK with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeK)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd Yis with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=Eval vm_compute in match Ydr(YaN capped_prices)other with Some k=>k|None=>0 end.
Print other_price.
Lemma other_quote:Ydr(YaN capped_prices)other=Some other_price.
Proof. vm_compute;reflexivity. Qed.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeK w ->w<>n2w 1 ->mapped s ->evaluate(snd Yis,s)=(None,t) ->source_work YF(snd Yis)s=Some j ->j<=17000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yis,s)=evaluate(other,s))by(apply Ym2;exact G).
rewrite A in E.
destruct(YaD YF other s)as[k K].
assert(B:@Yb9 F YF other other_price)by exact(YeF _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YF(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaW in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QdbW.
