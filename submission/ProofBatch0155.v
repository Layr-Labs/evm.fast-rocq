From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0119 ProofBatch0120 ProofBatch0020 ProofBatch0005 ProofBatch0013 ProofBatch0007 ProofBatch0154 ProofBatch0041 ProofBatch0024 ProofBatch0019 ProofBatch0001 ProofBatch0082 ProofBatch0008 ProofBatch0014 ProofBatch0011 ProofBatch0002 ProofBatch0017 ProofBatch0018 ProofBatch0068 ProofBatch0044 ProofBatch0043 ProofBatch0042 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0023 ProofBatch0038 ProofBatch0003 ProofBatch0076 ProofBatch0025 ProofBatch0061 ProofBatch0034 ProofBatch0046 ProofBatch0039 ProofBatch0012 ProofBatch0028 ProofBatch0040 ProofBatch0021 ProofBatch0029 ProofBatch0070 ProofBatch0047 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0063 ProofBatch0022 ProofBatch0009 ProofBatch0036 ProofBatch0035 ProofBatch0031 ProofBatch0015 ProofBatch0045 ProofBatch0037 ProofBatch0073 ProofBatch0054 ProofBatch0081 ProofBatch0067 ProofBatch0060 ProofBatch0069 ProofBatch0071 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0059 ProofBatch0058 ProofBatch0051 ProofBatch0072 ProofBatch0079 ProofBatch0095 ProofBatch0065 ProofBatch0064 ProofBatch0030 ProofBatch0048 ProofBatch0027 ProofBatch0066 ProofBatch0053 ProofBatch0080 ProofBatch0091 ProofBatch0104 ProofBatch0128 ProofBatch0049 ProofBatch0050 ProofBatch0062 ProofBatch0074 ProofBatch0075 ProofBatch0033 ProofBatch0085 ProofBatch0093 ProofBatch0090 ProofBatch0089 ProofBatch0129 ProofBatch0138 ProofBatch0078 ProofBatch0125 ProofBatch0134 ProofBatch0118 ProofBatch0115 ProofBatch0114 ProofBatch0105 ProofBatch0132 ProofBatch0133 ProofBatch0126 ProofBatch0077 ProofBatch0123 ProofBatch0124 ProofBatch0131 ProofBatch0135 ProofBatch0139 ProofBatch0092 ProofBatch0099 ProofBatch0084 ProofBatch0083 ProofBatch0088 ProofBatch0100 ProofBatch0101 ProofBatch0098 ProofBatch0106 ProofBatch0122 ProofBatch0121 ProofBatch0086 ProofBatch0097 ProofBatch0116 ProofBatch0117 ProofBatch0127 ProofBatch0111 ProofBatch0113 ProofBatch0137 ProofBatch0130 ProofBatch0142 ProofBatch0152 ProofBatch0151 ProofBatch0141 ProofBatch0153 ProofBatch0112.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib Require Arith Lia List Classical FunctionalExtensionality ZArith Relations.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QdJK.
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
Import QaR Qe9 Qaz QbZ Qap QT QN QdY QhR Qs5 QsA Qkk QcJH QcJI QcJK Qpp QcJN QcJO QJ QdIU QdIV.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
  Definition item_rate:N:=20000.
Definition slot_rate:N:=1000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=2200000000000000.
Definition account_cap:N:=account_base+account_rate*(Ycp+10000).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<Ycp/\1<=w2n c/\w2n d+w2n c<=Ycp+50/\k<=310000000000000+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=6622099159860.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma sort_by_far_cost vs:sort_by vs<=far_sort_cost.
Proof. rewrite<-far_sort_literal;apply sort_by_far. Qed.
Lemma copy_affine n:YiN n<=300+20*n.
Proof. unfold YiN;lia. Qed.
Lemma string_affine n:YsB n<=800+20*n.
Proof. unfold YsB;lia. Qed.
Lemma string_cap n:YsB n<=800+20*31104957928.
Proof. unfold YsB,Yhd;lia. Qed.
Import QdIS.
Definition read_limit:N:=3495251.
  Definition member_spec:spec:=fun _ w kx kr=>(forall k,k<=get_price ->kx k) /\forall v w' k,k<=YkMi ->kr v w' k.
Definition quick_members {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yh guestFn_htab_has)s ->evaluate(Yh guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work YE(Yh guestFn_htab_has)s=Some k ->k<=YkMi.
Lemma member_spec_ok F root(start:state 64 F):quick_members root start ->QdIR.spec_ok root start(strlit "htab_has")member_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_has"))=Some(Yh guestFn_htab_has))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(YhxS F ps _ sh Eq s w vs(fun k0=>k0<=get_price)(fun _ _ k0=>k0<=get_price)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition local_rows:=YkMf read_limit.
Definition read_fee:N:=1255862677210.
Lemma get_low F:@QdY.spec_ok F(strlit "htab_get") (Yfl read_fee).
Proof.
assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(Yh guestFn_htab_get,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);eapply Yu8;[exact D|].
exact(@QdJC.YF8 F _ _ _ _ _ D QTf.YkU4).
Qed.
Definition get_spec:spec:=fun _ w kx kr=>(forall k,k<=read_fee ->kx k) /\forall v w' k,k<=1000000000 ->kr v w' k.
Definition quick_gets {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yh guestFn_htab_get)s ->evaluate(Yh guestFn_htab_get,s)=(Some(panSem.Return v),t) ->source_work YE(Yh guestFn_htab_get)s=Some k ->k<=1000000000.
Lemma get_spec_ok F root(start:state 64 F):quick_gets root start ->QdIR.spec_ok root start(strlit "htab_get")get_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_get"))=Some(Yh guestFn_htab_get))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(get_low F ps _ sh Eq s w vs(fun k0=>k0<=read_fee)(fun _ _ k0=>k0<=read_fee)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1&Wt&Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition encode_table:specs:=[ (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsB(w2n n)|_=>0 end)YNc); (strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YAL vs)v)); (strlit "rlp_put_u256",priced(fun _=>Yhx6) (fun vs v=>written 1 41(YAL vs)v)); (strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YEO 1 9)); (strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YAL vs)v)); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied); (strlit "heap_mark",Yfl 100);(strlit "heap_release",Yfl 100); (strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows)); (strlit "htab_keys",priced(fun _=>YKX) (fun _=>local_rows)); (strlit "htab_get",get_spec);(strlit "htab_has",member_spec); (strlit "u256_from_be",priced YVu(fun _ _=>True)); (strlit "sort_elems",fun vs w kx kr=>sort_need vs/\priced sort_by(fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):YkMd root start(Yh guestFn_htab_keys)local_rows ->quick_members root start ->quick_gets root start ->QdIR.specs_ok root start encode_table.
Proof.
intros R Quick Gets;unfold encode_table;repeat refine(QdIR.specs_cons root start _ _ _ _ _).
all:try exact(QdIR.specs_nil root start).
all:try exact(YkMg root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:try exact(get_spec_ok F root start Gets).
all:refine(QdIR.lift_spec root start _ _ _).
exact(Yhwm F). exact(Yhwi F). exact(Yhx7 F). exact(Yhwd F). exact(Yhwj F). exact(Y8j F).
exact(Yhwz F). exact(Yhx0 F). exact(sorted_keys_spec F). exact(Yhx1 F). exact(sort_sized_spec F).
Qed.
  Definition near(x:word 64):Prop:=w2n x<=Ycp+100.
Lemma small_add(x:word 64)k:w2n x<=Ycp+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y1U;unfold wrap,Ycp in*;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=Ycp+1000 ->w2n y<=Ycp+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,Ycp in*;lia. Qed.
  Lemma close_list(b c h:word 64):w2n b<Ycp ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=Ycp+1000 ->let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->w2n l=w2n c-w2n b-9/\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=Ycp+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold Ycp in*;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold Ycp in*;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold Ycp in*;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite<-Es;apply sum_value;rewrite Es;unfold wrap,Ycp in*;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with|H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->) |H:local_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction|H:local_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(w2n b<=read_limit)in H|H:key_rows ?v,G:shape_of ?v=_|- _=>is_var v;clear G;destruct v as[|?l|];try contradiction|H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with|- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|match goal with|- member_spec _ _ _ _=>unfold member_spec;cbv beta iota end|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=10622099159960.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with|H:written _ _ _ ?v|- _=>is_var v;unfold written,YAL in H;destruct H as(? &_) |H:written _ _ _ _|- _=>unfold written,YAL,YEO,panSem.ValWord in H;destruct H as(? & ? & ?) |H:YEO _ _ _|- _=>unfold YEO,panSem.ValWord in H;destruct H as(? & ?) |H:YNc _ _|- _=>unfold YNc in H;destruct H as(? & ? & ? & ? & ?) |H:_<=YsB ?x|- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H|H:_<=sort_by ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(sort_by_far_cost x))in H|H:_<=YiN ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in*;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,Yhx6,get_price,read_fee,YKX,far_sort_cost,Ycp in*.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:YsB(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YVu[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
  Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold Ycp in*;lia) | |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold Ycp in*;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w|- _=>let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold Ycp in*;lia)In)as(L1&L2&L3);try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with|H:w2n(?x+n2w ?k)%w<_|- _=>rewrite(small_add x k)in H by(sums;unfold Ycp in*;lia) |H:w2n(?x+?y)%w<_|- _=>rewrite(cursor_add x y)in H by(sums;unfold Ycp in*;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=Ycp+_|- _=>match A with|context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold Ycp in*;lia) |context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold Ycp in*;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In;clear In end;match goal with N:w2n ?x=_+_+_,T:w2n ?x<=Ycp+9|- _=>generalize dependent x;intros end;try payload.
End QdJK.
Module QdJL.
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
Import QaR Qe9 Qaz QbZ Qap QT QN QdY QhR Qs5 QsA Qkk QcJH QcJI QcJK Qpp QcJN QcJO QJ QdIU QdJK QdIS.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
  Definition YkU8:N:=20*Yhd+2000.
Definition counted(flat rate:N)(v:panSem.v 64)(k:N):Prop:=match v with|panSem.RStruct[panSem.Val(Word _);panSem.Val(Word n)]=>QcJI.few n/\k<=flat+rate*w2n n/\(half<=w2n n ->k<=flat)|_=>False end.
Definition counted_spec(abort flat rate:N):spec:=fun _ w kx kr=>(forall k,k<=abort ->kx k) /\forall v w' k,counted flat rate v k ->kr v w' k.
Theorem YkU9 F:spec_ok F(strlit "htab_keys") (counted_spec YKX YkU8 400).
Proof.
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_htab_keys));[tables;[exact(YQf F)|exact(Y8j F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_htab_keys;walk;try solve[apply Hx;unfold YKX;numbers;lia].
match goal with|- goes _ _(While _ _) (_::(_,panSem.Val(Word ?ord))::(_,panSem.Val(Word ?ks))::(_,panSem.Val(Word ?out))::(_,panSem.Val(Word ?n))::(_,panSem.Val(Word ?st))::_) ?w1 _ _ _ _ _=>apply(Ye1(fun l _ a=>exists c:word 64,l=[(strlit "i",ValWord c);(strlit "order",ValWord ord);(strlit "keys",ValWord ks);(strlit "out",ValWord out);(strlit "n",ValWord n);(strlit "stride",ValWord st);(strlit "t",ValWord t)] /\ (inside ord(w2n c*w2n(n2w 8:word 64)) /\inside out(w2n c*w2n st)) /\a<=200+(YiN(w2n st)+60)*w2n c/\(w2n c<=w2n n/\(half<=w2n n ->w2n c=0)))); [eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[split;left;reflexivity|split;[unfold after;lia|split;[apply N.le_0_l|intros _;reflexivity]]]]|generalize ord ks out n st;clear w H H0 H1 H2 H3;clear dependent w1;intros od kb ou m sd]end.
intros l w2 a(c& -> & (Io&Iu) &Co& (Cn&Cz)).
assert(Rc:=YhxA od c Io);change QcJJ.rows_cap with 3888119741 in Rc.
assert(Cu:(YiN(w2n sd)+60)*w2n c<=360*w2n c+20*Yhd).
{ apply Y5M in Iu;unfold YiN;assert(N.min(w2n sd)Yhd*w2n c<=w2n c*w2n sd)by nia;nia. }
assert(Cs:YiN(w2n sd)<=300+20*Yhd)by(unfold YiN;lia).
unfold rows_cap,YKX,YkU8,Yhd in*.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
- apply signed_true in G;[|unfold half;lia];destruct G as[G1 G2].
walk;try solve[apply Hx;unfold after;lia].
match goal with A:ordinaryDomain _,B:copied _ _|- _=>assert(Io':=Yhx8 od c(n2w 8)Io(Yhx9 _ A));assert(Iu':=Yhx8 ou c sd Iu B)end.
assert(E:=add_one c ltac:(unfold wrap;lia)).
exists(c+n2w 1)%w;split;[reflexivity|rewrite E;split;[split;assumption|split;[|split;lia]]].
rewrite N.mul_add_distr_l,N.mul_1_r;unfold after;lia.
- apply signed_false in G;[|unfold half;lia].
walk;first[apply Hx;unfold after;lia|apply Hr;unfold counted,QcJI.few,QcJI.rows_cap,after in*;split;[unfold half in*;lia|split;[lia|intro Big;specialize(Cz Big);rewrite Cz in*;lia]]].
Qed.
Import QcJL.
  Lemma YkUA p n e kd tm:w2n e<=40 ->sort_by[p;ValWord n;ValWord e;kd;tm]<=60000+300000*w2n n/\(half<=w2n n ->sort_by[p;ValWord n;ValWord e;kd;tm]<=60000).
Proof.
intro Small;unfold panSem.ValWord;cbn[sort_by].
assert(Ce:YiN(w2n e)<=1100)by(unfold YiN;lia).
assert(Cn:YiN(w2n n*w2n e)<=300+800*w2n n)by(unfold YiN;nia).
assert(W:YLw(YTe(YiN(w2n e)) (w2n n))<=50000+240000*w2n n).
{ generalize dependent(YiN(w2n e));intros c Le;unfold YLw,QaEz.row_cost,YTe,YtX,step_price,YVw.
assert(S:YE(Qa6D.YAt Qa6D.YtH)<=20)by(vm_compute;discriminate).
generalize dependent(YE(Qa6D.YAt Qa6D.YtH));intros d S.
assert((c+1700+100+200)*w2n n<=3100*w2n n)by(apply N.mul_le_mono_r;lia);lia. }
split;[destruct(_<?_);lia|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);lia].
Qed.
Definition YkUB:N:=YkU8+70000.
Theorem YkUC F:spec_ok F(strlit "sorted_keys32") (counted_spec skeys_price YkUB 301000).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(YkU9 F)|exact(sort_sized_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk.
- apply Hx;unfold skeys_price,YKX,after;lia.
- split.
+intros k Hk;apply Hx;unfold skeys_price,after in*;lia.
+intros v w1 k C.
destruct v as[?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]]|? ?];try contradiction C.
assert(Kk:k<=YKX)by(destruct C as([L|L] &C1&C2);[|specialize(C2 L)];unfold QcJI.rows_cap,YkU8,YKX,Yhd in*;lia).
split;[apply Hx;unfold skeys_price,after;lia|intros _].
walk.
all:try exact(eq_refl:(15?=32)=Lt).
all:try solve[apply Hx;repeat match goal with H:_<=sort_by ?x|- _=>apply(fun G=>N.le_trans _ _ _ G(sort_by_far x))in H end;unfold skeys_price,after;lia].
apply Hr;match goal with H:_<=sort_by[_;_;_;?kd;?tm] |- _=>change(k0<=sort_by[panSem.Val(Word a);ValWord b;ValWord(n2w 32);kd;tm])in H;pose proof(YkUA(panSem.Val(Word a))b(n2w 32)kd tm ltac:(vm_compute;discriminate))as(S1&S2)end.
unfold panSem.ValWord in*;destruct C as(C0&C1&C2);unfold counted;split;[exact C0|unfold YkUB,after;split;[lia|intro Big;specialize(C2 Big);specialize(S2 Big);lia]].
Qed.
  Section Site.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition YkUD:N:=Eval vm_compute in YkU8+400*read_limit.
Theorem YkUE:QdIS.YkMd root start(Yh guestFn_htab_keys)local_rows ->QdIR.spec_ok root start(strlit "htab_keys") (fun _ w kx kr=>(forall k,k<=YKX ->kx k) /\forall v w' k,local_rows v ->k<=YkUD ->kr v w' k).
Proof.
assert(Low:forall v k,counted YkU8 400 v k ->local_rows v ->k<=YkUD).
{ intros v k C R;destruct v as[?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]]|? ?];try contradiction C.
destruct C as(_&C1&_);change(w2n b<=read_limit)in R;change YkUD with(YkU8+400*read_limit);lia. }
intros Cap ps body sh Eq s w vs kx kr At M W L Sh(X&Y)r t j Run Nt J.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_keys"))=Some(Yh guestFn_htab_keys))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(YkU9 F ps _ sh Eq s w vs kx(fun v w' k=>local_rows v ->kr v w' k)M W L Sh(conj X(fun v w' k C R=>Y v w' k R(Low v k C R)))r t j Run Nt J)as G.
destruct r as[[]|];try exact G.
destruct G as(w' &E&K);exists w';split;[exact E|apply K;eapply Cap;eassumption].
Qed.
End Site.
Print YkUD.
End QdJL.
Module QJB.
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
Import QaR Qe9 Qaz QbZ QT QN QQ QfC QJ QIO QdY Qfb Qpu.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition YkUF(w:word 64):Prop:=2701131776<=w2n w<33806089704.
Definition YIN d:=31104957928/d+1.
Lemma record_room base d n:0<d ->d<=2^62 ->(forall j,j<=n ->YkUF(base+n2w(j*d))%w) ->n<YIN d.
Proof.
intros Pos Small Room.
assert(H0:2701131776<=w2n base<33806089704).
{ rewrite<-(proj1 WORD_ADD_0 base);exact(Room 0 ltac:(lia)). }
assert(At:forall m:nat,N.of_nat m<=n ->w2n base+N.of_nat m*d<33806089704).
{ induction m as[|m IH];intro Le;[change(N.of_nat 0)with 0;lia|].
specialize(IH ltac:(lia)). pose proof(proj2(Room _ Le))as Top.
rewrite<-(n2w_w2n base),word_add_n2w,w2n_n2w,N.mod_small in Top;[exact Top|].
rewrite Nat2N.inj_succ. change(dimword 64)with 18446744073709551616.
change(2^62)with 4611686018427387904 in Small;nia. }
specialize(At(N.to_nat n)ltac:(lia));rewrite N2Nat.id in At.
unfold YIN;assert(n<=31104957928/d);[apply N.div_le_lower_bound;lia|lia].
Qed.
  Section Readers.
Context {F:Type}.
Definition reads(n:option N)f:Prop:=forall(s:state 64 F)a rest body ls sh v t,mapped s ->lookup_code Yi f(ValWord a::rest)=Some(body,(ls,sh)) ->(match n with None=>True|Some k=>rest=[ValWord(n2w k)]end) ->evaluate(body,set_locals ls s)=(Some(panSem.Return v),t) ->YkUF a.
Lemma YkUG w:ordinaryDomain(byte_align w) ->YkUF w.
Proof. exact(Ya24 w). Qed.
Lemma byte_read m d b(c:word 64)x:d=ordinaryDomain ->mem_load_byte m d b c=Some x ->ordinaryDomain(byte_align c).
Proof. intros ->L;unfold mem_load_byte in L;destruct(m _);destruct(classical_dec _)as[D|];[exact D|discriminate L]. Qed.
Lemma YkUH f ps body sh(vs:list(panSem.v 64))p ls rt:FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(p,(ls,rt)) ->p=body/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof. unfold lookup_code;intros ->;destruct(_&&_)%bool;[intros[= <- <- _];auto|discriminate]. Qed.
  Lemma head_reads n f k sh args q(s t:state 64 F)r a:reads n f ->mapped s -> (exists x more,args=x::more/\eval s x=Some(ValWord a) /\match n with None=>True|Some m=>more=[panLang.Const(n2w m)]end) ->evaluate(DecCall k sh f args q,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->YkUF a.
Proof.
intros R M(x&more& -> &Ex&Lit)E Good;destruct(dcall_ret _ _ _ _ _ _ _ _ E Good)as(b&ls&rt&v&u&z& (vs&Args&Look&_) &Run&_).
cbn[extra.OPT_MMAP]in Args;rewrite Ex in Args;destruct(extra.OPT_MMAP(eval s)more)as[ws|]eqn:W;[|discriminate Args];injection Args as<-.
rewrite(proj1 M)in Look;refine(R(dec_clock s)a ws b ls rt v u M Look _ Run).
destruct n as[m|];[|exact Logic.I];subst more;cbn in W;injection W as<-;reflexivity.
Qed.
Ltac enter Look tab:=lazymatch type of Look with lookup_code _ ?f _=Some(?p,(?ls,_))=>let D:=fresh "D" in assert(D:FLOOKUP Yi f=Some tab)by(vm_compute;reflexivity);destruct(YkUH _ _ _ _ _ _ _ _ D Look)as(-> & ->);clear D end.
Lemma YkUI:reads(Some 16) (strlit "is_zero_bytes").
Proof.
intros s a rest body ls sh v t M Look ->E.
enter Look([(strlit "p",One);(strlit "n",One)],(Yh guestFn_is_zero_bytes,One)).
change(Yh guestFn_is_zero_bytes)with((Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While(Cmp asm.Lower(Var Local(strlit "i")) (Var Local(strlit "n"))) (Seq(If(Cmp asm.NotEqual(LoadByte(Op asm.Add[Var Local(strlit "p");Var Local(strlit "i")])) (panLang.Const(n2w 0))) (panLang.Return(panLang.Const(n2w 0)))panLang.Skip) (Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))) (panLang.Return(panLang.Const(n2w 1))))):prog 64)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;change(eval _(panLang.Const(n2w 0)))with(Some(ValWord(n2w 0:word 64)))in E;cbn iota beta in E.
match type of E with context[bool_decide ?P]=>assert(V:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite V in E;clear V end;cbn iota beta in E.
lazymatch type of E with context[evaluate(Seq _ _,?st)]=>set(s1:=st)in E end.
destruct(evaluate(Seq _ _,s1))as[r1 t1]eqn:E1;injection E as ->_;rename E1 into E.
assert(Np:FLOOKUP(locals s1) (strlit "p")=Some(ValWord a))by reflexivity.
assert(Nn:FLOOKUP(locals s1) (strlit "n")=Some(ValWord(n2w 16)))by reflexivity.
assert(Ni:FLOOKUP(locals s1) (strlit "i")=Some(ValWord(n2w 0)))by reflexivity.
assert(M1:memaddrs s1=ordinaryDomain)by exact(proj2 M).
clearbody s1.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(While _ _))in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
cbn[eval]in E;rewrite Ni,Nn in E.
unfold ValWord in E;cbn beta iota in E.
assert(W:word_cmp asm.Lower(n2w 0:word 64) (n2w 16)=true)by(vm_compute;reflexivity);rewrite W in E.
destruct(bool_decide _)eqn:Z in E;[apply bool_decide_spec in Z;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z|];cbn[negb]in E.
destruct(clock s1=?0)in E;[discriminate E|].
rewrite(evaluate_eqn(Seq(If _ _ _)_))in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
cbn[eval extra.OPT_MMAP]in E.
change(FLOOKUP(locals(dec_clock s1)) (strlit "p"))with(FLOOKUP(locals s1) (strlit "p"))in E.
change(FLOOKUP(locals(dec_clock s1)) (strlit "i"))with(FLOOKUP(locals s1) (strlit "i"))in E.
rewrite Np,Ni in E;cbn in E.
destruct(mem_load_byte _ _ _ _)as[b|]eqn:Rd in E;[|discriminate E].
apply YkUG.
rewrite !(proj1 WORD_ADD_0)in Rd;exact(byte_read _ _ _ _ _ M1 Rd).
Qed.
Definition good(r:option(panSem.result 64)):=r<>Some panSem.Error.
Lemma dec_run k sh e q(s t:state 64 F)r:evaluate(Dec k sh e q,s)=(r,t) ->good r ->exists v u,eval s e=Some v/\evaluate(q,set_var k v s)=(r,u).
Proof.
intros E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- _;destruct(G eq_refl)].
destruct(bool_decide _)in E;[|injection E as<- _;destruct(G eq_refl)].
destruct(evaluate(q,_))as[r1 u]eqn:R;injection E as<- _;exists v,u;auto.
Qed.
Lemma seq_run p q(s t:state 64 F)r:evaluate(Seq p q,s)=(r,t) ->good r ->(exists r1,good r1/\evaluate(p,s)=(r1,t) /\r1=r/\r1<>None) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intros E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[x|]u]eqn:R;[injection E as<- <-;left;exists(Some x);repeat split;[exact G|discriminate]|right;exists u;auto].
Qed.
Lemma if_run e p q(s t:state 64 F)r:evaluate(If e p q,s)=(r,t) ->good r ->exists w,eval s e=Some(ValWord w) /\evaluate(if bool_decide(w=n2w 0)then q else p,s)=(r,t).
Proof.
intros E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try solve[injection E as<- _;destruct(G eq_refl)].
exists w;split;[reflexivity|];destruct(bool_decide _);exact E.
Qed.
Lemma while_run e p(s t:state 64 F)r w:evaluate(While e p,s)=(r,t) ->good r ->r<>Some TimeOut ->eval s e=Some(ValWord w) ->w<>n2w 0 ->exists u r1,evaluate(p,dec_clock s)=(r1,u) /\good r1.
Proof.
intros E G Nt V Nz;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;unfold ValWord in E;cbn beta iota in E.
destruct(bool_decide _)eqn:Z in E;[apply bool_decide_spec in Z;contradiction|];cbn[negb]in E.
destruct(clock s=?0)in E;[injection E as<- _;destruct(Nt eq_refl)|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,_))as[r1 u]eqn:R;exists u,r1;split;[reflexivity|intros ->].
injection E as<- _;destruct(G eq_refl).
Qed.
  Definition YkUJ:prog 64:=ltac:(let b:=eval cbv[Yh guestFn_u256_from_be body]in(Yh guestFn_u256_from_be)in match b with Seq ?a _=>exact a end).
Definition be_bytes:prog 64:=ltac:(let b:=eval cbv[Yh guestFn_u256_from_be body]in(Yh guestFn_u256_from_be)in match b with Seq _ ?a=>exact a end).
Definition YkUK:prog 64:=ltac:(let b:=eval unfold YkUJ in YkUJ in match b with If _ ?a _=>exact a end).
Lemma YkUL(s t:state 64 F)r a:evaluate(YkUK,s)=(r,t) ->good r ->FLOOKUP(locals s) (strlit "p")=Some(ValWord a) ->memaddrs s=ordinaryDomain ->YkUF a.
Proof.
unfold YkUK;intros E G P M;apply dec_run in E as(v&u&V&_);[|exact G].
cbn[eval]in V;rewrite P in V;cbn in V;unfold panSem.mem_load_byte in V.
destruct(classical_dec _)as[D|]in V;[|discriminate V];rewrite M in D;destruct(YkLN _ D);unfold YkUF;lia.
Qed.
Definition YkUM:prog 64*prog 64:=ltac:(let b:=eval unfold be_bytes in be_bytes in match b with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq ?a ?q)))))=>exact(a,q)end).
Definition YkUN:exp 64:=ltac:(let b:=eval unfold YkUM in YkUM in match b with(While ?a _,_)=>exact a end).
Definition YkUO:prog 64:=ltac:(let b:=eval unfold YkUM in YkUM in match b with(While _ ?a,_)=>exact a end).
Lemma YkUP:n2w 1<>(n2w 0:word 64).
Proof. intro Z;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z. Qed.
Lemma YkUQ(s t:state 64 F)r a:evaluate(YkUO,s)=(r,t) ->good r ->FLOOKUP(locals s) (strlit "p")=Some(ValWord a) ->FLOOKUP(locals s) (strlit "i")=Some(ValWord(n2w 0)) ->memaddrs s=ordinaryDomain ->YkUF a.
Proof.
unfold YkUO;intros E G P I M;apply dec_run in E as(v1&u&_&E);[|exact G];apply dec_run in E as(v2&u2&V&_);[|exact G].
cbn[eval extra.OPT_MMAP]in V.
change(FLOOKUP(locals(set_var(strlit "pos")v1 s)) (strlit "p"))with(FLOOKUP(locals s|+ (strlit "pos",v1)) (strlit "p"))in V.
change(FLOOKUP(locals(set_var(strlit "pos")v1 s)) (strlit "i"))with(FLOOKUP(locals s|+ (strlit "pos",v1)) (strlit "i"))in V.
rewrite !FLOOKUP_UPDATE in V;destruct(decide _)as[Q|_]in V;[discriminate Q|];destruct(decide _)as[Q|_]in V;[discriminate Q|].
rewrite P,I in V;cbn in V;destruct(mem_load_byte _ _ _ _)as[b|]eqn:Rd in V;[|discriminate V].
apply YkUG;rewrite !(proj1 WORD_ADD_0)in Rd;exact(byte_read _ _ _ _ _ M Rd).
Qed.
Lemma YkUR(s t:state 64 F)r a:evaluate(fst YkUM,s)=(r,t) ->good r ->r<>Some TimeOut ->FLOOKUP(locals s) (strlit "p")=Some(ValWord a) ->FLOOKUP(locals s) (strlit "n")=Some(ValWord(n2w 32)) ->FLOOKUP(locals s) (strlit "i")=Some(ValWord(n2w 0)) ->memaddrs s=ordinaryDomain ->YkUF a.
Proof.
change(fst YkUM)with(While YkUN YkUO);intros E G T P N I M.
destruct(while_run _ _ _ _ _(n2w 1)E G T)as(u&r2&E2&G2).
{ unfold YkUN;cbn[eval];rewrite N,I;reflexivity. }
{ exact YkUP. }
exact(YkUQ(dec_clock s)_ _ _ E2 G2 P I M).
Qed.
Lemma YkUS:reads(Some 32) (strlit "u256_from_be").
Proof.
intros s a rest body ls sh v t M Look ->E.
enter Look([(strlit "p",One);(strlit "n",One)],(Yh guestFn_u256_from_be,Comb[One;One;One;One])).
set(s0:=set_locals _ s)in E.
assert(Np:FLOOKUP(locals s0) (strlit "p")=Some(ValWord a))by reflexivity.
assert(Nn:FLOOKUP(locals s0) (strlit "n")=Some(ValWord(n2w 32)))by reflexivity.
assert(M0:memaddrs s0=ordinaryDomain)by exact(proj2 M).
clearbody s0.
change(Yh guestFn_u256_from_be)with(Seq YkUJ be_bytes)in E.
apply seq_run in E as[(r1&G1&E1& -> &N1)|(u&E1&E2)];[| |discriminate].
- unfold YkUJ in E1;apply if_run in E1 as(w&_&E1);[|exact G1];destruct(bool_decide _)in E1.
{ rewrite evaluate_eqn in E1;cbn in E1;congruence. }
exact(YkUL _ _ _ _ E1 G1 Np M0).
- unfold YkUJ in E1;apply if_run in E1 as(w&_&E1);[|discriminate];destruct(bool_decide _)in E1.
2:exact(YkUL _ _ _ _ E1 ltac:(discriminate)Np M0).
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;injection E1 as<-.
unfold be_bytes in E2;do 5(apply dec_run in E2 as(? & ? &V&E2);[cbn in V;injection V as<-|discriminate]).
apply seq_run in E2 as E3;[|discriminate].
assert(X:exists r1 u1,good r1/\r1<>Some TimeOut/\evaluate(fst(YkUM),set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "l3")(ValWord(n2w 0))(set_var(strlit "l2")(ValWord(n2w 0))(set_var(strlit "l1")(ValWord(n2w 0))(set_var(strlit "l0")(ValWord(n2w 0))s0)))))=(r1,u1)).
{ destruct E3 as[(r1&G1&E3& -> &N1)|(u&E3&_)];[|exists None,u;split;[discriminate|split;[discriminate|exact E3]]].
eexists _,_;split;[exact G1|split;[discriminate|exact E3]]. }
clear E2 E3;destruct X as(r1&u1&G1&T1&E1).
exact(YkUR _ _ _ _ E1 G1 T1 Np Nn eq_refl M0).
Qed.
Lemma YkUT:reads None(strlit "bn254_parse_g1").
Proof.
intros s a rest body ls sh v t M Look _ E.
enter Look([(strlit "data",One);(strlit "out",One)],(Yh guestFn_bn254_parse_g1,One)).
refine(head_reads(Some 32)_ _ _ _ _ _ _ _ a YkUS(M:mapped(set_locals _ s))_ E(or_intror(ex_intro _ v eq_refl))).
do 2 eexists;split;[reflexivity|split;[|reflexivity]].
cbn[eval set_locals locals map fst ZIP];destruct rest as[|w[|]];reflexivity.
Qed.
Lemma YkUU:reads None(strlit "bls_fp_decode64").
Proof.
intros s a rest body ls sh v t M Look _ E.
enter Look([(strlit "p",One);(strlit "out",One)],(Yh guestFn_bls_fp_decode64,One)).
refine(head_reads(Some 16)_ _ _ _ _ _ _ _ a YkUI(M:mapped(set_locals _ s))_ E(or_intror(ex_intro _ v eq_refl))).
do 2 eexists;split;[reflexivity|split;[|reflexivity]].
cbn[eval set_locals locals map fst ZIP];destruct rest as[|w[|]];reflexivity.
Qed.
Lemma YkUV:reads None(strlit "g1_decode").
Proof.
intros s a rest body ls sh v t M Look _ E.
enter Look([(strlit "data",One);(strlit "r",One)],(Yh guestFn_g1_decode,One)).
refine(head_reads None _ _ _ _ _ _ _ _ a YkUU(M:mapped(set_locals _ s))_ E(or_intror(ex_intro _ v eq_refl))).
do 2 eexists;split;[reflexivity|split;[|exact Logic.I]].
cbn[eval set_locals locals map fst ZIP];destruct rest as[|w[|]];reflexivity.
Qed.
Lemma YkUW:reads None(strlit "g2_decode").
Proof.
intros s a rest body ls sh v t M Look _ E.
enter Look([(strlit "data",One);(strlit "r",One)],(Yh guestFn_g2_decode,One)).
refine(head_reads None _ _ _ _ _ _ _ _ a YkUU(M:mapped(set_locals _ s))_ E(or_intror(ex_intro _ v eq_refl))).
do 2 eexists;split;[reflexivity|split;[|exact Logic.I]].
cbn[eval set_locals locals map fst ZIP];destruct rest as[|w[|]];reflexivity.
Qed.
Definition reader(f:mlstring):bool:=List.existsb(Yd0 f) [strlit "g1_decode";strlit "g2_decode";strlit "bn254_parse_g1"].
Lemma YkUX f:reader f=true ->reads None f.
Proof.
unfold reader;cbn[List.existsb];intro H;repeat(apply orb_true_iff in H as[H|H]).
all:try discriminate H;lazymatch type of H with Yd0 _ ?h=true=>assert(f=h)as ->by(destruct(Ydr f h);[assumption|discriminate H])end;first[exact YkUV||exact YkUW||exact YkUT].
Qed.
End Readers.
End QJB.
Module QHI.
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
Import QaR Qe9 QU Qaz QbZ Qap QT QN QQ Qbt QmX QaO QJ Qbf QdY QhR Qfb Qpu QJB QbQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma YkUY(b j0:word 64)j w:(b+(j0+n2w j)*n2w w)%w=(b+j0*n2w w+n2w(j*w))%w.
Proof.
rewrite<-(n2w_w2n b),<-(n2w_w2n j0),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia.
Qed.
Lemma YkUZ(j0:word 64)v:(j0+n2w(v+1))%w=(j0+n2w v+n2w 1)%w.
Proof. rewrite<-(n2w_w2n j0),!word_add_n2w;f_equal;lia. Qed.
Section Records.
Context {F:Type}.
Variable c:cmp.
Variable x:exp 64.
Variable i data dk:mlstring.
Variable w:N.
Variable sh:shape.
Variable k:mlstring.
Variable ksh:shape.
Variable f:mlstring.
Variable rest:list(exp 64).
Variable q:prog 64.
Let address:exp 64:=Op asm.Add[Var Local data;Panop Mul[Var Local i;panLang.Const(n2w w)]].
Let body:prog 64:=Dec dk sh address(DecCall k ksh f(Var Local dk::rest)q).
Let g:exp 64:=Cmp c(Var Local i)x.
Hypothesis Rd:@reader f=true.
Hypothesis Fixed:framed data body=true.
Hypothesis Step:framed_stride i body=Some 1.
Hypothesis Pos:0<w.
Hypothesis Small:w<=2^62.
Variable price:N.
Hypothesis Pay:@Yb9 F YE body price.
Lemma YkUa(s u:state 64 F)a j:mapped s ->FLOOKUP(locals s)data=a ->Ya s i j ->evaluate(body,s)=(None,u) ->exists b,a=Some(ValWord b) /\YkUF(b+j*n2w w)%w.
Proof.
intros M D I E;unfold body in E;apply dec_run in E as(v&u1&V&E);[|discriminate].
unfold address in V;cbn[eval extra.OPT_MMAP]in V;unfold Ya in I;rewrite D,I in V.
destruct a as[[[b]|?|? ?]|];cbn in V;try discriminate V;injection V as V;exists b;split;[reflexivity|].
refine(head_reads None f k ksh(Var Local dk::rest)q _ _ None _(YkUX f Rd) (M:mapped(set_var dk v s))_ E(or_introl eq_refl)).
do 2 eexists;split;[reflexivity|split;[|exact Logic.I]].
cbn[eval];change(FLOOKUP(locals(set_var dk v s))dk)with(FLOOKUP(locals s|+ (dk,v))dk);rewrite FLOOKUP_UPDATE.
destruct(decide(dk=dk));[|congruence];rewrite<-V,?(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YkUb:=YE(While g body)+(YE(While g body)+price)*(YIN w+1).
Theorem record_loop:YIN w<dimword 64 ->@Yb9 F YE(While g body)YkUb.
Proof.
intros Cap s r t n M E Nt W;unfold YkUb.
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ unfold Ya,g;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W;rewrite Q in W;injection W as<-;lia. }
set(a:=FLOOKUP(locals s)data).
set(near:=fun j:N=>exists b,a=Some(ValWord b) /\YkUF(b+(j0+n2w j)*n2w w)%w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YIN w).
{ intros m All;destruct(All 0 ltac:(lia))as(b&A&_).
refine(record_room(b+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(b' &A' &B);rewrite A in A';injection A' as<-.
replace(b+j0*n2w w+n2w(j*w))%w with(b+(j0+n2w j)*n2w w)%w;[exact B|].
exact(YkUY b j0 j w). }
set(inv:=fun(st:state 64 F)(m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YIN w/\(forall j,j<v ->near j) /\mapped st/\FLOOKUP(locals st)data=a/\m=YIN w+1-v).
refine(Yn7 YE g body inv price _(YIN w+1)s r t _ E Nt n W).
2:{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[reflexivity|lia]]]]]. }
intros st m z res u(v&Idx&Le&Done&Map&Dt& ->)Test NZ Fuel Run OK.
split;[intros k0 K0;exact(Pay(dec_clock st)_ _ _ Map Run OK K0)|].
pose proof(Y99 _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v)by exact(YkUa(dec_clock st)u a _ Map Dt Idx Run).
assert(Lt:v<YIN w)by(apply Enough;intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]).
exists(YIN w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite YkUZ;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YI _ _ _ _ Run Map)|split;[|reflexivity]].
rewrite<-Dt;exact(Ybf _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto)).
Qed.
End Records.
  Lemma YkUc a b:Yd0 a b=true ->a=b.
Proof. destruct(Ydr a b);[auto|discriminate]. Qed.
Definition YkUd(w:word 64):=if w2n w=?0 then None else if w2n w<=?2^62 then Some(w2n w)else None.
Definition YkUe(e:exp 64) (p:prog 64):option(mlstring*mlstring*N):=match e with|Cmp _(Var Local i)_=>match p with|Dec dk _(Op asm.Add[Var Local data;Panop Mul[Var Local i';panLang.Const w]]) (DecCall _ _ f(Var Local dk'::_)_)=>if andb(andb(Yd0 i i') (Yd0 dk dk')) (andb(reader f) (framed data p))then match framed_stride i p with Some 1=>match YkUd w with Some n=>Some(i,data,n)|None=>None end|_=>None end else None|_=>None end|_=>None end.
Definition YkUf(price:prog 64 ->option N)e p:option N:=match YkUe e p with None=>None|Some(_,_,w)=>match price p with None=>None|Some n=>if YIN w<?dimword 64 then Some(YE(While e p)+(YE(While e p)+n)*(YIN w+1))else None end end.
Theorem YkUg {F} price e p n:(forall q k,price q=Some k ->@Yb9 F YE q k) ->YkUf price e p=Some n -> @Yb9 F YE(While e p)n.
Proof.
intros Pay Q;unfold YkUf in Q;destruct(YkUe e p)as[[[i data]w]|]eqn:Sh;[|discriminate Q].
destruct(price p)as[k|]eqn:Pk;[|discriminate Q];destruct(N.ltb_spec(YIN w) (dimword 64))as[Cap|];[|discriminate Q];injection Q as<-.
unfold YkUe in Sh.
repeat match type of Sh with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sh end.
match type of Sh with(if ?b then _ else _)=_=>destruct b eqn:Ok;[|discriminate Sh]end.
match type of Sh with match framed_stride ?a ?b with _=>_ end=_=>destruct(framed_stride a b)as[[|[]]|]eqn:Step;try discriminate Sh end.
destruct(YkUd _)as[n0|]eqn:Bw;[|discriminate Sh];injection Sh as -> -> ->.
apply andb_true_iff in Ok as[Ok1 Ok2];apply andb_true_iff in Ok1 as[N1 N2],Ok2 as[Rd Fx].
apply YkUc in N1,N2;subst.
unfold YkUd in Bw;destruct(N.eqb_spec(w2n w0)0);[discriminate Bw|];destruct(N.leb_spec(w2n w0) (2^62))as[Sm|];[|discriminate Bw];injection Bw as<-.
pose proof(Pay _ _ Pk)as Py;clear Pay Pk;pose proof(n2w_w2n w0)as Nw;set(n1:=w2n w0)in*;clearbody n1;subst w0.
match goal with|- Yb9 _(While(Cmp ?c(Var Local ?i) ?x) (Dec ?dk ?sh _(DecCall ?kn ?ksh ?f(_::?rest) ?q)))_=>refine(record_loop c x i data dk n1 sh kn ksh f rest q Rd Fx Step ltac:(lia)Sm _ Py Cap)end.
Qed.
  Definition record_body m T n p l:=price(known m T) (fun e q=>match YkUf(fun b=>option_map rc(body_price m T n b[]))e q with Some k=>Some k|None=>loop_price m e q end)n p l.
Definition YkUh m n(T:list row) (a:mlstring*list rng):list row:=match FLOOKUP Yi(fst a)with None=>T|Some(ps,(p,_))=>match record_body m T n p(List.combine(List.map fst ps) (snd a))with None=>T|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,(rc o,match rr o with Some r=>r|None=>top end)))::T else T end end.
Section Rows.
Variable F:Type.
Lemma YkUi m T n:@Yds F(YaN m) ->List.Forall(row_fine F)T ->loops_ok(fun e q=>match YkUf(fun b=>option_map rc(body_price m T n b[]))e q with Some k=>Some k|None=>loop_price m e q end)F.
Proof.
intros Env All e q k Q;destruct(YkUf _ e q)as[k0|]eqn:R;[injection Q as ->|exact(loop_ok F m Env e q k Q)].
refine(YkUg _ e q k _ R);intros p k1 P s r t j M E Nt W.
destruct(body_price m T n p[])as[o|]eqn:B;[injection P as<-|discriminate P].
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s[]o M(knows_none F s)B r t j E Nt W)).
Qed.
Lemma YkUj m n T a:@Yds F(YaN m) ->List.Forall(row_fine F)T ->List.Forall(row_fine F) (YkUh m n T a).
Proof.
intros Env All;destruct a as[f args];unfold YkUh;cbn[fst snd];destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact All].
destruct(record_body _ _ _ _ _)as[o|]eqn:B;[|exact All];destruct(andb _ _)eqn:Ok;[|exact All];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F m T Env All) (YkUi m T n Env All)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(a& -> &Ra);exact Ra].
Qed.
End Rows.
End QHI.
Module QJh.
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
Import QaR Qe9 QU Qaz QbZ Qap QT QN QQ Qbt QmX QaO QJ QdY Qfb Qpu QfC QJB QHI Qik.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition YkUk(e:exp 64):option mlstring:=match e with Var Local x=>Some x|RField _(Var Local x)=>Some x|_=>None end.
Definition YkUl(i:mlstring) (e:exp 64):option N:=match e with|Var Local x=>if Yd0 i x then Some 1 else None|Panop Mul[Var Local x;panLang.Const w]=>if Yd0 i x then Some(w2n w)else None|_=>None end.
  Definition YkUm i(e:exp 64):option(mlstring*exp 64*N):=match e with|Op asm.Add[b;t]=>match YkUk b,YkUl i t with Some x,Some w=>Some(x,b,w)|_,_=>None end|_=>None end.
Fixpoint loads i(e:exp 64):option(mlstring*exp 64*N):=match e with|panLang.Load One a|LoadByte a=>match YkUm i a with Some r=>Some r|None=>loads i a end|RField _ a|panLang.Load _ a=>loads i a|Op _[a]=>loads i a|Op _[a;b]|Panop _[a;b]|Cmp _ a b|panLang.Shift _ a b=>match loads i a with Some r=>Some r|None=>loads i b end|_=>None end.
Fixpoint YkUn i(l:list(exp 64)):option(mlstring*exp 64*N):=match l with[]=>None|e::r=>match loads i e with Some x=>Some x|None=>YkUn i r end end.
Definition clear i x(r:option(mlstring*exp 64*N)):option(mlstring*exp 64*N):=if Yd0 x i then None else match r with Some(y,b,w)=>if Yd0 x y then None else r|None=>None end.
Fixpoint must i(p:prog 64):option(mlstring*exp 64*N):=match p with|Dec x _ e q=>match loads i e with Some r=>Some r|None=>clear i x(must i q)end|Assign _ _ e=>loads i e|panLang.Store d e|StoreByte d e=>YkUn i[d;e] |Seq a b=>match must i a with Some r=>Some r|None=>if framed i a then match must i b with Some(y,c,w)=>if framed y a then Some(y,c,w)else None|None=>None end else None end|If e _ _=>loads i e|panLang.Call _ _ args|DecCall _ _ _ args _=>YkUn i args|_=>None end.
Section Reads.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition YkUo s(b:exp 64) (j:word 64) (w:N):Prop:=exists c,eval s b=Some(ValWord c) /\YkUF(c+j*n2w w)%w.
Lemma YkUp a b:Yd0 a b=true ->a=b.
Proof. destruct(Ydr a b);[auto|discriminate]. Qed.
Lemma YkUq w:ordinaryDomain w ->YkUF w.
Proof. intro D;destruct(YCC _ D)as[L H];change(2701131776<=w2n w)in L;change(w2n w+8<=33806089704)in H;split;lia. Qed.
Lemma YkUr s i j e x b w a:YkUm i e=Some(x,b,w) ->Ya s i j ->eval s e=Some(ValWord a) ->YkUF a ->YkUk b=Some x/\YkUo s b j w.
Proof.
intros Q I E N;unfold YkUm in Q.
destruct e as[ | | | | | | | | |f es| | | | | |];try discriminate Q;destruct f;try discriminate Q.
destruct es as[|b0[|t[|? ?]]];try discriminate Q.
destruct(YkUk b0)as[x0|]eqn:Bn;[|discriminate Q];destruct(YkUl i t)as[w0|]eqn:St;[|discriminate Q];injection Q as<- <- <-;split;[exact Bn|].
cbn[eval extra.OPT_MMAP]in E;destruct(eval s b0)as[vb|]eqn:Eb;[|discriminate E].
assert(T:eval s t=Some(ValWord(j*n2w w0)%w)).
{ unfold Ya in I;destruct t as[ |k y| | | | | | | | |g gs| | | | |];try discriminate St.
- destruct k;[|discriminate St];cbn[YkUl]in St;destruct(Yd0 i y)eqn:Nm;[|discriminate St];injection St as<-;apply YkUp in Nm;subst y.
cbn[eval];rewrite I;do 3 f_equal;rewrite<-(n2w_w2n j)at 2;rewrite word_mul_n2w,N.mul_1_r;symmetry;apply n2w_w2n.
- cbn[YkUl]in St;destruct g;destruct gs as[|q0[|q1[|? ?]]];try discriminate St; (destruct q0 as[ |[]y| | | | | | | | | | | | | |];try discriminate St);try(destruct q1 as[m| | | | | | | | | | | | | | |];discriminate St).
destruct q1 as[m| | | | | | | | | | | | | | |];try discriminate St.
destruct(Yd0 i y)eqn:Nm;[|discriminate St];injection St as<-;apply YkUp in Nm;subst y;cbn[eval extra.OPT_MMAP];rewrite I;cbn;rewrite n2w_w2n;reflexivity. }
rewrite T in E;destruct vb as[[c]|?|? ?];cbn in E;try discriminate E;exists c;split;[exact Eb|].
injection E as E;rewrite(proj1 WORD_ADD_0)in E;rewrite E;exact N.
Qed.
Lemma YkUs i j:forall e s x b w v,mapped s ->Ya s i j ->loads i e=Some(x,b,w) ->eval s e=Some v ->YkUk b=Some x/\YkUo s b j w.
Proof.
fix IH 1;intros e s x b w v M I Q E;pose proof(proj2 M)as D.
destruct e as[c|k y|es|n e|nm fs|nm e|sh e|e|e|f es|f es|c a1 a2|h a1 a2| | |];cbn[loads]in Q;try discriminate Q.
- cbn[eval]in E;destruct(eval s e)as[v0|]eqn:V;[|discriminate E];exact(IH e s x b w v0 M I Q V).
- cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[a]|?|? ?]|]eqn:V;try discriminate E.
destruct sh;try exact(IH e s x b w _ M I Q V);destruct(YkUm i e)as[r|]eqn:A;[injection Q as ->|exact(IH e s x b w _ M I Q V)].
refine(YkUr s i j e x b w a A I V _);rewrite D in E;unfold mem_load in E;cbn[mem_load_f]in E;apply YkUq.
destruct(classical_dec _)as[Y|]in E;[exact Y|discriminate E].
- cbn[eval]in E;destruct(eval s e)as[[[a]|?|? ?]|]eqn:V;try discriminate E.
destruct(YkUm i e)as[r|]eqn:A;[injection Q as ->|exact(IH e s x b w _ M I Q V)].
refine(YkUr s i j e x b w a A I V _);destruct(mem_load_byte _ _ _ _)as[z|]eqn:L in E;[|discriminate E];exact(YkUG _(byte_read _ _ _ _ _ D L)).
- destruct es as[|a1[|a2[|? ?]]];try discriminate Q;cbn[eval extra.OPT_MMAP]in E;destruct(eval s a1)as[v1|]eqn:V1;try discriminate E.
+exact(IH a1 s x b w v1 M I Q V1).
+destruct(eval s a2)as[v2|]eqn:V2;[|discriminate E];destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- destruct es as[|a1[|a2[|? ?]]];try discriminate Q;cbn[eval extra.OPT_MMAP]in E;destruct(eval s a1)as[v1|]eqn:V1;try discriminate E.
destruct(eval s a2)as[v2|]eqn:V2;[|discriminate E];destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- cbn[eval]in E;destruct(eval s a1)as[v1|]eqn:V1;[|discriminate E];destruct(eval s a2)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- cbn[eval]in E;destruct(eval s a1)as[v1|]eqn:V1;[|discriminate E];destruct(eval s a2)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
Qed.
Lemma YkUt i j s x b w l:forall vs,mapped s ->Ya s i j ->YkUn i l=Some(x,b,w) ->extra.OPT_MMAP(eval s)l=Some vs ->YkUk b=Some x/\YkUo s b j w.
Proof.
induction l as[|e r IH];intros vs M I Q E;[discriminate Q|];cbn[YkUn extra.OPT_MMAP]in Q,E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[ws|];[|discriminate E].
destruct(loads i e)as[q|]eqn:L;[injection Q as ->;exact(YkUs i j e s x b w v M I L V)|exact(IH ws M I Q eq_refl)].
Qed.
Lemma YkUu s t b x:YkUk b=Some x ->FLOOKUP(locals s)x=FLOOKUP(locals t)x ->eval s b=eval t b.
Proof.
intros Q E;destruct b as[ |k y| |n e| | | | | | | | | | | |];try discriminate Q;[destruct k;[|discriminate Q];injection Q as ->;exact E|].
destruct e as[ |k y| | | | | | | | | | | | | |];try discriminate Q;destruct k;[|discriminate Q];injection Q as ->;cbn[eval];rewrite E;reflexivity.
Qed.
Lemma YkUv s t b x j w:YkUk b=Some x ->FLOOKUP(locals s)x=FLOOKUP(locals t)x ->YkUo s b j w ->YkUo t b j w.
Proof. intros Q E(c&V&N);exists c;split;[rewrite<-(YkUu s t b x Q E);exact V|exact N]. Qed.
Lemma YkUw i j:forall p s u x b w,mapped s ->Ya s i j ->must i p=Some(x,b,w) ->evaluate(p,s)=(None,u) ->YkUk b=Some x/\YkUo s b j w.
Proof.
induction p as[|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |kind f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s u x b w M I Q E;cbn[must]in Q;try discriminate Q;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(loads i e)as[r|]eqn:L;[injection Q as ->;exact(YkUs i j e s x b w v M I L V)|].
destruct(bool_decide _)in E;[|discriminate E];destruct(evaluate(p,_))as[r1 u1]eqn:P;injection E as ->_.
unfold clear in Q;destruct(Ydr y i)as[->|Di];[discriminate Q|];destruct(must i p)as[[[y0 c]w']|]eqn:Mp;[|discriminate Q].
destruct(Ydr y y0)as[->|Dy];[discriminate Q|];injection Q as -> -> ->.
change(set_locals(locals s|+ (y,v))s)with(set_var y v s)in P.
assert(Oth:forall z,y<>z ->FLOOKUP(locals(set_var y v s))z=FLOOKUP(locals s)z).
{ intros z Dz;change(FLOOKUP(locals s|+ (y,v))z=FLOOKUP(locals s)z);rewrite FLOOKUP_UPDATE;destruct(decide(y=z));congruence. }
assert(I1:Ya(set_var y v s)i j)by(unfold Ya;rewrite(Oth i Di);exact I).
destruct(IHp(set_var y v s)u1 x b w(M:mapped(set_var y v s))I1 eq_refl P)as[Bn N];split;[exact Bn|].
exact(YkUv _ s b x j w Bn(Oth x Dy)N).
- destruct(eval s e)as[w0|]eqn:V;[|discriminate E];exact(YkUs i j e s x b w w0 M I Q V).
- destruct(eval s d)as[v1|]eqn:V1;[|discriminate E];destruct(eval s e)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
refine(YkUt i j s x b w[d;e] [v1;v2]M I Q _);cbn[extra.OPT_MMAP];rewrite V1,V2;reflexivity.
- destruct(eval s d)as[v1|]eqn:V1;[|discriminate E];destruct(eval s e)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
refine(YkUt i j s x b w[d;e] [v1;v2]M I Q _);cbn[extra.OPT_MMAP];rewrite V1,V2;reflexivity.
- destruct(evaluate(p1,s))as[[z|]u1]eqn:P1;[discriminate E|].
destruct(must i p1)as[r|]eqn:M1;[injection Q as ->;exact(IHp1 s u1 x b w M I eq_refl P1)|].
destruct(framed i p1)eqn:Fi;[|discriminate Q];destruct(must i p2)as[[[y c]w']|]eqn:M2;[|discriminate Q];destruct(framed y p1)eqn:Fy;[|discriminate Q];injection Q as -> -> ->.
assert(Si:FLOOKUP(locals u1)i=FLOOKUP(locals s)i)by exact(Ybf _ _ Fi s u1 None P1 ltac:(cbn;auto)).
assert(Sx:FLOOKUP(locals u1)x=FLOOKUP(locals s)x)by exact(Ybf _ _ Fy s u1 None P1 ltac:(cbn;auto)).
destruct(IHp2 u1 u x b w(YI _ _ _ _ P1 M)ltac:(unfold Ya;rewrite Si;exact I)eq_refl E)as[Bn N];split;[exact Bn|exact(YkUv u1 s b x j w Bn Sx N)].
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];exact(YkUs i j e s x b w v M I Q V).
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:V;[|discriminate E];exact(YkUt i j s x b w args vs M I Q V).
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:V;[|discriminate E];exact(YkUt i j s x b w args vs M I Q V).
Qed.
Variable c:cmp.
Variable e:exp 64.
Variable i x:mlstring.
Variable b:exp 64.
Variable w:N.
Variable body:prog 64.
Let g:exp 64:=Cmp c(Var Local i)e.
Hypothesis Must:must i body=Some(x,b,w).
Hypothesis Fixed:framed x body=true.
Hypothesis Step:framed_stride i body=Some 1.
Hypothesis Pos:0<w.
Hypothesis Small:w<=2^62.
Variable price:N.
Hypothesis Pay:@Yb9 F YE body price.
Theorem read_loop:YIN w<dimword 64 ->@Yb9 F YE(While g body) (YE(While g body)+(YE(While g body)+price)*(YIN w+1)).
Proof.
intros Cap s r t n M E Nt W.
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ unfold Ya,g;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W;rewrite Q in W;injection W as<-;lia. }
set(near:=fun j:N=>YkUk b=Some x/\YkUo s b(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YIN w).
{ intros m All;destruct(All 0 ltac:(lia))as(_&a&A&_).
refine(record_room(a+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(_&a' &A' &N);rewrite A in A';injection A' as<-.
replace(a+j0*n2w w+n2w(j*w))%w with(a+(j0+n2w j)*n2w w)%w;[exact N|exact(YkUY a j0 j w)]. }
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YIN w/\(forall j,j<v ->near j) /\mapped st/\FLOOKUP(locals st)x=FLOOKUP(locals s)x/\m=YIN w+1-v).
refine(Yn7 YE g body inv price _(YIN w+1)s r t _ E Nt n W).
2:{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[reflexivity|lia]]]]]. }
intros st m z res u(v&Idx&Le&Done&Map&Dt& ->)Test NZ Fuel Run OK.
split;[intros k0 K0;exact(Pay(dec_clock st)_ _ _ Map Run OK K0)|].
pose proof(Y99 _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(YkUw i _ body(dec_clock st)u x b w Map Idx Must Run)as[Bn N];split;[exact Bn|exact(YkUv(dec_clock st)s b x _ w Bn Dt N)]. }
assert(Lt:v<YIN w)by(apply Enough;intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]).
exists(YIN w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite YkUZ;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YI _ _ _ _ Run Map)|split;[|reflexivity]].
rewrite<-Dt;exact(Ybf _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto)).
Qed.
End Reads.
Definition YkUx(price:prog 64 ->option N) (e:exp 64)p:option N:=match e with|Cmp _(Var Local i)_=>match must i p with None=>None|Some(x,_,w)=>if andb(framed x p) (andb(0<?w) (andb(w<=?2^62) (YIN w<?dimword 64)))then match framed_stride i p,price p with|Some 1,Some n=>Some(YE(While e p)+(YE(While e p)+n)*(YIN w+1))|_,_=>None end else None end|_=>None end.
Theorem YkUy {F} price e p n:(forall q k,price q=Some k ->@Yb9 F YE q k) ->YkUx price e p=Some n ->@Yb9 F YE(While e p)n.
Proof.
intros Pay Q;unfold YkUx in Q;destruct e as[ | | | | | | | | | | |c a z| | | |];try discriminate Q;destruct a as[ |k i| | | | | | | | | | | | | |];try discriminate Q;destruct k;[|discriminate Q].
destruct(must i p)as[[[x b]w]|]eqn:Mu;[|discriminate Q];destruct(andb _ _)eqn:Ok in Q;[|discriminate Q].
apply andb_true_iff in Ok as[Fx Ok];apply andb_true_iff in Ok as[P0 Ok];apply andb_true_iff in Ok as[P1 P2];apply N.ltb_lt in P0,P2;apply N.leb_le in P1.
destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[k|]eqn:Pk;[|discriminate Q];injection Q as<-.
exact(read_loop c z i x b w p Mu Fx St P0 P1 k(Pay p k Pk)P2).
Qed.
End QJh.
Module Qov.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QJ Qbf QdY Qfb Qpu QbQ QJB QHI Qik QJh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition lower(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.min x y)|Some x,None=>Some x|None,y=>y end.
Definition YkUz(L:list text)m T n e q:option N:=let body b:=option_map rc(price(known m T) (any_loop L m)n b[])in lower(YkUx body e q) (lower(YkUf body e q) (any_loop L m e q)).
Definition read_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (YkUz L(fst a) (snd a)n)n p l.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma YkV0 a b p n:(forall k,a=Some k ->@Yb9 F YE p k) ->(forall k,b=Some k ->@Yb9 F YE p k) ->lower a b=Some n ->@Yb9 F YE p n.
Proof.
intros A B Q;destruct a as[x|],b as[y|];cbn[lower]in Q;try discriminate Q;injection Q as<-;[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_dec x y)as[-> | ->];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma YkV1 n m T:@Yds F(YaN m) ->List.Forall(row_fine F)T ->loops_ok(YkUz L m T n)F.
Proof.
intros Env All e q k Q;unfold YkUz in Q;cbv zeta in Q.
assert(Pay:forall b c,option_map rc(price(known m T) (any_loop L m)n b[])=Some c ->@Yb9 F YE b c).
{ intros b c P s r t j M E Nt W;destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (any_loop_ok F L Ls m Env)b s[]o M(knows_none F s)B r t j E Nt W)). }
refine(YkV0 _ _ _ k _ _ Q);[intros c R;exact(YkUy _ e q c Pay R)|intros c Q'].
refine(YkV0 _ _ _ c _ _ Q');intros c' R;[exact(YkUg _ e q c' Pay R)|exact(any_loop_ok F L Ls m Env e q c' R)].
Qed.
End Sound.
End Qov.
Module Qga.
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
Import QaR Qe9 Qaz QbZ Qap QbR QT QN QQ QdY Qs5.
Import QdJG Qs5 QdIj QaO QbQ Qbf QJ QrG QoB Qfb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work YE.
  Arguments meets {F}.
Arguments join_l {F}.
Arguments join_r {F}.
Arguments while_not_break {F}.
Arguments knows_kept {F}.
Arguments meets_scope {F}.
Arguments ranges_args {F}.
Ltac reveal:=cbn[rc].
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac done_with t:=split;[reveal;lia|t].
Lemma YkV2(x y:word 64):w2n(word_or x y)=N.lor(w2n x) (w2n y).
Proof.
unfold word_or;rewrite w2n_n2w;apply N.mod_small.
destruct(N.eq_dec(N.lor(w2n x) (w2n y))0)as[->|D];[reflexivity|].
change(dimword 64)with(2^64);apply N.log2_lt_pow2;[lia|];rewrite N.log2_lor.
assert(B:forall z:word 64,N.log2(w2n z)<64).
{ intro z;pose proof(w2n_lt z)as L;change(dimword 64)with(2^64)in L;destruct(N.eq_dec(w2n z)0)as[->|];[reflexivity|apply N.log2_lt_pow2;lia]. }
pose proof(B x);pose proof(B y);lia.
Qed.
  Definition YkV3(l:renv) (e:exp 64):rng:=match e with|Op asm.Or[a;b;c;d]=>let z x:=N.size(snd(flat(range l x)))in(0,2^N.max(N.max(z a) (z b)) (N.max(z c) (z d))-1) |_=>range l e end.
Lemma YkV4 x y k:x<=y ->N.size y<=k ->x<2^k.
Proof. intros A K;eapply N.le_lt_trans;[exact A|eapply N.lt_le_trans;[apply N.size_gt|apply N.pow_le_mono_r;lia]]. Qed.
Lemma YkV5 {F} (s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(YkV3 l e)v.
Proof.
intros K e v E;destruct e as[ | | | | | | | | |f es| | | | | |];try exact(range_sound s l K _ v E);destruct f;try exact(range_sound s l K _ v E).
destruct es as[|a[|b[|c[|d[|? ?]]]]];try exact(range_sound s l K _ v E);cbn[YkV3].
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E];destruct(eval s c)as[vc|]eqn:Ec;[|discriminate E];destruct(eval s d)as[vd|]eqn:Ed;[|discriminate E].
pose proof(range_sound s l K a va Ea)as Ra;pose proof(range_sound s l K b vb Eb)as Rb;pose proof(range_sound s l K c vc Ec)as Rc;pose proof(range_sound s l K d vd Ed)as Rd.
destruct va as[[a0]|?|? ?],vb as[[b0]|?|? ?],vc as[[c0]|?|? ?],vd as[[d0]|?|? ?];try discriminate E.
apply flat_inside in Ra,Rb,Rc,Rd;cbn in E;injection E as<-.
set(x:=snd(flat(range l a)))in*;set(y:=snd(flat(range l b)))in*;set(z:=snd(flat(range l c)))in*;set(t:=snd(flat(range l d)))in*;clearbody x y z t.
set(k:=N.max(N.max(N.size x) (N.size y)) (N.max(N.size z) (N.size t))).
assert(L:w2n(word_or a0(word_or b0(word_or c0(word_or d0(n2w 0)))))<2^k).
{ rewrite !YkV2;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r.
repeat apply lor_below;[apply(YkV4 _ x)|apply(YkV4 _ y)|apply(YkV4 _ z)|apply(YkV4 _ t)];first[tauto|unfold k;lia]. }
apply inside_of;cbn[fst snd];split;[apply N.le_0_l|apply N.lt_le_pred in L;rewrite N.sub_1_r;exact L].
Qed.
Section Cost.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint cost(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YE p in match p with|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(cost q(setr x(YkV3 l e)l)) |Seq a b=>match cost a l with None=>None|Some r=>match rn r with|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match cost b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(cost b(refine e false l))else if 1<=?fst g then charged c(cost a(refine e true l))else match cost a(refine e true l),cost b(refine e false l)with|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end|While e q=>match turns c e(cost q)fuel l with Some r=>Some r|None=>match X l e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|Some(d,Some(_,(key,h)))=>match cost h(setr key top l)with None=>None|Some r=>Some {|rc:=c+n+rc r;rn:=join(Some(match d with Some(Local,x)=>setr x ret l|_=>l end)) (rn r);rb:=rb r;rr:=rr r|} end end end|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (cost q(setr x ret l))end|_=>None end.
End Cost.
Section Reached.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YvT f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,reached root start body s ->mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YE body s=Some k ->k<=fst out/\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Hypothesis Ts:forall f args out,T f args=Some out ->YvT f args out.
Definition YBe:=forall l e q n,X l e q=Some n ->forall(s:state 64 F)r t k,reached root start(While e q)s ->knows s l ->mapped s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While e q)s=Some k ->k<=n.
Hypothesis Xs:YBe.
Lemma YGj f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->knows s l ->args=es ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YE body(set_locals ls(dec_clock s))=Some k ->k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R Rb M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs Rb M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition YkV6 p(g:renv ->option result2):=forall(s:state 64 F)l o,reached root start p s ->mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->meets o r t k.
Lemma YkV7 e q step next:YkV6 q step ->YkV6(While e q)next ->YkV6(While e q) (turn_once(YE(While e q))e step next).
Proof.
intros Step Next s l o Re M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YE(While e q))in*.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
pose proof(range_sound s l K e)as Rg.
assert(Stop:c<=rc o).
{ destruct(snd(flat(range l e))=?0);[injection Q as<-;cbn;lia|];destruct(step _)as[b|];[|discriminate Q];destruct(rn b);[|injection Q as<-;cbn;lia].
destruct(next _);[injection Q as<-;cbn;lia|discriminate Q]. }
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in E,W,Kr.
{ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg;injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|].
destruct(N.eqb_spec(snd(flat(range l e)))0);[injection Q as<-;exists l;auto|];destruct(step _)as[b|];[|discriminate Q].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|];destruct(join_l s _(rb b)_ eq_refl Kr)as(m&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l s _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m(conj E1 K1))]. }
assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|];cbn[negb andb]in W.
destruct(N.eqb_spec(snd(flat(range l e)))0)as[Z0|_];[lia|];destruct(step _)as[b|]eqn:Sb;[|discriminate Q].
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite<-YaS in W;destruct(YaC YE q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
assert(Nz:w<>n2w 0)by(intro Q0;rewrite(proj2(bool_decide_spec _)Q0)in Z;discriminate Z);apply N.eqb_neq in C.
pose proof(reached_child _ _ _ _ _ _ Re(while_body_run e q s w V Nz C))as Rq.
pose proof(Step(dec_clock s)_ b Rq M Kr Sb ob u j B No J)as[Lb Out];pose proof(YI _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaC YE(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in*.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as<-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[Yku]in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(m&Em&Km);destruct(join_r u out _ m Em Km)as(m1&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l u _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m1(conj E1 K1))].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(a&Ea&Ra);destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rr];[exact(ret_l _(rr p)a _ Ea Ra)|exact(ex_intro _ a(conj Ea Ra))].
- rewrite Hh in W;pay W;destruct Out as(l' &E' &K');rewrite E' in Q;destruct(next l')as[p|]eqn:Np;[|discriminate Q].
pose proof(Next u l' p(reached_child _ _ _ _ _ _ Re(while_next_run e q s w None u V Nz C B(or_introl eq_refl)))Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+destruct Oh as(m&Em&Km).
exfalso;exact(while_not_break _ _ _ _ E).
+destruct Oh as(a&Ea&Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+destruct Oh as(m&Em&Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma YkV8 e q step n:YkV6 q step ->YkV6(While e q) (turns(YE(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o Re M K Q;rewrite turns_once in Q;[refine(YkV7 e q step(fun _=>None)Step _ s l o Re M K Q);intros ? ? ? ? ? ? H;discriminate H|exact(YkV7 e q step _ Step IH s l o Re M K Q)].
Qed.
Lemma YkV9 kind f args:match kind with Some(_,Some _)=>False|_=>True end ->YkV6(panLang.Call kind f args) (cost T X fuel(panLang.Call kind f args)).
Proof.
intros NoH s l o Re M K Q r t k E Nt W;cbn[cost]in Q;cbv zeta in Q.
rewrite YaS in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
unfold YgT in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YE(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection Q as<-;reveal;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls sh)by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(YGj f args n ret args vs body ls sh s l ob u j Rw(reached_child _ _ _ _ _ _ Re(called_run kind f args s body ls sh Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]); (eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
Qed.
Theorem YkVA:forall p,YkV6 p(cost T X fuel p).
Proof.
fix IH 1;intros p s l o Re M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];pose proof(conj E(conj W Q))as Keep;cbn[cost]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(YkV8 e p(cost T X fuel p)fuel(IH p)s l o Re M K Tq r t k E Nt W)|].
destruct(X l e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs l e p n Xq s r t k Re K M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QO8.YaIR _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybf x(While e p)Fr s t None E Logic.I). }
all:rewrite YaS in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(cost T X fuel p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YE(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
assert(Rq:reached root start p(set_var x v s))by(refine(reached_child _ _ _ _ _ _ Re(dec_run x sh e p s v V _));apply bool_decide_spec in Sh;congruence).
rewrite<-YaS in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaC YE p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 Rq M(knows_set s l x _ v K(YkV5 s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as<-;(destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)]); (destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;done_with ltac:(exact I)]);injection E as<- <-;pay W;cbn[set_kvar].
+done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as<-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as<-;assert(k=YE(panLang.Store d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as<- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as<-;assert(k=YE(StoreByte d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(cost T X fuel p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaC YE p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M K Pa ob u j A No J)as[La Out].
assert(Lo:YE(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(cost T X fuel q _);[|discriminate Q]|];injection Q as<-;reveal;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?YaS,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km); (destruct(rn a);[destruct(cost T X fuel q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr]; [first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?YaS,J in W;destruct(YaC YE q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(cost T X fuel q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u A)) (YI _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YE(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(cost T X fuel q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(cost T X fuel p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(cost T X fuel p _);[|discriminate Q];destruct(cost T X fuel q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w V))as Rq;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr,Rq;rewrite<-YaS in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaC YE q s)as[j J];rewrite J in W;pay W;pose proof(fun b=>IH q s(refine e false l)b Rq)as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(cost T X fuel q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(cost T X fuel p _)as[a|];[|discriminate Q];destruct(cost T X fuel q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaC YE p s)as[j J];rewrite J in W;pay W;pose proof(fun b=>IH p s(refine e true l)b Rq)as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(cost T X fuel p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|exact Out]. }
destruct(cost T X fuel p _)as[a|]eqn:Pa;[|discriminate Q];destruct(cost T X fuel q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct kind as[[dst[[tag[key h]]|]]|];[|destruct Keep as(E0&W0&Q0);exact(YkV9(Some(dst,None))f args I s l o Re M K Q0 r t k E0 Nt W0)|destruct Keep as(E0&W0&Q0);exact(YkV9 None f args I s l o Re M K Q0 r t k E0 Nt W0)].
{ unfold YgT in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(cost T X fuel h _)as[p0|]eqn:P;[|destruct dst as[[[] ?]|];discriminate Q].
assert(Lo:rc o=YE(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+n+rc p0)by(destruct dst as[[[] ?]|];injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls sh)by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(YGj f args n ret args vs body ls sh s l ob u j Rw(reached_child _ _ _ _ _ _ Re(called_run(Some(dst,Some(tag,(key,h))))f args s body ls sh Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
- specialize(Out _ eq_refl);destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
destruct dst as[[[]x]|];injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]);first[exact(join_l _(Some l) (rn p0)l eq_refl K)|exact(join_l _(Some(setr x ret l)) (rn p0)_ eq_refl(knows_set(set_locals(locals s)u)l x ret _ K Out))].
- match type of B with _=(Some(Exception ?a0 ?b0),_)=>rename a0 into tg;rename b0 into v end.
destruct(bool_decide(tg=tag))eqn:Tg;[destruct(FLOOKUP(eshapes s)tg)as[sx|]eqn:Sx;[destruct(bool_decide(shape_of v=sx) &&is_valid_value s Local key v)eqn:Vd|]|];try solve[injection E as<- <-;pay W;split;[lia|exact I]].
apply bool_decide_spec in Tg;subst tg;apply andb_true_iff in Vd as[Se Vd];apply bool_decide_spec in Se.
pose proof(reached_child _ _ _ _ _ _ Re(handler_run dst tag key h f args s body ls sh v u sx Ent B Sx Se Vd))as Rq.
destruct(YaC YE h(set_var key v(set_locals(locals s)u)))as[z Hz];rewrite Hz in W;pay W.
pose proof(IH h(set_var key v(set_locals(locals s)u))_ p0 Rq(YI _ _ _ _ B M) (knows_set(set_locals(locals s)u)l key top v K(top_all v))P r t z E Nt Hz)as[Lz Oz].
split;[lia|];destruct dst as[[[]x]|];injection Q as<-;cbn[rn rb rr]; (destruct r as[[]|];try exact Oz);destruct Oz as(mm&Em&Km);first[exact(join_r t(Some(setr x ret l)) (rn p0)mm Em Km)|exact(join_r t(Some l) (rn p0)mm Em Km)]. }
- unfold YgT in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(cost T X fuel p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YE(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls ret')by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(YGj f args n ret args vs body ls ret' s l ob u j Rw(reached_child _ _ _ _ _ _ Re(bound_run x sh f args p s body ls ret' Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh))eqn:S1;cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'))eqn:S2;[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaC YE p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
apply bool_decide_spec in S1,S2;exact(IH p(set_var x v(set_locals(locals s)u))_ p0(reached_child _ _ _ _ _ _ Re(continuation_run x sh f args p s body ls ret' v u Ent B S1 S2)) (YI _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Price.
  Lemma YkVB m w T:@Yds F(YaN m) ->Yh1 root start(YaN w) ->List.Forall(row_fine F)T ->forall f args out,known w T f args=Some out ->YvT f args out.
Proof.
intros Low Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;intros ps body sh D s vs _;refine(known_ok F m T Low All f args out _ ps body sh D s vs);unfold known;rewrite Q;reflexivity.
- destruct(YaN w f)as[n|]eqn:P;[|discriminate H];injection H as<-.
intros ps body sh D s vs Re M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n D P s r t k Re M E Nt W)|intros v _;apply top_all].
Qed.
End Reached.
  Definition YkVC(X:renv ->exp 64 ->prog 64 ->option N) (F:Type):=forall l e q n,X l e q=Some n ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While e q)s=Some k ->k<=n.
Lemma YkVD {F} root(start:state 64 F)X:YkVC X F ->YBe root start X.
Proof. intros H l e q n Q s r t k _;exact(H l e q n Q s r t k). Qed.
  Theorem cost_sound {F} T X n p(s:state 64 F)l o:rows_ok T F ->YkVC X F ->mapped s ->knows s l ->cost T X n p l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->meets o r t k.
Proof.
intros Ts Xs M K Q;refine(YkVA p s T X n _(YkVD p s X Xs)p s l o(reached_root p s)M K Q).
intros f args out H ps body sh D s0 vs _;exact(Ts f args out H ps body sh D s0 vs).
Qed.
Fixpoint covers lo(l:list rng):bool:=match l with[]=>false|a::r=>andb(andb(fst a=?lo) (fst a<=?snd a)) (orb(snd a=?18446744073709551615) (covers(snd a+1)r))end.
Lemma YkVE l:forall lo n,covers lo l=true ->lo<=n ->n<=18446744073709551615 ->exists a,List.In a l/\inside a n.
Proof.
induction l as[|a r IH];intros lo n Q L H;[discriminate Q|];cbn[covers]in Q;apply andb_true_iff in Q as[Q R];apply andb_true_iff in Q as[Q0 Q1];apply N.eqb_eq in Q0;pose proof(proj1(N.leb_le _ _)Q1)as Q2.
destruct(N.le_gt_cases n(snd a))as[Le|Gt].
- exists a;split;[left;reflexivity|];unfold inside;rewrite Q1;lia.
- apply orb_true_iff in R as[R|R];[apply N.eqb_eq in R;lia|].
destruct(IH _ n R ltac:(lia)H)as(b&Ib&Hb);exists b;split;[right;exact Ib|exact Hb].
Qed.
Fixpoint YkVF T X n x p(l:list rng):option N:=match l with[]=>Some 0|a::r=>match cost T X n p[(x,a)]with None=>None|Some o=>match YkVF T X n x p r with Some d=>Some(N.max(rc o)d)|None=>None end end end.
  Definition YkVG(X:renv ->exp 64 ->prog 64 ->option N)T n(w:YoJ)f:YoJ:=match FLOOKUP Yi f with None=>w|Some(ps,(p,_))=>match cost(known w T)X n p[]with Some o=>w|+ (f,rc o)|None=>YRi w f end end.
Lemma YkVH {A B} (step:A ->B ->A) (P:A ->Prop):(forall a b,P a ->P(step a b)) ->forall l a,P a ->P(List.fold_left step l a).
Proof. intros H;induction l as[|b r IH];intros a Q;[exact Q|exact(IH _(H a b Q))]. Qed.
Section Sinks.
Context {F:Type} (root:prog 64) (start:state 64 F) (m:YoJ) (X:renv ->exp 64 ->prog 64 ->option N).
Hypothesis Env:@Yds F(YaN m).
Hypothesis Xs:YkVC X F.
Lemma YakI T w n p o:List.Forall(row_fine F)T ->Yh1 root start(YaN w) ->cost(known w T)X n p[]=Some o ->YbY root start p(rc o).
Proof.
intros All Wn B s r t k Re M E Nt W.
exact(proj1(YkVA root start _ _ n(YkVB root start m w T Env Wn All) (YkVD root start X Xs)p s[]o Re M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma YkVI T n w f:List.Forall(row_fine F)T ->Yh1 root start(YaN w) ->Yh1 root start(YaN(YkVG X T n w f)).
Proof.
intros All Wn;unfold YkVG;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Wn].
destruct(cost _ _ _ _ _)as[o|]eqn:B;[|exact(Yas3 root start w f Wn)].
exact(Y4s root start w f ps p sh(rc o)Wn D(YakI T w n p o All Wn B)).
Qed.
Lemma YkVJ T n fs w:List.Forall(row_fine F)T ->Yh1 root start(YaN w) ->Yh1 root start(YaN(List.fold_left(YkVG X T n)fs w)).
Proof. intros All;exact(YkVH(YkVG X T n) (fun w=>Yh1 root start(YaN w)) (fun w f H=>YkVI T n w f All H)fs w). Qed.
  Lemma split_body T w n x p l c:List.Forall(row_fine F)T ->Yh1 root start(YaN w) ->covers 0 l=true ->YkVF(known w T)X n x p l=Some c ->YbY root start p c.
Proof.
intros All Wn Cv Q s r t k Re M E Nt W.
assert(Kn:exists a,List.In a l/\knows s[(x,a)]).
{ destruct(FLOOKUP(locals s)x)as[v|]eqn:V.
- assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w0]|?|? ?];[|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]].
destruct(YkVE l 0(w2n w0)Cv ltac:(lia)ltac:(pose proof(w2n_lt w0)as Lt;change(dimword 64)with 18446744073709551616 in Lt;lia))as(a&Ia&Ha);exists a;split;[exact Ia|exact Ha]. }
destruct In0 as(a&Ia&Ra);exists a;split;[exact Ia|];intros y b u A L;cbn[rassoc]in A;destruct(Ydr y x)as[->|];[|discriminate A].
injection A as<-;rewrite V in L;injection L as<-;exact Ra.
- exists(List.hd top l);split;[destruct l;[discriminate Cv|left;reflexivity]|].
intros y b u A L;cbn[rassoc]in A;destruct(Ydr y x)as[->|];[rewrite V in L;discriminate L|discriminate A]. }
destruct Kn as(a&Ia&Kn).
assert(Pr:exists o,cost(known w T)X n p[(x,a)]=Some o/\rc o<=c).
{ clear -Q Ia;revert c Q Ia;induction l as[|b l IH];intros c Q Ia;[destruct Ia|];cbn[YkVF]in Q.
destruct(cost(known w T)X n p[(x,b)])as[o|]eqn:P;[|discriminate Q];destruct(YkVF _ _ _ _ _ l)as[d|];[|discriminate Q];injection Q as<-.
destruct Ia as[->|Ia];[exists o;split;[exact P|apply N.le_max_l]|].
destruct(IH d eq_refl Ia)as(o' &P' &L);exists o';split;[exact P'|exact(N.le_trans _ _ _ L(N.le_max_r _ _))]. }
destruct Pr as(o&P&L).
exact(N.le_trans _ _ _(proj1(YkVA root start _ _ n(YkVB root start m w T Env Wn All) (YkVD root start X Xs)p s _ o Re M Kn P r t k E Nt W))L).
Qed.
End Sinks.
End Qga.
Module Qc6.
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
Import QU QT Qb4 Qap QQ QN QbR QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ QuK Qqo Qbr Qi2 Qe4 QCo QmF QmX Qpu Qb4.
Local Opaque root_lookup.
Import Qll Qew Qda Qcv QbI Qch Qav Qfe Qfj QJ Qe9 Qap Qbr Qhz QaR Qbw QmF Qad Qax QgB QmX Qpu.
Local Opaque root_lookup.
  Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+Yo8(globals s).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->Ybr s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=Yo8 gs<=n.
Lemma fits_other n gs key v:YaD4 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,Yo8;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@YsZ(fits n)F allow) ->arena_check allow p=true ->mapped s ->Ybr s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l;exact(Ypr(fits(Yo8(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaS in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaC YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(YaC YE q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->pays s(If e p q) (YE(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?YaS in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaC YE q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaC YE p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
  Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1 ->pays s(panLang.Call(Some(None,None))f args) (YE(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
  Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays s(While g body) (YE(While g body)+(YE(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaC YE body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-YaS,J in W.
destruct res as[res|];[destruct res|];cbn[Yku]in W;cbn[left]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(YaC YE(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.
  Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(check_marks[]p)(andb(Yg5 p)(excludes_site YmH YmR p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:check_marks[]p=true ->Yg5 p=true ->excludes_site YmH YmR p=true ->mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy) \/Yo8(globals s)=1+w2n Yy).
{ unfold Yo8;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yy));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yh2 p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold Yo8 in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yy));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yy));lia.
- pose proof(Yb6v(globals t))as Cap;rewrite Full in Fit;change(w2n Yy)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@YsZ(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6w _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
  Definition below_heap {F} (s t:state 64 F):=Yo8(globals t)<=Yo8(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(Ypr(fits(Yo8(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->exists body ls rt rv z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->w2n n<>0 ->evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->Yo8(globals t)<Yo8(globals s).
Proof.
intros Chk M Ev Nz E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(proj2(Yb6w _ _ _ _(dec_clock s)z rv(proj1 M)L B)Nz)as Drop;change(globals(dec_clock s))with(globals s)in Drop.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
rewrite G;exact(N.le_lt_trans _ _ _ Le Drop).
Qed.
Definition key_short:=match Yh guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yh guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->Yo8(globals t)<Yo8(globals s).
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ _ E);[vm_compute;reflexivity| |vm_compute;discriminate].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YI _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:Yo8(globals u)<Yo8(globals u1)).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ _ A);[vm_compute;reflexivity|reflexivity|vm_compute;discriminate]. }
exact(N.lt_le_trans _ _ _ Lt Le).
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(Yqq _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Definition set_rest:=match Yh guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]1.
Proof.
intros M body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:Yo8(globals u)<Yo8(globals e2))by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(globals e2)with(globals s)in Lt end.
assert(Mu:mapped u)by exact(YI _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;unfold room;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Yo8(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;unfold room;lia.
Qed.
  Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:Yh1 root start callee.
Variable marks:prog 64 ->option N.
Fixpoint has_set(p:prog 64):bool:=match p with|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(bool_decide(f=strlit "mpt_set"))(has_set b) |Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b|panLang.Call _ f _=>bool_decide(f=strlit "mpt_set")|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with|Dec _ _ _ b=>YiK(YE p)(heap_quote b) |DecCall _ _ f _ b=>if grows f then YiK(YE p)(YnW(callee f)(heap_quote b))else None|Seq a b=>YiK 1(YnW(heap_quote a)(heap_quote b)) |If _ a b=>YiK(YE p)(Yyi N.max(heap_quote a)(heap_quote b)) |panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?C then Some(YE p)else None|None=>None end else None|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs&_&L&_);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YMZ root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_seq.
+exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_if.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u C);[|discriminate Q];injection Q as<-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 1 _(set_takes s _ _ _ _ M)(N.le_refl _))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k 0 _(grows_takes s _ _ M Gr)_ M)|lia].
+intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
+intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
  Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:framed_stride i b=Some 1 ->L<2^63 -> (forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) -> (forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->framed_stride i b=Some 1 ->paid C root start b row ->reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkLP st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(Y99 _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YI _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End Qc6.
Module QcM.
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
Import QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QAX.
Import list.
Import QuK Qqo Qi2 Qe4 QCo.
Import Qew QaS Qfe QJ Qe9 Qap QaO Qhz QaR Qad Qpu Qag Qc6 Qni Qch QbI Qav Qfj.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Definition resumes(r:option(panSem.result 64)):bool:=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>false|_=>true end.
Definition has_heap {F} (s:state 64 F):=exists low,YaK low(globals s).
Definition floor_ok(p:prog 64):bool:=check_marks[]p&&Yg5 p&&excludes_site YmH YmR p.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition owed(r:option(panSem.result 64)) (t:state 64 F):=if resumes r then C*room t else 0.
Definition Yd8(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k+owed r t<=b+C*room s/\(resumes r=true ->has_heap t).
Definition Yby root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 s p b.
Lemma YvV(s:state 64 F)hp:FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->room s=1+(w2n Yy-w2n hp).
Proof.
intros H B;unfold room,Yo8;rewrite H.
change(1+(if w2n hp<=?w2n Yy then w2n Yy-w2n hp else 1+w2n Yy)=1+(w2n Yy-w2n hp)).
destruct(N.leb_spec(w2n hp) (w2n Yy));[reflexivity|lia].
Qed.
Lemma YkVK low(s:state 64 F):YaK low(globals s) ->exists hp:word 64,YaK(w2n hp)(globals s) /\room s=1+(w2n Yy-w2n hp).
Proof.
intros(hp&H&B);exists hp;split;[exists hp;split;[exact H|lia]|].
rewrite(YvV s hp H(proj2 B));reflexivity.
Qed.
Lemma YkVL hp(t:state 64 F):YaK hp(globals t) ->room t<=1+(w2n Yy-hp).
Proof.
intros(h&H&B);rewrite(YvV t h H(proj2 B));lia.
Qed.
Lemma YkVM r:resumes r=true ->Yb2a r.
Proof. destruct r as[[]|];cbn;intros;try discriminate;exact I. Qed.
Lemma YeB p(s t:state 64 F)r:floor_ok p=true ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->resumes r=true ->room t<=room s/\has_heap t.
Proof.
intros Ok M(low&H)E R;unfold floor_ok in Ok;apply andb_true_iff in Ok as[Ok No];apply andb_true_iff in Ok as[Marks Pure].
destruct(YkVK low s H)as(hp&Hp& ->).
pose proof(YNV p s t(w2n hp)r(proj1 M)Marks Pure No Hp E(YkVM r R))as T.
split;[exact(YkVL _ t T)|exists(w2n hp);exact T].
Qed.
Lemma Yr3 root(start:state 64 F)p b:floor_ok p=true ->YbY root start p b ->Yby root start p b.
Proof.
intros Ok B s Re M H r t k E Nt W;pose proof(B s r t k Re M E Nt W)as Le.
split;[|intro R;exact(proj2(YeB p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(YeB p s t r Ok M H E R));nia|lia].
Qed.
Lemma Y0a root(start:state 64 F)p a b:Yby root start p a ->a<=b ->Yby root start p b.
Proof. intros P L s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);split;[lia|exact Y]. Qed.
Lemma YkVN root(start:state 64 F)p b:Yby root start p b ->forall s r t k,reached root start p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->k<=b+C*room s.
Proof. intros P s r t k Re M H E Nt W;destruct(P s Re M H r t k E Nt W);lia. Qed.
  Lemma paid_dec root(start:state 64 F)key sh e q n:Yby root start q n ->Yby root start(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaS in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaC YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YE(Dec key sh e q)+j+owed o z<=YE(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:Yby root start p a ->Yby root start q b ->Yby root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaC YE q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma paid_if root(start:state 64 F)e p q a b:Yby root start p a ->Yby root start q b ->Yby root start(If e p q) (YE(If e p q)+N.max a b).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
rewrite<-?YaS in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(YaC YE q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q s Edge M H _ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
- destruct(YaC YE p s)as[j J];rewrite J in W;injection W as<-.
destruct(P s Edge M H _ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
Qed.
Lemma YkVO root(start:state 64 F)key sh f args q a b: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yby root start body a) ->Yby root start q b ->Yby root start(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s Re M H r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yby root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed o2 ?w]=>change(owed o2 w)with(owed o2 y)end;nia|exact Y2].
Qed.
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _<= ?rhs=>change(l+c*room z<=rhs)end;rewrite ?N.add_0_r;nia.
Lemma paid_call root(start:state 64 F)kind f args a b: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yby root start body a) ->Yg5(panLang.Call kind f args)=true -> (forall dst tag key h,kind=Some(dst,Some(tag,(key,h))) ->Yby root start h b) ->Yby root start(panLang.Call kind f args) (YE(panLang.Call kind f args)+(a+b)).
Proof.
intros P Pure Hd s Re M H r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yby root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(called_run kind f args s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- assert(W0:Some(YE(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[settle C z|intros _;exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold Yg5 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[YazT]in D;apply bool_decide_spec in D;congruence. }
destruct(YkVK low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[owed _ ?u]=>assert(Au:YaK(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkVL _ u Au)as Ru end.
split;[cbn[owed resumes];nia|intros _;eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(bool_decide(eid=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?YaS in W.
lazymatch type of E with evaluate(_,?entry)=_=>destruct(YaC YE handler entry)as[h Hw];destruct(Hd _ _ _ _ eq_refl entry(reached_child _ _ _ _ _ _ Re(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V))Mz(Y eq_refl)_ _ h E good Hw)as(X2&Y2);change(room entry)with(room z)in X2;change(source_work YE handler entry)with(source_work YE handler entry)in W;rewrite Hw in W end.
injection W as<-;split;[nia|exact Y2].
Qed.
  Theorem paid_rounds root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price:Yby root start body price -> (forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yd8 s(While g body) (YE(While g body)+(YE(While g body)+price)*n).
Proof.
intros Pay step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaC YE body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaS,J in W.
destruct res as[res|];[destruct res|];cbn[Yku]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m&smaller&next);destruct(YaC YE(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
  Section Quote.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Fixpoint uses(p:prog 64):bool:=match p with|Seq a b|If _ a b=>uses a||uses b|Dec _ _ _ b|While _ b=>uses b|DecCall _ _ f _ b=>match rate f with Some _=>true|None=>uses b end|panLang.Call kind f _=>match rate f with Some _=>true|None=>match kind with Some(_,Some(_,(_,h)))=>uses h|_=>false end end|_=>false end.
Definition YkVP f:option N:=match rate f with Some n=>Some n|None=>match FLOOKUP Yi f with Some(_,(b,_))=>if floor_ok b then prices f else None|None=>None end end.
Definition plus(a b:option N):option N:=match a,b with Some x,Some y=>Some(x+y)|_,_=>None end.
Fixpoint rate_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>if uses p then match p with|Seq a b=>plus(Some 1) (plus(rate_quote fuel a) (rate_quote fuel b)) |If _ a b=>match rate_quote fuel a,rate_quote fuel b with Some x,Some y=>Some(YE p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YE p)) (rate_quote fuel b) |DecCall _ _ f _ b=>plus(Some(YE p)) (plus(YkVP f) (rate_quote fuel b)) |panLang.Call kind f _=>if Yg5 p then plus(Some(YE p)) (plus(YkVP f)match kind with Some(_,Some(_,(_,h)))=>rate_quote fuel h|_=>Some 0 end)else None|_=>None end else if floor_ok p then plain p else None end.
Lemma YgJ a b n:plus a b=Some n ->exists x y,a=Some x/\b=Some y/\n=x+y.
Proof. destruct a as[x|],b as[y|];cbn;intro H;try discriminate;injection H as<-;eauto. Qed.
Variables(root:prog 64) (start:state 64 F).
Variable YNQ:forall p n,plain p=Some n ->YbY root start p n.
Variable YIK:Yh1 root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Yby root start body n.
Lemma YZq f n:YkVP f=Some n ->forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yby root start body n.
Proof.
unfold YkVP;intros Q ps body rt D;destruct(rate f)as[x|]eqn:R;[injection Q as<-;exact(rate_ok f ps body rt x D R)|].
rewrite D in Q;destruct(floor_ok body)eqn:Fl;[|discriminate Q];exact(Yr3 root start body n Fl(YIK f ps body rt n D Q)).
Qed.
Theorem YkVQ fuel:forall p n,rate_quote fuel p=Some n ->Yby root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|cbn[rate_quote]in Q].
destruct(uses p);[|destruct(floor_ok p)eqn:Fl;[exact(Yr3 root start p n Fl(YNQ p n Q))|discriminate Q]].
destruct p;try discriminate Q.
- apply YgJ in Q as(x&y& [= <-] &Q& ->);exact(paid_dec _ _ _ _ _ _ _(IH _ _ Q)).
- apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->);exact(paid_seq _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(rate_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(rate_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(paid_if _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
refine(paid_call _ _ _ _ _ _ _(YZq _ _ Qa)Pure _);intros dst tag key h ->;exact(IH _ _ Qb).
- apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
exact(YkVO _ _ _ _ _ _ _ _ _(YZq _ _ Qa) (IH _ _ Qb)).
Qed.
End Quote.
End Rate.
End QcM.
Module Qxb.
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
Import QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QAX.
Import list.
Import QuK Qqo Qi2 Qe4.
Import Qew QJ Qe9 Qap QaO Qhz QaR QmF Qpu Qc6 Qch.
Import Classical.
Import QcM QmF.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variable C:N.
Lemma YkVR root(start:state 64 F)p q a b:floor_ok p=true ->YbY root start p a -> (forall s u:state 64 F,mapped s ->evaluate(p,s)=(None,u) ->room u+1<=room s) ->Yby C root start q b ->Yby C root start(Seq p q) (1+(a+(b-C))).
Proof.
intros Ok P Less Q s Re M H r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))as Rp.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P s _ _ _ Rp M L Nt J)as Le;injection W as<-.
split;[|intro R;exact(proj2(YeB p s u _ Ok M H L R))].
unfold owed;destruct(resumes(Some z))eqn:R;[pose proof(proj1(YeB p s u _ Ok M H L R));change(1+j+C*room u<=1+(a+(b-C))+C*room s);nia|change(1+j+0<=1+(a+(b-C))+C*room s);lia].
- destruct(YaC YE q u)as[h Hw];rewrite Hw in W.
pose proof(P s _ _ _ Rp M L ltac:(discriminate)J)as X.
destruct(YeB p s u _ Ok M H L eq_refl)as(_&Hu);pose proof(Less s u M L)as Lt.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M)Hu _ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+(b-C))+C*room s);nia|exact Y2].
Qed.
  Lemma YkVS root(start:state 64 F)key sh f args q a b: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->YbY root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->Yby C root start q b ->Yby C root start(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros P Ok Q s Re M H r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeB _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:YbY root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Rules.
  Definition copy_name:mlstring:=strlit "acct_copy".
Definition YKW(p:prog 64):bool:=match p with panLang.Call(Some(Some(Local,_),None))f[_]=>bool_decide(f=copy_name)|_=>false end.
Definition YkVT:=match Yh guestFn_acct_copy with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma copy_decl:FLOOKUP Yi copy_name=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkVU {F} (s u:state 64 F)p:YKW p=true ->mapped s ->evaluate(p,s)=(None,u) ->room u+1<=room s.
Proof.
intros Q M E;unfold YKW in Q.
repeat match type of Q with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Q end.
apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite copy_decl in L;destruct(andb _ _)in L;[injection L as Lb<- <-|discriminate L].
match type of E with context[evaluate(body,?en)]=>assert(Me:mapped en)by exact M;destruct(evaluate(body,en))as[o z]eqn:B;change(room s)with(room en)end.
rewrite<-Lb in B;clear Lb.
destruct o as[[]|];try discriminate E.
repeat match type of E with(if ?b then _ else _)=_=>destruct b;try discriminate E end;injection E as<-.
match goal with|-room ?x+1<=_=>change(room x)with(room z)end.
match type of B with evaluate(_,?en)=(Some(panSem.Return ?v),_)=>assert(Lt:Yo8(globals z)<Yo8(globals en))end.
{ refine(alloc_takes(strlit "b")One(panLang.Const(n2w 56))YkVT _ z _(n2w 56)_ Me eq_refl _ B);[vm_compute;reflexivity|vm_compute;discriminate]. }
unfold room;lia.
Qed.
  Section Quote.
Context {F:Type}.
Variable C:N.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable marks:prog 64 ->option N.
Fixpoint copies(p:prog 64):bool:=match p with|Seq a b=>YKW a||copies a||copies b|If _ a b=>copies a||copies b|Dec _ _ _ b|DecCall _ _ _ _ b=>copies b|While _ b=>true|_=>false end.
Definition YkVV p:=uses rate p||copies p.
Definition YkVW k sh f l:option N:=match rate f with Some n=>Some n|None=>if floor_ok(DecCall k sh f l panLang.Skip)then prices f else None end.
Fixpoint paid_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>match marks p with Some n=>Some n|None=>if YkVV p then match p with|Seq a b=>if YKW a then(if floor_ok a then plus(Some 1) (plus(plain a) (option_map(fun n=>n-C) (paid_quote fuel b)))else None)else plus(Some 1) (plus(paid_quote fuel a) (paid_quote fuel b)) |If _ a b=>match paid_quote fuel a,paid_quote fuel b with Some x,Some y=>Some(YE p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YE p)) (paid_quote fuel b) |DecCall k sh f l b=>plus(Some(YE p)) (plus(YkVW k sh f l) (paid_quote fuel b)) |panLang.Call(Some(None,None))f _=>if Yg5 p then plus(Some(YE p)) (YkVP prices rate f)else None|_=>None end else if floor_ok p then plain p else None end end.
Variables(root:prog 64) (start:state 64 F).
Variable YNQ:forall p n,plain p=Some n ->YbY root start p n.
Variable YIK:Yh1 root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Yby C root start body n.
Theorem paid_quote_ok fuel:forall p n,(forall q m,List.In(q,m)(marked_regions marks p) ->Yby C root start q m) ->paid_quote fuel p=Some n ->Yby C root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Mk Q;[discriminate Q|cbn[paid_quote]in Q].
destruct(marks p)as[m0|]eqn:Em.
{ injection Q as<-;apply Mk;destruct p;cbn[marked_regions];rewrite Em;left;reflexivity. }
destruct(YkVV p);[|destruct(floor_ok p)eqn:Fl;[exact(Yr3 C root start p n Fl(YNQ p n Q))|discriminate Q]].
destruct p;try discriminate Q;cbn[marked_regions]in Mk;rewrite Em in Mk.
- apply YgJ in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Mk Q)).
- assert(M1:forall q m,List.In(q,m)(marked_regions marks p1) ->Yby C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_introl In)))).
assert(M2:forall q m,List.In(q,m)(marked_regions marks p2) ->Yby C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_intror In)))).
destruct(YKW p1)eqn:Cp.
+destruct(floor_ok p1)eqn:Fl;[|discriminate Q];apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
destruct(paid_quote fuel p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
exact(YkVR C _ _ _ _ _ _ Fl(YNQ _ _ Qa) (fun s u M E=>YkVU s u p1 Cp M E) (IH _ _ M2 Qc)).
+apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ M1 Qa) (IH _ _ M2 Qb)).
- assert(M1:forall q m,List.In(q,m)(marked_regions marks p1) ->Yby C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_introl In)))).
assert(M2:forall q m,List.In(q,m)(marked_regions marks p2) ->Yby C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_intror In)))).
destruct(paid_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(paid_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(paid_if C _ _ _ _ _ _ _(IH _ _ M1 Qa) (IH _ _ M2 Qb)).
- destruct o as[[[dst|] [hd|]]|];try discriminate Q.
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YgJ in Q as(x&y& [= <-] &Q& ->).
replace y with(y+0)by lia;refine(paid_call C _ _ _ _ _ _ _(YZq C prices rate _ _ YIK rate_ok _ _ Q)Pure _);intros ? ? ? ? Bad;discriminate Bad.
- apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
unfold YkVW in Qa;destruct(rate _)as[a0|]eqn:R.
+injection Qa as<-;exact(YkVO C _ _ _ _ _ _ _ _ _(fun ps body rt D=>rate_ok _ ps body rt a0 D R) (IH _ _ Mk Qb)).
+destruct(floor_ok _)eqn:Fl;[|discriminate Qa].
exact(YkVS C _ _ _ _ _ _ _ _ _(fun ps body rt D=>YIK _ ps body rt a D Qa)Fl(IH _ _ Mk Qb)).
Qed.
End Quote.
End Qxb.
Module QiX.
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
Import Qb4 QaR Qe9 Qaz QbZ Qap QT QN QaO QdY QhR Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qxb QJ Qch Qag QaS.
Import alist.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+c*room z<=rhs)end;rewrite ?N.add_0_r;nia.
Lemma at_dec s key sh e q n:mapped s ->has_heap s ->(forall v,eval s e=Some v ->sh=shape_of v ->Yd8 C(set_var key v s)q n) ->Yd8 C s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros M H Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaS in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaC YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YE(Dec key sh e q)+j+owed C o z<=YE(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma at_seq s p q a b:Yd8 C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->Yd8 C u q b) ->Yd8 C s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaC YE q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma at_if s e p q n:mapped s ->has_heap s ->(forall w,eval s e=Some(ValWord w) ->Yd8 C s(if negb(bool_decide(w=n2w 0))then p else q)n) ->Yd8 C s(If e p q) (YE(If e p q)+n).
Proof.
intros M H P r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
rewrite<-?YaS in W;specialize(P w eq_refl).
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
- destruct(YaC YE q s)as[j J];rewrite J in W;injection W as<-.
destruct(P _ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
- destruct(YaC YE p s)as[j J];rewrite J in W;injection W as<-.
destruct(P _ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
Qed.
Lemma YkVX s key sh f args q a b:mapped s ->has_heap s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Yd8 C(set_locals ls(dec_clock s))body a) -> (forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yd8 C en q b) ->Yd8 C s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros M H P Q r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz(Y eq_refl)ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma YkVY s key sh f args q a b:mapped s ->has_heap s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yd8 C en q b) ->Yd8 C s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros M H P Ok Q r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeB _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
Lemma at_call s kind f args a b:mapped s ->has_heap s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Yd8 C(set_locals ls(dec_clock s))body a) ->Yg5(panLang.Call kind f args)=true -> (forall dst tag key h en,kind=Some(dst,Some(tag,(key,h))) ->child_run(panLang.Call kind f args)s h en ->mapped en ->has_heap en ->Yd8 C en h b) ->Yd8 C s(panLang.Call kind f args) (YE(panLang.Call kind f args)+(a+b)).
Proof.
intros M H P Pure Hd r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- assert(W0:Some(YE(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[settle C z|intros _;exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold Yg5 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[YazT]in D;apply bool_decide_spec in D;congruence. }
destruct(YkVK low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[owed C _ ?u]=>assert(Au:YaK(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkVL _ u Au)as Ru end.
split;[cbn[owed resumes];nia|intros _;eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(bool_decide(eid=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?YaS in W.
lazymatch type of E with evaluate(_,?entry)=_=>destruct(YaC YE handler entry)as[h Hw];destruct(Hd _ _ _ _ entry eq_refl(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V)Mz(Y eq_refl)_ _ h E good Hw)as(X2&Y2);change(room entry)with(room z)in X2;change(source_work YE handler entry)with(source_work YE handler entry)in W;rewrite Hw in W end.
injection W as<-;split;[nia|exact Y2].
Qed.
Lemma at_copy s p q a b:mapped s ->has_heap s ->floor_ok p=true ->Qb4.Ybr s p a -> (forall u,evaluate(p,s)=(None,u) ->room u+1<=room s) ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->Yd8 C u q b) ->Yd8 C s(Seq p q) (1+(a+(b-C))).
Proof.
intros M H Ok P Less Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J)as Le;injection W as<-.
split;[|intro R;exact(proj2(YeB p s u _ Ok M H L R))].
unfold owed;destruct(resumes(Some z))eqn:R;[pose proof(proj1(YeB p s u _ Ok M H L R));change(1+j+C*room u<=1+(a+(b-C))+C*room s);nia|change(1+j+0<=1+(a+(b-C))+C*room s);lia].
- destruct(YaC YE q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X.
destruct(YeB p s u _ Ok M H L eq_refl)as(_&Hu);pose proof(Less u eq_refl)as Lt.
destruct(Q u eq_refl Hu _ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+(b-C))+C*room s);nia|exact Y2].
Qed.
Lemma Yz8 s p b:floor_ok p=true ->mapped s ->has_heap s ->Qb4.Ybr s p b ->Yd8 C s p b.
Proof.
intros Ok M H B r t k E Nt W;pose proof(B r t k E Nt W)as Le.
split;[|intro R;exact(proj2(YeB p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(YeB p s t r Ok M H E R));nia|lia].
Qed.
End Rules.
  Definition YbP:=(mlstring*(list rng*N))%type.
Fixpoint Ybp(R:list YbP)f(args:list rng):option N:=match R with[]=>None|(g,(pats,n))::r=>if andb(Yd0 f g) (Qfb.fits args pats)then Some n else Ybp r f args end.
Definition rated(R:list YbP)f:bool:=List.existsb(fun a=>Yd0 f(fst a))R.
Fixpoint special(R:list YbP) (p:prog 64):bool:=match p with|Seq a b=>orb(YKW a) (orb(special R a) (special R b)) |If _ a b=>orb(special R a) (special R b) |Dec _ _ _ b|While _ b=>special R b|DecCall _ _ f _ b=>orb(rated R f) (special R b) |panLang.Call kind f _=>orb(rated R f) (match kind with Some(_,Some(_,(_,h)))=>special R h|_=>false end) |_=>false end.
Definition stay(p:prog 64) (l:renv):renv:=List.filter(fun a=>framed(fst a)p)l.
  Fixpoint gone(l:renv) (p:prog 64):bool:=match p with|panLang.Return _|Raise _ _=>true|Seq a b=>orb(gone l a) (gone(stay a l)b) |If e a b=>let g:=flat(range l e)in if snd g=?0 then gone l b else if 1<=?fst g then gone l a else andb(gone l a) (gone l b) |_=>false end.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable R:list YbP.
Definition Yyb(l:renv)p:option N:=if floor_ok p then option_map rc(cost T X 40 p l)else None.
Fixpoint walk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>if special R p then match p with|Seq a b=>if YKW a then plus(Some 1) (plus(Yyb l a) (option_map(fun n=>n-C) (walk fuel(stay a l)b)))else plus(Some 1) (plus(walk fuel l a) (if gone l a then Some 0 else walk fuel(stay a l)b)) |If e a b=>let g:=flat(range l e)in plus(Some(YE p)) (if snd g=?0 then walk fuel(refine e false l)b else if 1<=?fst g then walk fuel(refine e true l)a else match walk fuel(refine e true l)a,walk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end) |Dec x _ e q=>plus(Some(YE p)) (walk fuel(setr x(range l e)l)q) |DecCall x sh f args q=>plus(Some(YE p)) (plus(match Ybp R f(List.map(range l)args)with Some n=>Some n|None=>if floor_ok(DecCall x sh f args panLang.Skip)then option_map fst(T f(List.map(range l)args))else None end) (walk fuel(rdrop x l)q)) |panLang.Call kind f args=>if Yg5 p then plus(Some(YE p)) (plus(Ybp R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>walk fuel[]h|_=>Some 0 end))else None|_=>None end else Yyb l p end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YvT root start f args out.
Hypothesis Xs:YBe root start X.
Definition Ycf(a:YbP):Prop:=forall ps body sh,FLOOKUP Yi(fst a)=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,reached root start body s ->mapped s ->has_heap s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged(fst(snd a))vs ->Yd8 C s body(snd(snd a)).
Hypothesis Rs:List.Forall Ycf R.
Lemma YkVZ f es n vs body ls sh(s:state 64 F)l:Ybp R f(List.map(range l)es)=Some n ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->knows s l ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->Yd8 C(set_locals ls(dec_clock s))body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as[|[g[pats k]]r Hd Hr IH];cbn[Ybp]in Q;[discriminate Q|].
destruct(Ydr f g)as[->|Df];cbn[andb]in Q;[|exact(IH Hr Q)].
destruct(Qfb.fits _ pats)eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D(set_locals _(dec_clock s))vs Rb M H eq_refl Shp(fits_sound _ _ _ Ft A)).
Qed.
Lemma YNG l p n(s:state 64 F):Yyb l p=Some n ->reached root start p s ->mapped s ->knows s l ->Qb4.Ybr s p n/\floor_ok p=true.
Proof.
intros Q Re M K;unfold Yyb in Q;destruct(floor_ok p)eqn:Fl;[|discriminate Q];destruct(cost _ _ _ _ _)as[o|]eqn:B;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
split;[|reflexivity];intros r t k E Nt W;exact(proj1(YkVA root start T X 40%nat Ts Xs p s l o Re M K B r t k E Nt W)).
Qed.
Lemma YkVa p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(stay p l).
Proof.
intros K E x a u A V;unfold stay in A;rewrite(filter_get(fun x=>framed x p))in A;destruct(framed x p)eqn:Fr;[|discriminate A].
rewrite(Ybf _ _ Fr s t None E ltac:(cbn;auto))in V;exact(K x a u A V).
Qed.
Lemma YkVb p:forall l(s u:state 64 F),gone l p=true ->knows s l ->evaluate(p,s)=(None,u) ->False.
Proof.
induction p as[|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |kind f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros l s u G K E;try discriminate G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;cbn[gone]in G.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]z]eqn:A;[discriminate E|].
apply orb_true_iff in G as[G|G];[exact(IHp1 _ _ _ G K A)|exact(IHp2 _ _ _ G(YkVa p1 l s z K A)E)].
- destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;cbv zeta in G.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IHp2 _ _ _ G K E)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|apply andb_true_iff in G as[_ G];exact(IHp2 _ _ _ G K E)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IHp1 _ _ _ G K E)|apply andb_true_iff in G as[G _];exact(IHp1 _ _ _ G K E)].
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Theorem walk_ok fuel:forall p l n(s:state 64 F),walk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yd8 C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[walk]in Q].
destruct(special R p)eqn:Sp;[|destruct(YNG l p n s Q Re M K)as[B Fl];exact(Yz8 C s p n Fl M H B)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(YKW p1)eqn:Cp;apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
+destruct(walk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
destruct(YNG l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply at_copy;[exact M|exact H|exact Fl|exact B|intros u E;exact(YkVU s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(YkVa p1 l s u K E)).
+apply at_seq;[exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkVb p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(YkVa p1 l s u K E)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply at_if;[exact M|exact H|intros w V].
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(walk fuel _ p1)as[a|];[|discriminate Q];destruct(walk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
intros r t k E Nt W;destruct(IH _ _ _ _ Qb Edge M H Kr r t k E Nt W)as[U V0];split;[lia|exact V0].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(walk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(walk fuel _ p2)as[b|];[|discriminate Q];injection Q as<-.
intros r t k E Nt W;destruct(IH _ _ _ _ Qa Edge M H Kr r t k E Nt W)as[U V0];split;[lia|exact V0].
- lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
apply at_call;[exact M|exact H| |exact Pure|].
+intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(YkVZ _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+intros dst tag key hd en ->Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
assert(Cont:forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yd8 C en p b).
{ intros en Step Me He Oth;refine(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He _);intros z c u A V;rewrite rassoc_drop in A;destruct(Ydr y z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V). }
destruct(Ybp R _ _)as[a0|]eqn:Rt.
+injection Qa as<-;apply YkVX;[exact M|exact H| |exact Cont].
intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(YkVZ _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+destruct(floor_ok _)eqn:Fl;[|discriminate Qa];destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
apply YkVY;[exact M|exact H| |exact Fl|exact Cont].
intros body ls rt En r t k E Nt W;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(proj1(YGj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
Qed.
  Definition YkVc fuel(a:mlstring*list rng):list YbP:=match FLOOKUP Yi(fst a)with None=>R|Some(ps,(p,_))=>match walk fuel(List.combine(List.map fst ps) (snd a))p with None=>R|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma YkVd fuel a:List.Forall Ycf(YkVc fuel a).
Proof.
unfold YkVc;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(walk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in*;rewrite D in D';injection D' as<- <- <-.
refine(walk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
End QiX.
Module QdJM.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7.
Import Qpp QdIj IRBackCapDecoderItems QdIl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition item_split:spec:=fun vs w kx kr=>(forall k,k<=item_cost ->kx k) /\ forall a b c d w' k,k<=item_cost ->(a=n2w 1 \/k<=1500) ->kr(panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d])w' k.
Lemma item_decl:Yk4(strlit "rlp_item") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item)quad.
Proof. look_up. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfl,priced].
Theorem item_split_ok F:@spec_ok F(strlit "rlp_item")item_split.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[apply Hx;unfold item_cost,count_steps,count_base in*;lia].
all:try solve[apply Hr;[unfold item_cost,count_steps,count_base in*;lia|first[left;reflexivity|right;lia]]].
all:tests;numbers;lia.
Qed.
Local Transparent Yi guestAst.
Lemma fixed_item_decl:Yk4(strlit "tx_fixed_bytes") [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One.
Proof. look_up. Qed.
Lemma scalar_item_decl:Yk4(strlit "tx_scalar_item") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma list_item_decl:Yk4(strlit "tx_list_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma scalar_word_decl:Yk4(strlit "tx_scalar_word") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One.
Proof. look_up. Qed.
Lemma scalar_wide_decl:Yk4(strlit "tx_scalar_u256") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
  Definition slot_read(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word arr)::panSem.Val(Word i)::_=>ordinaryDomain(arr+i*n2w 16)%w/\ordinaryDomain(arr+(i*n2w 16+n2w 8))%w|_=>False end.
Definition field(dear cheap:N) (P:panSem.v 64 ->Prop):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\ forall v w' k,k<=cheap ->slot_read vs ->P v ->kr v w' k.
Definition field_cost:N:=item_cost+20000.
Definition item_specs:specs:=[(strlit "rlp_item",item_split)].
Lemma item_specs_ok F:@specs_ok F item_specs.
Proof. apply specs_cons;[apply item_split_ok|apply specs_nil]. Qed.
Ltac field_pay Hx Hr:=unfold after,field_cost in*;first[apply Hx;lia|apply Hr;[lia|first[assumption|split;assumption]|first[exact I|idtac]]].
Ltac iwalk:=repeat first[progress lwalk|progress unfold item_split,field].
Lemma kind_cheap(a:word 64)k:(a=n2w 1 \/k<=1500) ->(if word_cmp NotEqual a(n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->k<=1500.
Proof. intros[->|L]H;[vm_compute in H;discriminate H|exact L]. Qed.
Ltac kinds:=repeat match goal with H:?a=n2w 1 \/_,G:(if word_cmp NotEqual ?a(n2w 0)then _ else _)=n2w 0|- _=>pose proof(kind_cheap _ _ H G);clear H end.
Theorem fixed_item_ok F:@spec_ok F(strlit "tx_fixed_bytes") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)fixed_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_fixed_bytes,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem list_item_ok F:@spec_ok F(strlit "tx_list_item") (field field_cost field_cost(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)list_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_list_item,item_specs;cbn[Yh body].
iwalk;field_pay Hx Hr.
Qed.
Definition scalar_field(dear cheap:N):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\ forall p n w' k,k<=cheap ->slot_read vs ->kr(panSem.RStruct[ValWord p;ValWord n])w' k.
Theorem scalar_item_ok F:@spec_ok F(strlit "tx_scalar_item") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_item,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "tx_scalar_item",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YVu(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply Yhx1|apply specs_nil]]. Qed.
Theorem scalar_wide_ok F:@spec_ok F(strlit "tx_scalar_u256") (field field_cost 12000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_wide_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YzL in H;cbn[word_cmp]in H;rewrite YpC in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YVu]in*;field_pay Hx Hr.
Qed.
Theorem scalar_word_ok F:@spec_ok F(strlit "tx_scalar_word") (field field_cost 5000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_word_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field];try solve[field_pay Hx Hr].
match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YzL in H;cbn[word_cmp]in H;rewrite YpC in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(m:=w2n n)in*;clearbody m;rename H into M8 end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(up_with l(strlit "j") (strlit "v")m 60 4000))end.
{ exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx;unfold after,field_cost in*;lia|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[field_pay Hx Hr].
exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
- lwalk;field_pay Hx Hr.
Qed.
End QdJM.
Module QdJN.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7 QdJ9.
Import Qpp QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma slices_decl:Yk4(strlit "rlp_list_to_slices") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_to_slices) (Comb[One;One]).
Proof. look_up. Qed.
Lemma hashes_decl:Yk4(strlit "decode_blob_hashes") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_blob_hashes) (Comb[One;One]).
Proof. look_up. Qed.
Lemma access_decl:Yk4(strlit "decode_access_list") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_access_list) (Comb[One;One]).
Proof. look_up. Qed.
Lemma authorizations_decl:Yk4(strlit "decode_authorizations") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_authorizations) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition walk_state(E:env)x p c a0(l:env) (_:world) (a:N):Prop:=exists i,inside p(16*i) /\l=upd x(ValWord(n2w i))E/\a<=a0+c*i.
Definition slots_most:N:=1944059872.
Lemma few_slots p i:inside p(16*i) ->i+1<slots_most.
Proof. intro In;pose proof(Y5M _ _ In)as Top;unfold Yhd,slots_most in*;lia. Qed.
Lemma pair_words(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b,v=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct v as[?|vs|? ?];try discriminate;cbn[shape_of];intro H;injection H as H.
destruct vs as[|a[|b[|? ?]]];try discriminate H;injection H as A B.
destruct a as[[a]|?|? ?];try discriminate A;destruct b as[[b]|?|? ?];try discriminate B;do 2 eexists;reflexivity.
Qed.
Ltac pairs:=match goal with H:shape_of ?v=Comb[One;One] |- _=>let E:=fresh "E" in destruct(pair_words v H)as(? & ? &E);first[is_var v;subst v|injection E as E;subst];clear H;cbv iota beta end.
Definition copy_most:N:=Eval vm_compute in copy_price[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 32)].
Ltac short_copy:=match goal with H:_<=copy_price ?v|- _=>closed_last v;change(copy_price v)with copy_most in H end.
Definition list_specs:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_list_to_slices",Yfl slices_cost);(strlit "alloc",Yfl 84);(strlit "memcpy",guarded fits copy_price YkQj); (strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_list_item",field field_cost field_cost(fun _=>True)); (strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
apply specs_cons;[apply item_split_ok|].
apply specs_cons;[exact(Yu8 F _ _ _ _ _ slices_decl(slices_price F))|].
apply specs_cons;[apply(QBG.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YkQm|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply list_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]]].
Qed.
Ltac mwalk:=repeat first[pairs|progress iwalk|open_guard|settle|short_copy].
Ltac take Hx:=apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx|reduce;split;intro G].
Ltac walk_array name i c:=match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(name,panSem.RStruct[panSem.Val(Word ?x);_])]=>apply(Ye1(walk_state E i x c a));[exists 0;split;[left;reflexivity|split;[reflexivity|lia]]|]end end.
Ltac next_element In i:=exists(i+1);split;[first[match goal with S:slot_read(panSem.Val(Word ?x)::panSem.Val(Word(n2w i))::_) |- inside ?x _=>exact(next_slice x i In(proj1 S) (proj2 S))end|match goal with A:ordinaryDomain(?x+n2w i*n2w 16)%w,B:ordinaryDomain(?x+(n2w i*n2w 16+n2w 8))%w|- inside ?x _=>exact(next_slice x i In A B)end] |split;[rewrite(plus_one i);reflexivity|]].
Local Opaque item_cost slices_cost.
Definition hash_step:N:=2600+copy_most.
Definition hashes_price:N:=slices_cost+field_cost+3000+hash_step*slots_most.
Theorem hashes_work F:@Yb9 F YE(Yh guestFn_decode_blob_hashes)hashes_price.
Proof.
refine(YqE F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=hashes_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=hashes_price).
assert(Hx:forall k,k<=hashes_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=hashes_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=hashes_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_blob_hashes,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,hashes_price in*;lia).
walk_array(strlit "lst") (strlit "i")hash_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+hash_step<=slices_cost+1000+hash_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,hashes_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,hashes_price,hash_step in*;lia).
all:try(apply Hr;unfold after,hashes_price,hash_step in*;lia).
next_element In i;unfold after,hash_step in*;lia.
Qed.
Definition record_step:N:=item_cost+2*slices_cost+2*field_cost+10000+hash_step*slots_most.
Definition records_price:N:=slices_cost+3000+record_step*slots_most.
Theorem records_work F:@Yb9 F YE(Yh guestFn_decode_access_list)records_price.
Proof.
refine(YqE F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=records_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=records_price).
assert(Hx:forall k,k<=records_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=records_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=records_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_access_list,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,records_price in*;lia).
walk_array(strlit "lst") (strlit "i")record_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+record_step<=slices_cost+1000+record_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,records_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,field_cost in*;lia).
all:try(apply Hr;unfold after,records_price,record_step in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=b+item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l u' e(j&In' & -> &Pay');clear G;pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=b+item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,records_price,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,hash_step in*;lia).
1:{ next_element In' j;unfold after,hash_step in*;lia. }
next_element In i;unfold after,record_step,hash_step in*;lia.
Qed.
Definition grant_step:N:=item_cost+slices_cost+field_cost+60000.
Definition grants_price:N:=slices_cost+3000+grant_step*slots_most.
Theorem grants_work F:@Yb9 F YE(Yh guestFn_decode_authorizations)grants_price.
Proof.
refine(YqE F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grants_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=grants_price).
assert(Hx:forall k,k<=grants_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=grants_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grants_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_authorizations,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,grants_price in*;lia).
walk_array(strlit "lst") (strlit "i")grant_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+grant_step<=slices_cost+1000+grant_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,grants_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,grants_price,grant_step,field_cost in*;lia).
all:try(apply Hr;unfold after,grants_price,grant_step in*;lia).
all:next_element In i;unfold after,grant_step in*;lia.
Qed.
End QdJN.
Module QdJO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qai Qci QJ QN QG QaXI Qak Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YkVe {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start Yaf u ->YZ u.
Proof.
intros M B Standalone Pairs Time Site.
refine(Yli Ycp2 start u Yaf lower tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdJO.
Module QdJP.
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
Import QN QT QU Qax QQ QaP Qad Qae QJ QY QG Qbk Qce QaT QQq QaD Qam QxW Qdi QlZ Qa0 QkC Qcv QbY Qak Qoy Qac QaN Qci Qar QdJO QaEx Qh5 Qaz Qap Qab QhT Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
  Definition heap_at {F}(s:state 64 F)(h:word 64):=Yn s h/\aligned 3 h/\sourceBase<=w2n h<=w2n Yy.
Definition Yau stride half:=88+(2*half+1)*(stride+40).
Lemma YkVf {F}(s t:state 64 F)h:globals s=globals t ->heap_at s h ->heap_at t h.
Proof. intros E(H&R);split;[unfold Yn in*;rewrite<-E;exact H|exact R]. Qed.
Theorem YkVg {F}(s t:state 64 F)tab size stride half ret:mapped s ->heap_at s tab ->Ybno size stride half=true ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w(2*half)) ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->exists stop,heap_at t stop/\w2n tab+Yau stride half<=w2n stop.
Proof.
intros M(Hp&Al&Low&Hi)Ok Key Cap Run.
destruct(Y4F s t tab size stride half ret M Hp Low Hi Al Ok Key Cap Run)as(_&stop&Ptr&A&B&Empty).
apply bool_decide_spec in Ok as(Min&Fit&Str&W&Size).
assert(Raw:w2n(n2w(2*half):word 64)=2*half)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YaaI s t tab _ _ ret(proj1 M)Hp Hi Key Cap ltac:(rewrite Raw;lia)Run)as(_&nodes&order&_&_&_&_&_&_&_&_&Capacity&_).
rewrite Raw,N.max_r in Capacity by lia.
destruct Empty as(ks&ns&ord&h& ((R1&R2&R3) &K1&K2&_) &Header&_&_&_&_&_&End&_).
destruct(Header 80(n2w(2*h))ltac:(tauto))as(_&Cell).
rewrite Cell in Capacity;apply(f_equal(fun v=>match v with panSem.Word w=>w2n w end))in Capacity;cbv beta iota in Capacity.
pose proof(w2n_lt stop)as Bs;rewrite Raw,w2n_n2w,N.mod_small in Capacity by lia.
exists stop;split;[split;[exact Ptr|split;[exact A|lia]]|].
unfold Yau;assert(h=half)by lia;subst h;lia.
Qed.
Definition grows {F} n(p:prog 64):=forall(s t:state 64 F)h ret,mapped s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists h',heap_at t h' /\w2n h+n<=w2n h'.
Lemma YkVh:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkVi {F} n name row q:@grows F n q ->@grows F n(Seq(Ybnr name row)q).
Proof.
intros IH s t h ret M H Run;destruct(YcV _ _ _ _ _ _ Run)as(u&Write&Tail).
pose proof(proj2(Ybm _ _ _ _ Write))as G.
exact(IH u t h ret(YI _ _ _ _ Write M) (YkVf s u h(eq_sym G)H)Tail).
Qed.
Lemma YkVj {F} n name row q:Ybno(record_key_size row)(record_stride row)(record_half row)=true -> @grows F n q ->@grows F(Yau(record_stride row)(record_half row)+n)(Ybnw name row q).
Proof.
intros Ok IH s t h ret M H Run;unfold Ybnw in Run.
destruct(YaE(Ybnp(record_key_size row)(record_half row))_ _ _ _ eq_refl Run)as(mid&New&Tail).
destruct(Ydi s mid(Some(strlit "t"))_ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &E&Frame&Loc).
cbn[YHS extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVh in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st)in E end.
destruct(YkVg en fin h _ _ _ v M H Ok eq_refl eq_refl E)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkVf fin mid h1);[|exact H1].
change(globals(Yj fin)=globals(Yj mid));rewrite Frame;reflexivity. }
destruct(YkVi n name row q IH mid t h1 ret(YI _ _ _ _ New M)Hm Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Lemma YkVk {F} n name row q:Ybno(record_key_size row)(record_stride row)(record_half row)=true -> @grows F n q ->@grows F(Yau(record_stride row)(record_half row)+n)(Ybo2 name row q).
Proof.
intros Ok IH s t h ret M H Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&p&ls&sh&v&fin&last&A&L&New&Tail& ->).
cbn[YHS extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVh in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkVg en fin h _ _ _ v M H Ok eq_refl eq_refl New)as(h1&H1&G1).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in Tail end.
destruct(YkVi n name row q IH pre last h1 ret(YI _ _ _ _ New M)H1 Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Lemma YkVl {F}:@grows F 0 YcEy.
Proof.
intros s t h ret M H Run;exists h;split;[|lia].
destruct(YaE(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))_ s t ret eq_refl Run)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-.
destruct H as(P&R);split;[|exact R].
change(FLOOKUP((globals s)|+(strlit "journal_n",ValWord(n2w 0)))(strlit "heap_ptr")=Some(ValWord h));rewrite FLOOKUP_UPDATE;exact P.
Qed.
Theorem YkVm {F}:@grows F 21928 YcEz.
Proof.
change 21928 with(Yau 24 32+(Yau 24 32+(Yau 56 32+(Yau 24 8+(Yau 56 8+(Yau 32 8+(Yau 24 8+(Yau 56 8+0)))))))).
unfold YcEz,tx_rows;cbn[fold_right].
apply(YkVk _(strlit "ts")(Build_record_table 8 20 24 32));[vm_compute;reflexivity|].
apply(YkVj _(strlit "ts")(Build_record_table 16 20 24 32));[vm_compute;reflexivity|].
apply(YkVj _(strlit "ts")(Build_record_table 24 52 56 32));[vm_compute;reflexivity|].
apply(YkVj _(strlit "ts")(Build_record_table 32 20 24 8));[vm_compute;reflexivity|].
apply(YkVj _(strlit "ts")(Build_record_table 40 52 56 8));[vm_compute;reflexivity|].
apply(YkVj _(strlit "ts")(Build_record_table 48 32 32 8));[vm_compute;reflexivity|].
apply(YkVj _(strlit "ts")(Build_record_table 56 20 24 8));[vm_compute;reflexivity|].
apply(YkVj _(strlit "ts")(Build_record_table 64 52 56 8));[vm_compute;reflexivity|].
apply YkVl.
Qed.
  Definition YkVn(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Theorem YkVo {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YdI u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yli YkVn start u YdI lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma YkVp:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)).
Proof. vm_compute;reflexivity. Qed.
Definition row_bytes:=22000.
Theorem YkVq {F}(s t:state 64 F)h fp sp ret:mapped s ->YaI s h fp sp ->YbA h fp sp ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->exists h',heap_at t h' /\w2n h+row_bytes<=w2n h'.
Proof.
intros M Ptr O E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[panLang.Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDo,s)=(Some(panSem.Return ret),t))in E.
destruct(YaE first YbDo s t ret eq_refl E)as(u&Allocate&Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as<-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(YAC _ _ _ _(dec_clock s)z h fp sp v(proj1 M)Ptr O L Call)as(-> &Room&Q&Ok&Mem).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
assert(Pb:YaI bound(Yab h(n2w 72))fp sp)by(apply(YbDn(set_locals(locals s)z)ts_key(ValWord h));[discriminate|discriminate|discriminate|exact Q]).
change(w2n(n2w 72:word 64))with 72 in Room.
rewrite tx_initializer_shape in Finish.
destruct(YcV _ _ _ _ _ _ Finish)as(mid&Store&Tail).
destruct(Ybm _ _ _ _ Store)as(_&G).
destruct Pb as(Heap&_);destruct Ok as(Low&Limit&_&_&_&A&_).
assert(Hm:heap_at mid(Yab h(n2w 72))).
{ split;[unfold Yn;rewrite G;exact Heap|split;[exact A|split;[exact Low|exact Limit]]]. }
destruct(YkVm mid t _ ret(YI _ _ _ _ Store Mb)Hm Tail)as(h' &H' &Grow).
exists h';split;[exact H'|unfold row_bytes;lia].
Qed.
Theorem body_grows {F}(s t:state 64 F)h fp sp ret:mapped s ->YaI s h fp sp ->YbA h fp sp ->evaluate(Yaf,s)=(Some(panSem.Return ret),t) ->exists h',Yn t h' /\w2n h+row_bytes<=w2n h'<=w2n Yy.
Proof.
intros M Ptr O E.
change(evaluate(Seq Qc4.fresh_tx_call(Ydn false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE Qc4.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Ydi s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVp in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YkVq en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkVf fin mid h1);[|exact H1].
change(globals(Yj fin)=globals(Yj mid));rewrite Frame;reflexivity. }
destruct(Yh2(Ydn false)mid t(w2n h1)ret(proj1(YI _ _ _ _ New M))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h1(conj(proj1 Hm)(conj(N.le_refl _)(proj2(proj2(proj2 Hm))))))Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Definition YSN {F}(s:state 64 F):N:=match FLOOKUP(globals s)(strlit "heap_ptr")with Some(Val(panSem.Word h))=>w2n h|_=>0 end.
Lemma YkVr {F}(s:state 64 F)h:Yn s h ->YSN s=w2n h.
Proof. unfold Yn,YSN;intros ->;reflexivity. Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YdI st ->evaluate(YdI,st)=(None,u) ->sourceBase<=YSN st/\YSN st+row_bytes<=YSN u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVo start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp& (Ph&_) & (Low&High&_)).
change(Yn st h)in Ph.
destruct(YaC YE YdI st)as(k&W).
destruct(YaiE st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
destruct(Yh2(Yh guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1&H1&Grow1).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkVe start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows entry z h1 fp2 sp2 rv(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVr _ _ Ph),(YkVr _ _ Hu);split;[exact Low|lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YSN s))/row_bytes.
Definition heap_rows:=11439.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/22000);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YSN s ->YSN s+row_bytes<=YSN u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YSN u)1 22000)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End QdJP.
Module QdJQ.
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
Import QN QT QQ QJ Qf4 Qak Qe4 QiD Qfy Qgf QkA QVt.
Open Scope N_scope.
Import QN QT QQ QJ Qf4 Qak Qe4 QiD Qfy QkA QVt QfP QdIu QUP QdJ4 QdJ5 Qgf.
Open Scope N_scope.
Import QbY QkH QdJ4 QQ QdJ6 QdJC Qi2 Qba Qbt Qap QbQ Qev QkA Qm7 FrameIterationWork.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition full_lookup f:=match listed(YkSI++YkSG)f with Some n=>Some n|None=>YRH f end.
Definition YkVs m f:=if bool_decide(f=strlit "process_message_call")then Some m else if bool_decide(f=strlit "incorporate_tx_into_block")then Some YkQX else full_lookup f.
Definition YkVt m:=YasY(YkVs m)2 Yaf.
Definition Yb4W t:=YmK(fun f=>if bool_decide(f=strlit "process_transaction")then Some t else full_lookup f)1 YdI.
Definition loop_price b:=(4+b)*(1+YaiJ).
Lemma transaction_decl:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yaf,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma priced_loop {F} root(start:state 64 F)b:YbY root start YdI b ->YbY root start Yet(4+loop_price b).
Proof.
intros Price s r t k At M E Good Work.
assert(B:k<=4+(4+b)*(1+YaiH s)).
{ eapply(Yn7 YE tx_guard YdI(fun st j=>mapped st/\reached root start Yet st/\j=1+YaiH st)b); [|exact(conj M(conj At eq_refl))|exact E|exact Good|exact Work].
intros st j w res u(Map&Visit& ->)G Nz Tick Step NT.
assert(Row:reached root start YdI(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
split;[intros h;exact(Price _ _ _ h Row Map Step NT)|].
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YE4 YdI eq_refl _ _ Step).
- exists(1+YaiH u);split;[pose proof(YaiI st u(proj2 Map)Step);lia|].
split;[exact(YI _ _ _ _ Step Map)|split;[|reflexivity]].
eapply reached_child;[exact Visit|eapply while_next_run;[exact G|exact Nz|lia|exact Step|auto]]. }
unfold loop_price;pose proof(YaiK s);nia.
Qed.
Section Full.
Local Opaque YkQX Ytn Yin Yaf YdI YRH YmK YasY YkSI YkSG listed.
Lemma full_env {F} root(start:state 64 F):Yh1 root start YRH ->Yh1 root start full_lookup.
Proof.
intros E f ps p sh n D Q;unfold full_lookup in Q;destruct(listed _ f)as[m|]eqn:L;[injection Q as<-|exact(E _ _ _ _ _ D Q)].
exact(Ydz root start _ _(YF8 f ps p sh m D L)).
Qed.
End Full.
  Record round_values(row:N):={round_message:N;round_system:N;round_checked:N;round_requests:N;round_transaction:N;round_iteration:N;round_message_is:YaN(Ybr6(Yhy9 row YEc))(strlit "process_message_call")=Some round_message;round_system_is:YkQZ round_message=Some round_system;round_checked_is:checked_quote round_system=Some round_checked;round_requests_is:YkQ7 round_checked=Some round_requests;round_transaction_is:YkVt round_message=Some round_transaction;round_iteration_is:Yb4W round_transaction=Some round_iteration}.
End QdJQ.
Module QdJR.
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
Import QN QT QJ Qf4 Qak Qe4 QiD Qfy Qgf QVt.
Open Scope N_scope.
Import QN QT QJ Qf4 Qak Qe4 QiD Qfy QVt QfP QdIu QUP QdJ4 QdJ5 Qgf.
Open Scope N_scope.
Import QbY QdJ4 QdJ6 QdJC Qi2 FrameIterationWork.
Import QdJQ.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Full.
Local Opaque YkQX Ytn Yin Yaf YdI YRH YmK YasY YkSI YkSG listed.
End Full.
  End QdJR.
Module QfH.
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
Import QN QT QQ QaP QJ QG QaT Qaw QkC QbY Qb7 QcE QaEx Qh5 Qaz Qap Qab Qai QkH.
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
Import QN QT QG QQ QJ Qaw QcE Qb7 Qai Qe4 QiD Qfy QcK QcL Qgf QVt.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw QcE Qb7 Qai Qe4 QiD Qfy QcK QcL QVt QfP Qxf QdJ4 QdJ5 Qdk Qgf QaR QbZ QdJP Qc6 QcM.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition YkVu C b:=heap_loop_price b+C*2952790018.
Lemma room_cap {F} (s:state 64 F):room s<=2952790018.
Proof. unfold room;pose proof(Qew.Yb6v(globals s));lia. Qed.
Theorem YkVv {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yby C QG.entry_call start YdI b ->YbY QG.entry_call start Yet(4+YkVu C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start YdI u ->has_heap u).
{ intros u Ru;destruct(YkVo start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yan tx_guard s)eqn:En.
2:{ change Yet with(While tx_guard YdI)in Work;rewrite YaS in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Hs:has_heap s).
{ unfold Yan in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
refine(Body(dec_clock s) (reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck))).
intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
destruct(paid_rounds C QG.entry_call start tx_guard YdI(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdI(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YE4 YdI eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YE(While tx_guard YdI))with 4 in X.
pose proof(heap_rank_cap s);pose proof(room_cap s).
unfold YkVu,heap_loop_price;nia.
Qed.
  Definition Yx9 C p b:=covered_starts(fun _ _ s0 k=>Yby C QG.entry_call(set_clock k s0)p b).
Theorem YkVw C b:Yx9 C YdI b ->phase_ok Transactions(YkVu C b).
Proof.
intros Price;refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
exact(YkVv(set_clock k s0)C b M B U P Row).
Qed.
  Definition Ycq {F} C root(start:state 64 F) (rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Yby C root start body n.
Definition Ybp(l:list(mlstring*N))f:option N:=match List.find(fun a=>bool_decide(fst a=f))l with Some a=>Some(snd a)|None=>None end.
Definition paid_quote(c:mlstring ->option N)l p:=rate_quote(YmK c 2)c(Ybp l)400%nat p.
Fixpoint paid_table(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yi f with Some(_,(p,_))=>match paid_quote c l p with Some n=>paid_table c((f,n)::l)fs|None=>None end|None=>None end end.
Lemma YzF {F} C root(start:state 64 F)l f n:Ycq C root start(Ybp l) -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yby C root start body n) ->Ycq C root start(Ybp((f,n)::l)).
Proof.
intros E P g ps body rt m D Q;unfold Ybp in Q;cbn[List.find fst]in Q;destruct(bool_decide(f=g))eqn:Eq;[|exact(E g ps body rt m D Q)].
apply bool_decide_spec in Eq;subst g;injection Q as<-;exact(P ps body rt D).
Qed.
Local Opaque rate_quote YmK Ybp.
Lemma paid_quote_ok {F} C root(start:state 64 F)c l p n:Yh1 root start c ->Ycq C root start(Ybp l) ->paid_quote c l p=Some n ->Yby C root start p n.
Proof. intros E R Q;unfold paid_quote in Q;exact(YkVQ C(YmK c 2)c(Ybp l)root start(fun q m W=>YUB _ _ _ 2 E q m W)E R 400%nat p n Q). Qed.
Theorem YkVx {F} C root(start:state 64 F)c names:Yh1 root start c ->forall l m,Ycq C root start(Ybp l) ->paid_table c l names=Some m ->Ycq C root start(Ybp m).
Proof.
intros E;induction names as[|f fs IH];intros l m R Q;cbn[paid_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(paid_quote c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ m _ Q);refine(YzF C root start l f n R _).
intros ps0 body rt D0;rewrite D in D0;injection D0 as _<- _;exact(paid_quote_ok C root start c l p n E R W).
Qed.
End QfH.
Module QxI.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV QbQ.
Import FrameIterationWork Qa4 Qqm Qbt Qbf Qap QbR.
Import Qva Qa50.
Import QdY Qfb Qa5U Qa2j Qbt QFh.
Open Scope N_scope.
  Definition YkVy:list mlstring:=List.map strlit["trie_lookup";"htab_set";"htab_find_leaf";"rlp_item_header";"rlp_item";"rlp_list_count";"rlp_item_total_unchecked";"rlp_list_to_slices";"memeq";"u256_div";"u256_divmod";"taylor_exponential";"op_div";"u256_sdiv";"op_sdiv";"u256_mod";"op_mod";"u256_smod";"op_smod";"u256_addmod";"op_addmod";"u256_mulmod";"op_mulmod";"htab_has";"is_warm_address";"access_gas_cost";"warm_address";"warm_after_charge";"htab_get";"record_pre_state_read";"ws_account_leaf";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_decode_fully";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"op_balance";"nodedb_lookup";"ws_get_code";"get_code";"ext_code_of";"op_extcodesize";"op_extcodecopy";"op_extcodehash";"op_selfbalance";"calculate_blob_gas_price";"op_blobbasefee";"is_warm_storage_key";"warm_storage_key";"stor_lookup";"ws_storage_root_of";"_decode_step";"_resolve_step";"jset";"set_storage";"get_transient_storage";"op_tload";"htab_del";"jdel";"set_transient_storage";"op_tstore";"is_account_alive";"ws_account_has_storage";"account_has_storage";"account_deployable";"set_account";"destroy_storage";"destroy_account";"modify_state_commit";"increment_nonce";"mark_account_created";"move_ether";"fn_mul";"calculate_delegation_cost";"op_selfdestruct";"set_code";"create_finish";"htab_union_into";"incorporate_child_on_success";"frame_epilogue"].
Definition YkVz(m:YoJ) (f:mlstring):YoJ:=match YaN YkTi f with Some n=>m|+ (f,n)|None=>m end.
Definition YkW0:YoJ:=List.fold_left YkVz YkVy YK1.
Definition YkW1(L:list(mlstring*N)):YoJ:=List.fold_right(fun a m=>m|+a)YkW0 L.
Definition start_quote L:option N:=match Ydp(YaN(YkW1 L)) (Yh guestFn_run_precompile)with None=>None|Some a=>match Ydp(YaN(YkW1 L|+ (strlit "run_precompile",a))) (Yh guestFn_frame_prologue)with None=>None|Some b=>Ydp(YaN(YkW1 L|+ (strlit "frame_prologue",b))) (Yh guestFn_frame_start)end end.
Definition YPU {F} (a:mlstring*N):Prop:=forall ps p sh,FLOOKUP Yi(fst a)=Some(ps,(p,sh)) ->@Yb9 F YE p(snd a).
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Section Start.
Context {F:Type}.
Local Opaque YK1 YaN YkTi YkVy.
Lemma YwX m f n:@Yds F(YaN m) ->@YPU F(f,n) ->@Yds F(YaN(m|+ (f,n))).
Proof. intros E P;exact(IRBackCapDecoderItems.set_price F m f n E P). Qed.
Lemma YkW2:@Yds F(YaN YkW0).
Proof.
unfold YkW0;generalize YkVy as l;assert(E:@Yds F(YaN YK1))by exact Yas2.
revert E;generalize YK1 as m;intros m E l;revert m E;induction l as[|f r IH];intros m E;[exact E|apply IH].
unfold YkVz;destruct(YaN YkTi f)as[n|]eqn:Q;[|exact E].
refine(YwX _ _ _ E _);intros ps p sh D;exact(YkTm F _ _ _ _ _ D Q).
Qed.
Local Opaque YkW0.
Lemma YkW3 L:List.Forall(@YPU F)L ->@Yds F(YaN(YkW1 L)).
Proof. induction 1 as[|[f n]r P _ IH];[exact YkW2|exact(YwX _ _ _ IH P)]. Qed.
Lemma run_decl:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yh guestFn_run_precompile,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcLo:FLOOKUP Yi(strlit "frame_prologue")=Some([],(Yh guestFn_frame_prologue,One)).
Proof. vm_compute;reflexivity. Qed.
End Start.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque YkTi Yaa9.
End Round.
End QxI.
Module Qzr.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QN QT Qbf QbQ Qpn QdIn Qh0 Qmf QdY Qfb QHI.
Open Scope N_scope.
    Definition YkW4:=Yu5(YaPi FEMPTY) (strlit "trap_with") |+ (strlit "fq12_inv",Qa6B.Yb0Q).
Lemma YkW5 {F}:@Yds F(YaN YkW4).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
refine(YlM _ _ _ _ _ _ _ D YkOW);apply YKD,YaPj.
intros f args p sh n L Q;apply(YaK0 _ _ _ _ _ L);unfold YaN in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
  Definition more_rows m(T:list row) (a:nat*(mlstring*list rng)):=YkUh m(fst a)T(snd a).
Definition YkW6:list(nat*(mlstring*list rng)):=[(400%nat,(strlit "trap_with",[top])); (400%nat,(strlit "udivmod",[top;top])); (400%nat,(strlit "charge_gas",[top])); (400%nat,(strlit "alloc",[top])); (400%nat,(strlit "bn254_init",[])); (400%nat,(strlit "heap_mark",[])); (400%nat,(strlit "bswap64",[top])); (400%nat,(strlit "u256_lt",[top;top])); (400%nat,(strlit "u256_is_zero",[top])); (400%nat,(strlit "u256_sub",[top;top])); (400%nat,(strlit "fq_mul",[top;top])); (400%nat,(strlit "fq_to_mont",[top])); (400%nat,(strlit "u256_add",[top;top])); (400%nat,(strlit "fq_add",[top;top])); (400%nat,(strlit "u256_eq",[top;top])); (400%nat,(strlit "heap_release",[top])); (400%nat,(strlit "fq_sub",[top;top])); (400%nat,(strlit "fq2_mul",[top;top;top])); (400%nat,(strlit "u256_limb",[top;top])); (400%nat,(strlit "fq_neg",[top])); (400%nat,(strlit "fq_inv",[top])); (400%nat,(strlit "fq_from_mont",[top])); (400%nat,(strlit "st_be32",[top;top])); (400%nat,(strlit "st_be64",[top;top])); (400%nat,(strlit "u256_to_be32",[top;top])); (400%nat,(strlit "memcpy",[top;top;(32,32)])); (400%nat,(strlit "memcpy",[top;top;(48,48)])); (400%nat,(strlit "memcpy",[top;top;(64,64)])); (400%nat,(strlit "memcpy",[top;top;(96,96)])); (400%nat,(strlit "memcpy",[top;top;(128,128)])); (400%nat,(strlit "memcpy",[top;top;(144,144)])); (400%nat,(strlit "memcpy",[top;top;(192,192)])); (400%nat,(strlit "memcpy",[top;top;(288,288)])); (400%nat,(strlit "memcpy",[top;top;(384,384)])); (1200%nat,(strlit "memcpy",[top;top;(576,576)])); (1200%nat,(strlit "memcpy",[top;top;(1152,1152)])); (400%nat,(strlit "memzero",[top;(16,16)])); (400%nat,(strlit "memzero",[top;(32,32)])); (400%nat,(strlit "memzero",[top;(64,64)])); (400%nat,(strlit "memzero",[top;(96,96)])); (400%nat,(strlit "memzero",[top;(128,128)])); (400%nat,(strlit "memzero",[top;(192,192)])); (400%nat,(strlit "memzero",[top;(288,288)])); (400%nat,(strlit "memzero",[top;(384,384)])); (1200%nat,(strlit "memzero",[top;(416,416)])); (1200%nat,(strlit "memzero",[top;(576,576)])); (1200%nat,(strlit "memzero",[top;(1152,1152)])); (400%nat,(strlit "is_zero_bytes",[top;(16,16)])); (400%nat,(strlit "is_zero_bytes",[top;(32,32)])); (400%nat,(strlit "is_zero_bytes",[top;(47,47)])); (400%nat,(strlit "is_zero_bytes",[top;(64,64)])); (400%nat,(strlit "is_zero_bytes",[top;(96,96)])); (400%nat,(strlit "is_zero_bytes",[top;(128,128)])); (400%nat,(strlit "is_zero_bytes",[top;(384,384)])); (400%nat,(strlit "memeq",[top;top;(32,32)])); (400%nat,(strlit "memeq",[top;top;(64,64)])); (400%nat,(strlit "memeq",[top;top;(96,96)])); (400%nat,(strlit "memeq",[top;top;(384,384)])); (1200%nat,(strlit "memeq",[top;top;(576,576)])); (400%nat,(strlit "u256_from_be",[top;(32,32)])); (400%nat,(strlit "bit_length64",[top])); (400%nat,(strlit "u256_bit_length",[top])); (400%nat,(strlit "u256_bit",[top;top])); (400%nat,(strlit "memcpy",[top;top;(0,128)])); (400%nat,(strlit "memzero",[top;(0,128)])); (400%nat,(strlit "memcpy",[top;top;(0,96)])); (400%nat,(strlit "memzero",[top;(0,96)])); (400%nat,(strlit "memzero",[top;(12,12)])); (400%nat,(strlit "buffer_read",[top;top;(0,0);(128,128);top])); (400%nat,(strlit "buffer_read",[top;top;(0,0);(96,96);top])); (400%nat,(strlit "max",[(0,256);(0,256)])); (400%nat,(strlit "fq_mul_small",[top;top])); (400%nat,(strlit "fq_mul_small",[top;(0,82)])); (400%nat,(strlit "fq12_reduce",[top])); (400%nat,(strlit "fq12_mul",[top;top;top])); (400%nat,(strlit "fq12_sqr",[top;top])); (400%nat,(strlit "fe_mul",[(1,1);top;top;top])); (400%nat,(strlit "fe_sqr",[(1,1);top;top])); (400%nat,(strlit "fe_add",[(1,1);top;top;top])); (400%nat,(strlit "fe_sub",[(1,1);top;top;top])); (400%nat,(strlit "fe_neg",[(1,1);top;top])); (400%nat,(strlit "fe_mul_small",[(1,1);top;top;top])); (400%nat,(strlit "fe_is_zero",[(1,1);top])); (400%nat,(strlit "fe_eq",[(1,1);top;top])); (400%nat,(strlit "fe_set_zero",[(1,1);top])); (400%nat,(strlit "fe_set_one",[(1,1);top])); (400%nat,(strlit "ecp_set_inf",[(1,1);top])); (400%nat,(strlit "ecp_is_inf",[(1,1);top])); (400%nat,(strlit "ecp_double",[(1,1);top;top])); (400%nat,(strlit "ecp_add",[(1,1);top;top;top])); (400%nat,(strlit "ecp_mul",[(1,1);top;top;top])); (400%nat,(strlit "fe_mul",[(2,2);top;top;top])); (400%nat,(strlit "fe_sqr",[(2,2);top;top])); (400%nat,(strlit "fe_add",[(2,2);top;top;top])); (400%nat,(strlit "fe_sub",[(2,2);top;top;top])); (400%nat,(strlit "fe_neg",[(2,2);top;top])); (400%nat,(strlit "fe_mul_small",[(2,2);top;top;top])); (400%nat,(strlit "fe_is_zero",[(2,2);top])); (400%nat,(strlit "fe_eq",[(2,2);top;top])); (400%nat,(strlit "fe_set_zero",[(2,2);top])); (400%nat,(strlit "fe_set_one",[(2,2);top])); (400%nat,(strlit "ecp_set_inf",[(2,2);top])); (400%nat,(strlit "ecp_is_inf",[(2,2);top])); (400%nat,(strlit "ecp_double",[(2,2);top;top])); (400%nat,(strlit "ecp_add",[(2,2);top;top;top])); (400%nat,(strlit "ecp_mul",[(2,2);top;top;top])); (400%nat,(strlit "fe_mul",[(12,12);top;top;top])); (400%nat,(strlit "fe_sqr",[(12,12);top;top])); (400%nat,(strlit "fe_add",[(12,12);top;top;top])); (400%nat,(strlit "fe_sub",[(12,12);top;top;top])); (400%nat,(strlit "fe_neg",[(12,12);top;top])); (400%nat,(strlit "fe_mul_small",[(12,12);top;top;top])); (400%nat,(strlit "fe_is_zero",[(12,12);top])); (400%nat,(strlit "fe_eq",[(12,12);top;top])); (400%nat,(strlit "fe_set_zero",[(12,12);top])); (400%nat,(strlit "fe_set_one",[(12,12);top])); (400%nat,(strlit "ecp_set_inf",[(12,12);top])); (400%nat,(strlit "ecp_is_inf",[(12,12);top])); (400%nat,(strlit "ecp_double",[(12,12);top;top])); (400%nat,(strlit "ecp_add",[(12,12);top;top;top])); (400%nat,(strlit "ecp_linefunc",[(12,12);top;top;top;top;top])); (400%nat,(strlit "bn254_parse_g1",[top;top])); (400%nat,(strlit "bn254_parse_g2",[top;top])); (400%nat,(strlit "bn254_g1_to_bytes",[top;top])); (400%nat,(strlit "bn254_g1_add",[top;top])); (400%nat,(strlit "bn254_g1_mul",[top;top])); (400%nat,(strlit "fq12_twist",[top;top])); (400%nat,(strlit "fq12_cast",[top;top])); (400%nat,(strlit "fq12_frob",[top;top])); (400%nat,(strlit "bn254_miller_raw",[top;top;top;top])); (3000%nat,(strlit "fq12_pow_words",[top;top;top;(44,44)])); (1%nat,(strlit "bn254_pairing_check",[top;top]))].
Definition YkW7:list row:=Eval vm_compute in List.fold_left(more_rows YkW4)YkW6([]:list row).
  Definition YkW8(a b:rng):=andb(fst a=?fst b) (snd a=?snd b).
Fixpoint list_eqb {A} (e:A ->A ->bool) (l m:list A):bool:=match l,m with[],[]=>true|a::r,b::q=>if e a b then list_eqb e r q else false|_,_=>false end.
Definition YkW9(a b:row):=if Yd0(fst a) (fst b)then if list_eqb YkW8(fst(snd a)) (fst(snd b))then if fst(snd(snd a))=?fst(snd(snd b))then YkW8(snd(snd(snd a))) (snd(snd(snd b)))else false else false else false.
Lemma YkWA a b:YkW8 a b=true ->a=b.
Proof. destruct a,b;unfold YkW8;cbn[fst snd];intro H;apply andb_true_iff in H as[H0 H1];apply N.eqb_eq in H0,H1;congruence. Qed.
Lemma YkWB {A} (e:A ->A ->bool):(forall a b,e a b=true ->a=b) ->forall l m,list_eqb e l m=true ->l=m.
Proof.
intros E;induction l as[|a l IH];intros[|b m]H;cbn[list_eqb]in H;try discriminate H;[reflexivity|].
destruct(e a b)eqn:Q;[|discriminate H];rewrite(E a b Q),(IH m H);reflexivity.
Qed.
Lemma row_same a b:YkW9 a b=true ->a=b.
Proof.
destruct a as[f[args[n r]]],b as[f' [args' [n' r']]];unfold YkW9;cbn[fst snd];intro H.
destruct(Ydr f f');[|discriminate H];destruct(list_eqb YkW8 args args')eqn:Q;[|discriminate H];destruct(N.eqb_spec n n');[|discriminate H].
apply YkWA in H;apply(YkWB _ YkWA)in Q;congruence.
Qed.
Lemma YkWC:list_eqb YkW9(List.fold_left(more_rows YkW4)YkW6[])YkW7=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkWD:List.fold_left(more_rows YkW4)YkW6[]=YkW7.
Proof. exact(YkWB _ row_same _ _ YkWC). Qed.
Lemma YkWE {F} m T a:@Yds F(YaN m) ->List.Forall(row_fine F)T ->List.Forall(row_fine F) (more_rows m T a).
Proof. intros Env All;destruct a as[n a];unfold more_rows;cbn[fst snd];exact(YkUj F m n T a Env All). Qed.
Lemma fold_keeps {A B} (f:A ->B ->A) (P:A ->Prop):(forall T a,P T ->P(f T a)) ->forall l T,P T ->P(List.fold_left f l T).
Proof. intros Step;induction l as[|a l IH];intros T H;[exact H|exact(IH _(Step T a H))]. Qed.
Lemma YkWF {F} m l:@Yds F(YaN m) ->forall T,List.Forall(row_fine F)T ->List.Forall(row_fine F) (List.fold_left(more_rows m)l T).
Proof. intros Env;exact(fold_keeps(more_rows m) (List.Forall(row_fine F)) (fun T a=>@YkWE F m T a Env)l). Qed.
Theorem YkWG {F}:List.Forall(row_fine F)YkW7.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkWF YkW4 YkW6 YkW5[] (List.Forall_nil _))_ YkWD). Qed.
Section Bodies.
Variable F:Type.
  Lemma YkWH T p n:List.Forall(row_fine F)T ->match record_body YkW4 T 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Yb9 F YE p n.
Proof.
intros All;destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ YkW5 All) (YkUi F _ _ 400 YkW5 All)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
End Bodies.
End Qzr.
Module QnZ.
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
Import QaR Qe9 Qaz QbZ Qap QT QN QmX QaO QJ Qbf QdY QhR Qfb Qpu QbQ Qpn QJB QHI Qik QJh QcW Qbt QQ Qov Qga.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with|Cmp asm.Lower(Var Local i) (Var Local n)=>if framed n p then match framed_stride i p,price p with|Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YE(While e p)+(YE(While e p)+b)*hi)|_,_=>None end else None|_=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Yb9 F YE p b ->mapped s -> (forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Lower(Var Local i) (Var Local n)in forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While e p)s=Some k ->k<=YE(While e p)+(YE(While e p)+b)*hi.
Proof.
intros Fx St Pay M Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-Yva w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st/\FLOOKUP(locals st)n=FLOOKUP(locals s)n/\m=rank st).
eapply N.le_trans with(m:=YE(While e p)+(YE(While e p)+b)*rank s);[|unfold rank;nia].
refine(Yn7 YE e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;reflexivity]].
intros st m v res u(Map&Sn& ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(QcW.lower_true _ _ _ _ G Nz)as(w&upper&Wd&U&Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
pose proof(Y99 _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(Yxd w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YI _ _ _ _ Run Map)|split]].
- rewrite<-Sn;exact(Ybf _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- unfold rank;rewrite(Yxd w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Yb9 F YE q k) ->count_quote price l e p=Some c ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(framed n p)eqn:Fx;[|discriminate Q];destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as<-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M _ r t k E Nt W);intros w Wd.
pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.
  Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (YkUz L m T n)n b[]))l e q) (YkUz L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Yds F(YaN m) ->List.Forall(row_fine F)T ->YkVC(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YkV1 F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (YkUz L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(YkUz L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
  Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a|Some o=>match YaN(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Yds F(YaN(fst a|+ (strlit f,rc o)))).
{ refine(YlM(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaN(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
End Sound.
End QnZ.
Module Qoe.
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
Import QaR Qe9 Qaz QbZ QT QN QJ QdY Qfb Qpu QJB QHI Qik QJh Qga.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QnZ.
Open Scope N_scope.
  Fixpoint fills lo hi(l:list rng):bool:=match l with[]=>false|a::r=>andb(andb(fst a=?lo) (fst a<=?snd a)) (orb(hi<=?snd a) (fills(snd a+1)hi r))end.
Lemma YkWI hi l:forall lo n,fills lo hi l=true ->lo<=n<=hi ->exists a,List.In a l/\inside a n.
Proof.
induction l as[|a r IH];intros lo n Q L;[discriminate Q|];cbn[fills]in Q;apply andb_true_iff in Q as[Q R];apply andb_true_iff in Q as[Q0 Q1];apply N.eqb_eq in Q0;pose proof(proj1(N.leb_le _ _)Q1)as Q2.
destruct(N.le_gt_cases n(snd a))as[Le|Gt].
- exists a;split;[left;reflexivity|];apply inside_of;lia.
- apply orb_true_iff in R as[R|R];[apply N.leb_le in R;lia|].
destruct(IH _ n R ltac:(lia))as(b&Ib&Hb);exists b;split;[right;exact Ib|exact Hb].
Qed.
Fixpoint merged(K:mlstring ->list rng ->option(N*rng))f pre(l:list rng):option(N*rng):=match l with[]=>None|a::r=>match K f(pre++[a])with None=>None|Some(n,x)=>match r with[]=>Some(n,x)|_=>match merged K f pre r with Some(m,y)=>Some(N.max n m,join_rng x y)|None=>None end end end end.
Lemma YkWJ K f pre l n x:merged K f pre l=Some(n,x) ->forall a,List.In a l ->exists m y,K f(pre++[a])=Some(m,y) /\m<=n/\forall v,ranged y v ->ranged x v.
Proof.
revert n x;induction l as[|a r IH];intros n x Q b Ib;[destruct Ib|];cbn[merged]in Q;destruct(K f(pre++[a]))as[[m y]|]eqn:Ka;[|discriminate Q].
destruct r as[|c r].
- injection Q as<- <-;destruct Ib as[<-|[]];exists m,y;split;[exact Ka|split;[apply N.le_refl|exact(fun _ H=>H)]].
- destruct(merged K f pre(c::r))as[[m' y']|];[|discriminate Q];injection Q as<- <-;destruct Ib as[<-|Ib].
+exists m,y;split;[exact Ka|split;[apply N.le_max_l|intros v;apply join_left]].
+destruct(IH _ _ eq_refl b Ib)as(m0&y0&K0&L0&R0);exists m0,y0;split;[exact K0|split;[exact(N.le_trans _ _ _ L0(N.le_max_r _ _))|intros v H;apply join_right,R0,H]].
Qed.
Lemma YkWK F K f pre l lo hi out:rows_ok K F ->fills lo hi l=true ->(lo<=?hi)=true ->merged K f pre l=Some out ->row_ok F f(pre++[(lo,hi)])out.
Proof.
intros Rk Fl Lh Q ps body sh D s vs M Loc Sh V r t k E Nt W;destruct out as[n x].
apply List.Forall2_app_inv_l in V as(v1&v2&V1&V2& ->);inversion V2 as[|a0 v l0 l1 Rv Nil];subst;inversion Nil;subst.
assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w]|?|? ?];try(destruct l as[|a l];[discriminate Fl|exists a;split;[left;reflexivity|exact I]]).
unfold ranged,inside in Rv;cbn[fst snd]in Rv;rewrite Lh in Rv;exact(YkWI hi l lo(w2n w)Fl Rv). }
destruct In0 as(a&Ia&Ra);destruct(YkWJ K f pre l n x Q a Ia)as(m&y&Ka&Le&Rg).
destruct(Rk f(pre++[a]) (m,y)Ka ps body sh D s(v1++[v])M Loc Sh(List.Forall2_app V1(List.Forall2_cons _ _ Ra(List.Forall2_nil _)))r t k E Nt W)as[Lk Out].
cbn[fst snd]in*;split;[exact(N.le_trans _ _ _ Lk Le)|intros u Eu;exact(Rg u(Out u Eu))].
Qed.
Inductive order:=Do(x:step)|Merge(f:string) (pre:list rng) (lo hi:N) (l:list rng).
Definition YkWL(L:list text) (a:state2) (o:order):state2:=match o with Do x=>take_cost L a x|Merge f pre lo hi l=>if andb(fills lo hi l) (lo<=?hi)then match merged(known(fst a) (snd a)) (strlit f)pre l with Some out=>(fst a,(strlit f,(pre++[(lo,hi)],out))::snd a)|None=>a end else a end.
Lemma YkWM F L a o:texts_ok F L ->good F a ->good F(YkWL L a o).
Proof.
intros Ls G;destruct o as[x|f pre lo hi l];cbn[YkWL];[exact(cost_good F L Ls a x G)|].
destruct(andb _ _)eqn:Ok;[|exact G];apply andb_true_iff in Ok as[Fl Lh];destruct(merged _ _ _ _)as[out|]eqn:Q;[|exact G].
destruct G as[Env All];split;[exact Env|constructor;[|exact All]].
exact(YkWK F _ _ _ _ _ _ _(known_ok F(fst a) (snd a)Env All)Fl Lh Q).
Qed.
Theorem YkWN F L xs a:texts_ok F L ->good F a ->good F(List.fold_left(YkWL L)xs a).
Proof. intros Ls;revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(YkWM F L a x Ls G))]. Qed.
End Qoe.
Module QrO.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt Qk5 QdY QhR QpN Qs5 QBG QB4 QjJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YkWO:literal_plan permutation.
Proof. unfold permutation;cbn[guestFn_keccak_f1600 body];plan_literal_loops. Defined.
Definition YkWP:=literal_price(fun _=>None)permutation YkWO.
Definition YkWQ:N:=Eval vm_compute in match YkWP with Some n=>n|None=>0 end.
Lemma YkWR:YkWP=Some YkWQ.
Proof. vm_compute;reflexivity. Qed.
Lemma YkWS F:@Yb9 F YE permutation YkWQ.
Proof. refine(YaOK _ _ _ _ _ YkWR);intros f ps b sh n D H;discriminate H. Qed.
Definition YkWT(b:word 64):Prop:=YOp<=w2n b/\w2n b<Ycp.
Definition YkWU(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with[_;panSem.Val(Word b)]=>YkWT b|_=>True end.
Lemma byte_read b:YrJ(b+n2w(8*0))%w ->YkWT b.
Proof. change(n2w(8*0):word 64)with(n2w 0:word 64);rewrite(proj1 WORD_ADD_0);intro A;apply Yhvt in A;unfold YkWT,YOp,Ycp in*;lia. Qed.
Lemma cell_read b:ordinaryDomain(b+n2w(8*0))%w ->YkWT b.
Proof. change(n2w(8*0):word 64)with(n2w 0:word 64);rewrite(proj1 WORD_ADD_0);intro A;apply Yhvs in A;unfold YkWT,YOp,Ycp in*;lia. Qed.
Definition YkWV:specs:=[(strlit "keccak_f1600",Yfl YkWQ)].
Lemma YkWW F:@specs_ok F YkWV.
Proof. apply specs_cons;[exact(Yu8 F _ _ _ _ _ permutation_lookup(YkWS F))|apply specs_nil]. Qed.
Definition YZm:N:=YkWQ+2000.
Definition YkWX(st:panSem.v 64)b(l:env) (_:world) (a:N):Prop:=exists j,j<=17/\(j=0 \/YkWT b) /\ l=[(strlit "i",ValWord(n2w(8*j)));(strlit "stp",st);(strlit "blk",ValWord b)] /\a<=100+100*j.
Ltac joined:=match goal with|- match wordLang.word_op ?o ?l with _=>_ end=>destruct(wordLang.word_op o l)end.
Theorem YkWY F:@spec_ok F(strlit "keccak_absorb_block") (priced(fun _=>YZm)YkWU).
Proof.
apply(body_ok F YkWV 30 _ _ _ _ _(YkWW F)YkQp eq_refl).
intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[st]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[YkWU ValWord]in Hr.
unfold guestFn_keccak_absorb_block,YkWV;open_step;walk;try(apply Hx;unfold after,YZm;lia).
all:apply(Ye1(YkWX(panSem.Val(Word st))b));[exists 0;split;[lia|split;[left;reflexivity|split;[reflexivity|unfold after;lia]]]|].
all:intros l u a(j&Le&Rd& -> &Pay);reduce;split;[apply Hx;unfold after,YZm;lia|split;intro G].
all:try(assert(j<17)by(destruct(N.eq_dec j 17)as[->|D];[exfalso;apply YsW in G;vm_compute in G;discriminate G|lia])).
all:try(assert(Got:YkWT b)by(destruct Rd as[->|R];[exfalso;apply YzL in G;vm_compute in G;discriminate G|exact R])).
all:walk;try(apply Hx;unfold after,YZm in*;lia).
all:try(apply Hr;[unfold after,YZm in*;lia|exact Got]).
all:repeat first[joined|progress walk].
all:try(apply Hx;unfold after,YZm in*;lia).
all:exists(j+1);split;[lia|split;[right;destruct Rd as[->|R];[match goal with A:YrJ(?x+n2w(8*0))%w|- YkWT ?x=>exact(byte_read _ A)|A:ordinaryDomain(?x+n2w(8*0))%w|- YkWT ?x=>exact(cell_read _ A)end|exact R]|split;[rewrite word_add_n2w;replace(8*j+8)with(8*(j+1))by lia;reflexivity|unfold after in*;lia]]].
Qed.
  Definition YkWZ:N:=228712926.
Definition absorbed(p:word 64) (m:N):Prop:=m=0 \/YkWT p/\w2n p+136*m<Ycp+136.
Lemma YkWa p m:absorbed p m ->m<=YkWZ.
Proof. unfold absorbed,YkWT,YOp,Ycp,YkWZ;lia. Qed.
Lemma YkWb p m:absorbed p m ->YkWT(p+n2w(m*136))%w ->absorbed p(m+1).
Proof.
intros A R;pose proof(YkWa _ _ A)as Few;pose proof(Yhvr p(n2w(m*136)))as Sum;pose proof(Ykh p).
rewrite(small_word(m*136))in Sum by(unfold YkWZ,wrap in*;lia).
right;unfold absorbed,YkWT,YOp,Ycp,YkWZ,wrap in*;destruct A as[->|A].
- rewrite N.mul_0_l,(proj1 WORD_ADD_0)in R;lia.
- lia.
Qed.
Definition sharp_table:specs:=[(strlit "keccak_absorb_block",priced(fun _=>YZm)YkWU);(strlit "memzero",guarded fits YZt(fun _ _=>True));(strlit "memcpy",guarded fits copy_price YkQj)].
Lemma YkWc F:@specs_ok F sharp_table.
Proof. apply specs_cons;[apply YkWY|apply specs_cons;[apply YkQn|apply specs_cons;[apply YkQm|apply specs_nil]]]. Qed.
Definition sharp_base:N:=2*YZm+20000.
Definition sharp_rate:N:=YZm+100.
Definition sharp_steps(n:N):N:=sharp_base+sharp_rate*N.min(n/136)YkWZ.
Definition sharp_price(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n);_]=>sharp_steps(w2n n)|_=>sharp_steps 0 end.
Definition sharp_most:N:=sharp_base+sharp_rate*YkWZ.
Lemma sharp_below n:sharp_steps n<=sharp_most.
Proof. unfold sharp_steps,sharp_most;pose proof(N.le_min_r(n/136)YkWZ);nia. Qed.
Local Opaque YZm.
Definition sharp_env(i:word 64)st(p n:word 64) (o:panSem.v 64):env:=[(strlit "i",ValWord i);(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)].
Definition tail_env(r c:word 64)st(p n:word 64) (o:panSem.v 64):env:=[(strlit "rem",ValWord r);(strlit "i",ValWord c);(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)].
Ltac reduce_sharp:=lazy[panSem.ValWord ev evs word_of words_of op_word fresh Yd0 str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name sharp_env List.app rev List.rev YhsD YdxF sharp_table specs priced returns Yfl].
Lemma sharp_finish d r c st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn(kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=a+2*YZm+10000 ->kx k) ->(forall v w' k,k<=a+2*YZm+10000 ->kr v w' k) ->vc sharp_table(goes sharp_table d)YkR0(tail_env r c st p n o)w a kx kb kn kr.
Proof.
intros Hx Hr;destruct o as[[o]|?|? ?];unfold tail_env,sharp_table,YkR0,YkQz,guestFn_keccak256;reduce.
all:gwalk;try solve[settle];pay Hx Hr.
Qed.
Definition sharp_step:N:=YZm+40.
Definition sharp_state(st:panSem.v 64) (p n:word 64) (o:panSem.v 64)a0(l:env) (_:world) (a:N):Prop:=exists m,m*136<=w2n n/\absorbed p m/\ l=[(strlit "i",ValWord(n2w(m*136)));(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)] /\a<=a0+sharp_step*m.
Lemma sharp_count(n:N)p m:m*136<=n ->absorbed p m ->m<=N.min(n/136)YkWZ.
Proof. intros H A;apply N.min_glb;[exact(YkR4 _ _ H)|exact(YkWa _ _ A)]. Qed.
Lemma sharp_loop d st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn kr:a<=2000 -> (forall k,k<=sharp_steps(w2n n) ->kx k) -> (forall m w k,m*136<=w2n n ->absorbed p m ->w2n n<m*136+136 ->k<=2010+sharp_step*m ->kn(sharp_env(n2w(m*136))st p n o)w k) ->goes sharp_table(Datatypes.S d) (While absorb_guard YkR5) (sharp_env(n2w 0)st p n o)w a kx kb kn kr.
Proof.
intros Start Hx Hn.
apply(Ye1(sharp_state st p n o 2000)).
{ exists 0;split;[apply N.le_0_l|split;[left;reflexivity|split;[reflexivity|lia]]]. }
intros l u b(m&Le&Ab& -> &Pay);unfold absorb_guard,YkR5,YkQy,guestFn_keccak256,sharp_table;reduce.
pose proof(YkWa _ _ Ab)as Few;unfold YkWZ in Few.
assert(Room:w2n(n2w(m*136)+n2w 136:word 64)%w=m*136+136)by(rewrite word_add_n2w;apply small_word;unfold wrap;lia).
pose proof(sharp_count _ _ _ Le Ab)as Count.
assert(Paid:b+2*YZm+15000<=sharp_steps(w2n n))by(unfold sharp_steps,sharp_base,sharp_rate,sharp_step in*;nia).
split;[apply Hx;unfold after;lia|split;intro G].
- apply YsW in G;cbn[word_cmp]in G;rewrite YpC,Room in G.
assert(More:(m+1)*136<=w2n n)by(destruct(N.ltb_spec(w2n n) (m*136+136));[discriminate G|lia]).
gwalk;try(apply Hx;unfold after in*;lia).
match goal with H:YkWU _ _|- _=>rename H into Rd end;unfold YkWU in Rd;cbn[ValWord]in Rd.
exists(m+1);split;[exact More|split;[exact(YkWb _ _ Ab Rd)|split;[rewrite word_add_n2w;replace(m*136+136)with((m+1)*136)by lia;reflexivity|unfold after,sharp_step in*;lia]]].
- apply YzL in G;cbn[word_cmp]in G;rewrite YpC,Room in G.
assert(Last:w2n n<m*136+136)by(destruct(N.ltb_spec(w2n n) (m*136+136));[assumption|discriminate G]).
refine(Hn m u _ Le Ab Last _);unfold after;lia.
Qed.
Lemma sharp_remainder d m st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn(kr:panSem.v 64 ->world ->N ->Prop):m*136<=w2n n ->absorbed p m ->w2n n<m*136+136 ->a<=2010+sharp_step*m -> (forall k,k<=sharp_steps(w2n n) ->kx k) ->(forall v w' k,k<=sharp_steps(w2n n) ->(w2n n<136 ->inside p(w2n n)) ->kr v w' k) ->vc sharp_table(goes sharp_table d)YkQz(sharp_env(n2w(m*136))st p n o)w a kx kb kn kr.
Proof.
intros Le Ab Last Pay Hx Hr;pose proof(remaining n m Le Last)as Rem;pose proof(sharp_count _ _ _ Le Ab)as Count.
set(r:=(n-n2w(m*136))%w)in*.
assert(Paid:a+2*YZm+17000<=sharp_steps(w2n n))by(unfold sharp_steps,sharp_base,sharp_rate,sharp_step in*;nia).
assert(Copy:forall x y,copy_price[x;y;ValWord r]<=2400).
{ intros x y;unfold copy_price,YkQi,scan_steps;cbn[List.rev List.app ValWord];pose proof(N.div_mod(w2n r)8 ltac:(discriminate));pose proof(N.mod_lt(w2n r)8 ltac:(discriminate));lia. }
rewrite(proj2 hash_shape).
cbn[vc]. cbv zeta. costs;split;[apply Hx;unfold after;lia|].
hold sharp_table d YkR0;reduce_sharp.
fold r.
gwalk.
all:try solve[settle].
all:try(apply Hx;YYx;unfold after in*;lia).
all:try match goal with H:_<=copy_price _|- _=>pose proof(N.le_trans _ _ _ H(Copy _ _))as Cp;clear H end.
all:try(apply Hx;YYx;unfold after in*;lia).
- unfold fits,YkQi;cbn[List.rev List.app ValWord];unfold wrap;lia.
- match goal with H:YkQj _ _|- _=>rename H into In end;unfold YkQj in In;cbn[ValWord]in In.
apply YkR6;refine(sharp_finish d r(n2w(m*136))st p n o _ _ kx kb kn kr _ _);[intros kz Hk;apply Hx|intros vz wz kz Hk;apply Hr;[|intro Short]].
1,2:YYx;unfold after in*;lia.
assert(m=0)as ->by lia;rewrite Rem in In;change(n2w(0*136):word 64)with(n2w 0:word 64)in In;rewrite(proj1 WORD_ADD_0),N.sub_0_r in In;exact In.
Qed.
Lemma keccak_goes(p n:word 64)o w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=sharp_steps(w2n n) ->kx k) ->(forall v w' k,k<=sharp_steps(w2n n) ->(w2n n<136 ->inside p(w2n n)) ->kr v w' k) ->goes sharp_table 30(Yh guestFn_keccak256) [(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;assert(Base:sharp_base<=sharp_steps(w2n n))by(unfold sharp_steps;lia).
rewrite(proj1 hash_shape);apply Yhvv;[reflexivity|].
cbn[vc];cbv zeta;costs;split;[apply Hx;unfold after,sharp_base in*;lia|].
hold sharp_table 29%nat YkQz;reduce_sharp;gwalk;try solve[settle];try(apply Hx;YYx;unfold after,sharp_base in*;lia).
refine(sharp_loop 28 _ p n o _ _ kx _ _ kr _ Hx _);[YYx;unfold after in*;lia|].
intros m u kz Le Ab Last Pay;apply YkR6;exact(sharp_remainder _ m _ p n o u kz kx _ _ kr Le Ab Last Pay Hx(fun v w' k' H In=>Hr v w' k' H In)).
Qed.
Theorem keccak_spec F:@spec_ok F(strlit "keccak256") (priced sharp_price YkQu).
Proof.
apply(body_ok F sharp_table 30 _ _ _ _ _(YkWc F)Ya6A eq_refl).
intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(keccak_goes p n(ValWord o)w kx kr Hx Hr).
Qed.
  Theorem YkWd F:@Yb9 F YE(Yh guestFn_keccak256)sharp_most.
Proof.
refine(YqE F sharp_table 30 _[strlit "p";strlit "n";strlit "out"]_(YkWc F)_).
intros vs w L;destruct vs as[|p[|n[|o[|? ?]]]];try discriminate L;clear L.
assert(Cheap:forall k,k<=sharp_base ->k<=sharp_most)by(intros k H;unfold sharp_most;lia).
change(ZIP _)with[(strlit "p",p);(strlit "n",n);(strlit "out",o)].
destruct p as[[p]|ps|pn pv],n as[[n]|ns|nn nv].
1:{ refine(keccak_goes p n o w _ _ _ _);[intros k H|intros v w' k H _];exact(N.le_trans _ _ _ H(sharp_below _)). }
all:rewrite(proj1 hash_shape);apply Yhvv;[reflexivity|];cbn[vc];cbv zeta;costs;split;[apply Cheap;unfold after,sharp_base in*;lia|].
all:hold sharp_table 29%nat YkQz;reduce_sharp.
all:set(kx:=fun k:N=>k<=sharp_most)in*;gwalk;try solve[settle];YYx;try(apply Cheap;unfold after,sharp_base in*;lia).
all:match goal with|- goes _ _ _ ?e _ ?t _ _ _ _=>apply(Ye1(fun l _ a=>l=e/\a<=t));[split;[reflexivity|lia]|]end.
all:intros l u a(-> &Pay);unfold sharp_table;reduce;split;[apply Cheap;unfold after,sharp_base in*;lia|].
all:try exact I.
all:split;intro G;[gwalk;apply Cheap;unfold after,sharp_base in*;lia|].
all:apply YkR6;rewrite(proj2 hash_shape);cbn[vc];cbv zeta;costs;split;[apply Cheap;unfold after,sharp_base in*;lia|].
all:hold sharp_table 28%nat YkR0;reduce_sharp;gwalk;try solve[settle];YYx;try(apply Cheap;unfold after,sharp_base in*;lia).
Qed.
Definition YkWe:N:=3322741437784.
Example sharp_checked:sharp_most=YkWe.
Proof. vm_compute;reflexivity. Qed.
End QrO.
Module QdJS.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QN QT Qbf QbQ Qpn Qa2p Qa5S QdY Qfb QHI Qzr.
Open Scope N_scope.
  Definition YDk:=YkW4|+ (strlit "bls_fp_inv_raw",Yarl).
Lemma YNn {F}:@Yds F(YaN YDk).
Proof.
assert(D:FLOOKUP Yi(strlit "bls_fp_inv_raw")=Some([(strlit "a",YUT)],(Yarb,YUT)))by(vm_compute;reflexivity).
apply(@YlM F YkW4 _ _ _ _ _ YkW5 D).
intros s r t k M;exact(@Yark F _ checked_bls_inverse s M r t k).
Qed.
Definition YkWf:list(nat*(mlstring*list rng)):=[(400%nat,(strlit "sha256_state_init",[top])); (400%nat,(strlit "sha256_block",[top;top])); (400%nat,(strlit "sha256_finish",[top;top])); (400%nat,(strlit "sha256",[top;(48,48);top])); (400%nat,(strlit "bls_fp_from_be48",[top])); (400%nat,(strlit "bls_fp_lt_raw",[top;top])); (400%nat,(strlit "mul64x64",[top;top])); (400%nat,(strlit "bls_fp_sub_raw",[top;top])); (400%nat,(strlit "bls_fp_mul",[top;top])); (400%nat,(strlit "bls_fp_to_mont",[top])); (400%nat,(strlit "bls_fp_decode64",[top;top])); (400%nat,(strlit "bls_fp_is_zero",[top])); (400%nat,(strlit "bls_fp_sqr",[top])); (400%nat,(strlit "bls_fp_add_raw",[top;top])); (400%nat,(strlit "bls_fp_add",[top;top])); (400%nat,(strlit "bls_fp_eq",[top;top])); (400%nat,(strlit "g1_on_curve",[top;top])); (400%nat,(strlit "g1_decode",[top;top])); (400%nat,(strlit "g1_copy",[top;top])); (400%nat,(strlit "bls_fp_sub",[top;top])); (400%nat,(strlit "g1_double",[top;top])); (400%nat,(strlit "g1_set_inf",[top])); (400%nat,(strlit "g1_add",[top;top;top])); (400%nat,(strlit "bls_fp_inv",[top])); (400%nat,(strlit "g1_normalize",[top;top])); (400%nat,(strlit "bls_fp_from_mont",[top])); (400%nat,(strlit "bls_fp_to_be48",[top;top])); (400%nat,(strlit "bls_fp_encode64",[top;top])); (400%nat,(strlit "g1_encode",[top;top])); (400%nat,(strlit "bls_g1_add_exec",[top;top])); (400%nat,(strlit "bls_g1_msm_discount",[top])); (400%nat,(strlit "g1_mul",[top;top;top;(1,1)])); (400%nat,(strlit "g1_mul",[top;top;top;(4,4)])); (400%nat,(strlit "g1_is_inf",[top])); (400%nat,(strlit "g1_subgroup_check",[top])); (1%nat,(strlit "bls_g1_msm_exec",[top;top;top])); (400%nat,(strlit "fp2_is_zero",[top])); (400%nat,(strlit "fp2_set_zero",[top])); (400%nat,(strlit "fp2_set_one",[top])); (400%nat,(strlit "fp2_sqr",[top;top])); (400%nat,(strlit "fp2_mul",[top;top;top])); (400%nat,(strlit "fp2_add",[top;top;top])); (400%nat,(strlit "fp2_eq",[top;top])); (400%nat,(strlit "g2_on_curve",[top;top])); (400%nat,(strlit "g2_decode",[top;top])); (400%nat,(strlit "g2_is_inf",[top])); (400%nat,(strlit "g2_copy",[top;top])); (400%nat,(strlit "fp2_sub",[top;top;top])); (400%nat,(strlit "fp2_copy",[top;top])); (400%nat,(strlit "g2_double",[top;top])); (400%nat,(strlit "g2_set_inf",[top])); (400%nat,(strlit "g2_add",[top;top;top])); (400%nat,(strlit "bls_fp_neg",[top])); (400%nat,(strlit "fp2_inv",[top;top])); (400%nat,(strlit "g2_normalize",[top;top])); (400%nat,(strlit "g2_encode",[top;top])); (400%nat,(strlit "bls_g2_add_exec",[top;top])); (400%nat,(strlit "bls_g2_msm_discount",[top])); (1000%nat,(strlit "g2_mul",[top;top;top;(4,4)])); (1000%nat,(strlit "g2_mul",[top;top;top;(10,10)])); (400%nat,(strlit "g2_subgroup_check",[top])); (1%nat,(strlit "bls_g2_msm_exec",[top;top;top])); (400%nat,(strlit "fp6_set_one",[top])); (400%nat,(strlit "fp6_set_zero",[top])); (400%nat,(strlit "fp12_set_one",[top])); (400%nat,(strlit "fp2_mul_xi",[top;top])); (400%nat,(strlit "fp6_mul",[top;top;top])); (400%nat,(strlit "fp6_add",[top;top;top])); (400%nat,(strlit "fp6_sub",[top;top;top])); (400%nat,(strlit "fp6_mul_v",[top;top])); (400%nat,(strlit "fp12_mul",[top;top;top])); (400%nat,(strlit "fp2_neg",[top;top])); (400%nat,(strlit "pair_doubling_step",[top;top])); (400%nat,(strlit "fp2_scale",[top;top;top])); (400%nat,(strlit "pair_ell",[top;top;top;top])); (400%nat,(strlit "pair_addition_step",[top;top;top;top])); (400%nat,(strlit "fp6_copy",[top;top])); (400%nat,(strlit "fp6_neg",[top;top])); (400%nat,(strlit "fp12_conj",[top;top])); (400%nat,(strlit "pair_miller_loop",[top;top;top;top])); (400%nat,(strlit "pair_accumulate",[top;top;top])); (400%nat,(strlit "fp6_inv",[top;top])); (400%nat,(strlit "fp12_inv",[top;top])); (400%nat,(strlit "fp2_conj",[top;top])); (400%nat,(strlit "fp12_frob",[top;top])); (400%nat,(strlit "fp12_copy",[top;top])); (400%nat,(strlit "fp12_pow_absx",[top;top])); (400%nat,(strlit "fp12_exp_x",[top;top])); (400%nat,(strlit "fp12_final_exp",[top;top])); (400%nat,(strlit "fp12_is_one",[top])); (1%nat,(strlit "bls_pairing_exec",[top;top;top])); (400%nat,(strlit "bls_fp_pow",[top;top;(6,6)])); (400%nat,(strlit "swu_sqrt_division_fp",[top;top])); (400%nat,(strlit "bls_fp_sgn0",[top])); (400%nat,(strlit "swu_g1",[top;top])); (400%nat,(strlit "iso_horner_fp",[top;(11,11);top;top])); (400%nat,(strlit "iso_horner_fp",[top;(12,12);top;top])); (400%nat,(strlit "iso_horner_fp",[top;(16,16);top;top])); (400%nat,(strlit "iso_map_g1",[top;top])); (400%nat,(strlit "map_fp_to_g1",[top;top])); (400%nat,(strlit "bls_map_fp_to_g1_exec",[top;top])); (1000%nat,(strlit "fp2_pow",[top;top;top;(12,12)])); (400%nat,(strlit "swu_sqrt_division_fp2",[top;top;top])); (400%nat,(strlit "fp2_sgn0",[top])); (400%nat,(strlit "swu_g2",[top;top])); (400%nat,(strlit "iso_horner_fp2",[top;top;(4,4);top;top])); (400%nat,(strlit "iso_map_g2",[top;top])); (400%nat,(strlit "map_fp2_to_g2",[top;top])); (400%nat,(strlit "bls_map_fp2_to_g2_exec",[top;top])); (400%nat,(strlit "bls_fp_is_high",[top])); (400%nat,(strlit "kzg_decompress_g1",[top;top])); (400%nat,(strlit "kzg_load_g1",[top;top])); (400%nat,(strlit "kzg_neg_scalar",[top;top])); (400%nat,(strlit "g2_neg",[top;top])); (400%nat,(strlit "kzg_verify",[top;top;top;top])); (400%nat,(strlit "kzg_point_evaluation_exec",[top;top]))].
Definition YEr:list row:=Eval vm_compute in List.fold_left(more_rows YDk)YkWf YkW7.
Lemma YkWg:list_eqb YkW9(List.fold_left(more_rows YDk)YkWf YkW7)YEr=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma curve_checked:List.fold_left(more_rows YDk)YkWf YkW7=YEr.
Proof. exact(YkWB _ row_same _ _ YkWg). Qed.
Theorem YOj {F}:List.Forall(row_fine F)YEr.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkWF YDk YkWf YNn YkW7 YkWG)_ curve_checked). Qed.
Lemma YkWh {F} p n:match record_body YDk YEr 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Yb9 F YE p n.
Proof.
destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ YNn YOj) (YkUi F _ _ 400 YNn YOj)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
End QdJS.
Module QdJT.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbt Qap QT Qfb QHI Qzr.
Open Scope N_scope.
  Definition YkWi:N:=97357413.
Theorem YkWj {F}:@Yb9 F YE(Yh guestFn_pre_alt_bn128_add)YkWi.
Proof. refine(YkWH F YkW7 _ _ YkWG _);vm_cast_no_check(eq_refl true). Qed.
Definition YkWk:N:=237851970.
Theorem YkWl {F}:@Yb9 F YE(Yh guestFn_pre_alt_bn128_mul)YkWk.
Proof. refine(YkWH F YkW7 _ _ YkWG _);vm_cast_no_check(eq_refl true). Qed.
  End QdJT.
Module QdJU.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbt Qap QT Qfb QHI QdJS.
Open Scope N_scope.
  Definition YkWm:N:=325676997.
Theorem YkWn {F}:@Yb9 F YE(Yh guestFn_pre_bls_g1_add)YkWm.
Proof. apply YkWh;vm_cast_no_check(eq_refl true). Qed.
Definition YkWo:N:=27516779231976984.
Theorem YkWp {F}:@Yb9 F YE(Yh guestFn_pre_bls_g1_msm)YkWo.
Proof. apply YkWh;vm_cast_no_check(eq_refl true). Qed.
Definition YkWq:N:=326244772.
Theorem YkWr {F}:@Yb9 F YE(Yh guestFn_pre_bls_g2_add)YkWq.
Proof. apply YkWh;vm_cast_no_check(eq_refl true). Qed.
Definition YkWs:N:=44941879462507839.
Theorem YkWt {F}:@Yb9 F YE(Yh guestFn_pre_bls_g2_msm)YkWs.
Proof. apply YkWh;vm_cast_no_check(eq_refl true). Qed.
Definition YkWu:N:=88251401443984480.
Theorem YkWv {F}:@Yb9 F YE(Yh guestFn_pre_bls_pairing)YkWu.
Proof. apply YkWh;vm_cast_no_check(eq_refl true). Qed.
Definition YkWw:N:=349605277.
Theorem YkWx {F}:@Yb9 F YE(Yh guestFn_pre_bls_map_fp_to_g1)YkWw.
Proof. apply YkWh;vm_cast_no_check(eq_refl true). Qed.
Definition YkWy:N:=876196812.
Theorem YkWz {F}:@Yb9 F YE(Yh guestFn_pre_bls_map_fp2_to_g2)YkWy.
Proof. apply YkWh;vm_cast_no_check(eq_refl true). Qed.
Definition YkX0:N:=2797778455.
Theorem YkX1 {F}:@Yb9 F YE(Yh guestFn_pre_kzg_point_evaluation)YkX0.
Proof. apply YkWh;vm_cast_no_check(eq_refl true). Qed.
  End QdJU.
Module QdJV.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU.
Open Scope N_scope.
Import Ast.
Import QJ Qa3b Qa2u QbQ Qa3d Qa3W Qbt Qaz Qap QQ QaM Qa68.
Import extra.
Import Qa69 Qa3W Qa3b Qa6C Qa2Y Qj4 Qa6.
Import lemmas.
Import alignment.
Import alignment.
Import Qa6b Qa6Y Qbo Qa6B QbZ Qa9l Qa9c Qa9k Qa6d Qa6e Qa6S QGg QS4.
Import Parameters SourceSemantics.
Import alignment.
Import QfC QaJJ Quc QaJL QaJK QaJM Qa9j.
Open Scope N_scope.
  Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YkX2:=46612724385215.
Definition YkX3:=YE YOr+(YE YOr+(before+YkX2))*14.
Hypothesis Before:@Yb9 F YE(before_mark Yazr YFm)before.
Hypothesis Finish:@Yb9 F YE Yb4B finish.
Hypothesis Start:@Yb9 F YE(before_mark Yb49 Qa6B.inverse_body)start.
Local Opaque YFm YL5 YaN YyS source_work evaluate.
Lemma YkX4(s t:state 64 F)r k:mapped s ->YbPT s ->evaluate(YFm,s)=(r,t) ->r<>Some TimeOut ->source_work YE YFm s=Some k ->k<=before+YkX2.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(Yb3v _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YkX2;lia.
- destruct(Yb3u _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaC YE YL5 u)as(j&J).
destruct(Yaoc _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbPU _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YbPr u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YkX2;lia.
Qed.
Lemma YkX5(s t:state 64 F)r k:mapped s ->YbPv s ->evaluate(YOr,s)=(r,t) ->r<>Some TimeOut ->source_work YE YOr s=Some k ->k<=YkX3.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPv st/\n=1+YYe st).
assert(B:k<=YE YOr+(YE YOr+(before+YkX2))*(1+YYe s)).
{ eapply(Yn7 YE Yazn YFm inv(before+YkX2));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcAZ _ _ _ _ _ _ _ Init)as At.
assert(A:YbPT(dec_clock st))by(apply YbPw;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YkX4(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb0W _ _ _ Run)].
exists(1+YYe u);split.
- pose proof(YbPt(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YYe(dec_clock st)=YYe st).
{ unfold YYe;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply Yaiy;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YI _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPy(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YkX3;pose proof(Yazp s);nia.
Qed.
Local Opaque YOr Yb4B.
Lemma YkX6(s t:state 64 F)r k:mapped s ->YbPv s ->evaluate(Yb4A,s)=(r,t) ->r<>Some TimeOut ->source_work YE Yb4A s=Some k ->k<=1+YkX3+finish.
Proof.
intros M I E NT W;rewrite Yb4C in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaS in W;cbn[work_layer]in W.
destruct(evaluate(YOr,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaC YE YOr s)as(j&J).
pose proof(YkX5 _ _ _ _ M I Loop NT J);rewrite<-!YaS,J in W;injection W as<-;change(1+j<=1+YkX3+finish);lia.
- destruct(YaC YE YOr s)as(j&J).
pose proof(YkX5 _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaC YE Yb4B mid)as(h&H).
pose proof(Finish mid r t h(YI _ _ _ _ Loop M)E NT H).
rewrite<-!YaS,J,H in W;injection W as<-;change(1+(j+h)<=1+YkX3+finish);lia.
Qed.
Theorem YkX7(s t:state 64 F)r k:mapped s ->YcAc s ->evaluate(Qa6B.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YE Qa6B.inverse_body s=Some k ->k+1<=start+(1+YkX3+finish).
Proof.
intros M Init E NT W;exact(Yb48 _ _ _ _ start(1+YkX3+finish)s r t k Yb4D Start ltac:(lia) (fun u P Mu r' t' j=>YkX6 u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem YkX8(s t:state 64 F)r k:mapped s ->evaluate(Qa6B.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YE Qa6B.inverse_body s=Some k ->k+1<=start+(1+YkX3+finish).
Proof.
intros M E NT W;apply(YkX7 s t r k M);try assumption.
intros u Path;destruct(YcAk s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YSo List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbQ1 st u hp Map Ptr Init)as Dom.
assert(Space:Yb3P hp).
{ split;[exact(proj1(YCC _ Dom))|split;[rewrite(YcAm hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YJ6 hp Dom)]]. }
refine(YcAe u hp _ Space(Yb4H st u hp(YcAo st hp ls Dom Loc)Init)).
exact(Qac.path_mapped _ _ _ _ Map(YMR _ _ _ _ _ Init _ _(reached_root Yb3S st))).
Qed.
End Sharp.
End QdJV.
Module QdJW.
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
Import QaR Qe9 Qaz QbZ Qap QT Qbt QdY Qs5.
Import QdJG Qs5 QdIj QbQ Qfb.
Open Scope N_scope.
Import QbQ Qa5U QdJH Qik.
Local Opaque evaluate source_work.
Import Qbo Qa69 Qa3d Qa6B Qa6d QdJV.
  Definition YkX9:list step:=[Row 40 "is_zero_bytes" [top;(0,32)];Row 40 "fq_poly_deg" [top;(0,13)];Row 420 "memzero" [top;(0,416)];Row 420 "memzero" [top;(0,384)];Row 420 "memcpy" [top;top;(0,416)];Row 420 "memcpy" [top;top;(0,384)]].
Definition YkXA:state2:=List.fold_left(take trial_text)YkX9(YK1,[]).
Definition YkXB n p:=option_map rc(plan_price trial_text YkXA n p[]).
Definition before_price:N:=96977246.
Definition finish_price:N:=97006425.
Definition start_price:N:=55499.
Lemma YkXC F:good F YkXA.
Proof. unfold YkXA;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Yas2 F)|constructor]. Qed.
Example straight_checked:(YkXB 420(before_mark Yazr YFm),YkXB 420 Yb4B,YkXB 420(before_mark Yb49 Qa6B.inverse_body))=(Some before_price,Some finish_price,Some start_price).
Proof. vm_compute;reflexivity. Qed.
Definition YkXD:N:=Eval vm_compute in start_price+(1+YkX3 before_price+finish_price).
Section Sound.
Context {F:Type}.
Local Opaque YK1 YaN YkXA.
Lemma YkXE n p c:YkXB n p=Some c ->@Yb9 F YE p c.
Proof.
unfold YkXB,plan_price;destruct(price _ _ n p[])as[o|]eqn:B;intros[= <-]s r t k M E Nt W.
destruct(YkXC F)as[Env All].
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Theorem YkXF:@Yb9 F YE(Yh guestFn_fq12_inv)YkXD.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(YkX8 before_price finish_price start_price(YkXE _ _ _ A) (YkXE _ _ _ C) (YkXE _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YkX3 before_price+finish_price))with YkXD in L;lia.
Qed.
End Sound.
End QdJW.
Module QdJX.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QN QT Qbf QbQ Qpn QdY Qfb QHI Qzr QdJW.
Open Scope N_scope.
  Definition fast_table:=YkW4|+ (strlit "fq12_inv",YkXD).
Lemma YkXG {F}:@Yds F(YaN fast_table).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(YlM _ _ _ _ _ _ YkW5 D YkXF).
Qed.
Definition fast_rows:list row:=Eval vm_compute in List.fold_left(more_rows fast_table)YkW6([]:list row).
Lemma YkXH:list_eqb YkW9(List.fold_left(more_rows fast_table)YkW6[])fast_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma fast_checked:List.fold_left(more_rows fast_table)YkW6[]=fast_rows.
Proof. exact(YkWB _ row_same _ _ YkXH). Qed.
Theorem YkXI {F}:List.Forall(row_fine F)fast_rows.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkWF fast_table YkW6 YkXG[] (List.Forall_nil _))_ fast_checked). Qed.
Lemma YkXJ {F} m T p n:@Yds F(YaN m) ->List.Forall(row_fine F)T ->match record_body m T 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Yb9 F YE p n.
Proof.
intros Env All;destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ Env All) (YkUi F _ _ 400 Env All)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Definition YkXK:N:=1464665194170740573.
Lemma YkXL:match record_body fast_table fast_rows 400(Yh guestFn_pre_alt_bn128_pairing_check) []with Some o=>rc o=?YkXK|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem YkXM {F}:@Yb9 F YE(Yh guestFn_pre_alt_bn128_pairing_check)YkXK.
Proof. exact(YkXJ fast_table fast_rows(Yh guestFn_pre_alt_bn128_pairing_check)YkXK YkXG YkXI YkXL). Qed.
End QdJX.
Module QdJY.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 QDY QES QdJ8.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma mod_decl:Yk4(strlit "u256_mod") [(strlit "a",quad);(strlit "b",quad)] (Yh guestFn_u256_mod)quad.
Proof. look_up. Qed.
Lemma YkXN:Yk4(strlit "u256_mulmod") [(strlit "a",quad);(strlit "b",quad);(strlit "m",quad)] (Yh guestFn_u256_mulmod)quad.
Proof. look_up. Qed.
Lemma field_decl:Yk4(strlit "fn_mul") [(strlit "a",quad);(strlit "b",quad)] (Yh guestFn_fn_mul)quad.
Proof. look_up. Qed.
Lemma YkXO:Yk4(strlit "mul64x64") [(strlit "a",One);(strlit "b",One)] (Yh guestFn_mul64x64) (Comb[One;One]).
Proof. look_up. Qed.
Lemma full_decl:Yk4(strlit "u256_mul_full") [(strlit "a",quad);(strlit "b",quad)] (Yh guestFn_u256_mul_full) (Comb[One;One;One;One;One;One;One;One]).
Proof. look_up. Qed.
Lemma YkXP:Yk4(strlit "u256_add_carry") [(strlit "a",quad);(strlit "b",quad)] (Yh guestFn_u256_add_carry) (Comb[One;One;One;One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
  Definition YkXQ:spec:=fun vs w kx kr=>(forall k,k<=YkRs ->kx k) /\([One;One;quad]=List.map(shape_of(a:=64))vs ->tracked YkRp YkRs(fun _ _ _ _=>True)vs w kx kr).
Lemma YkXR F:@spec_ok F(strlit "digits_divmod")YkXQ.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&H);refine(YkRt F ps body sh D s w vs kx kr M W L Sh(H _)).
pose proof YkRj as E;unfold Yk4 in E;rewrite E in D;injection D as<- _ _;exact Sh.
Qed.
Definition mod_price:N:=YkRw+100.
Theorem YkXS F:@Yb9 F YE(Yh guestFn_u256_mod)mod_price.
Proof.
refine(YqE F[(strlit "u256_divmod",Yfl YkRw)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(Yu8 F _ _ _ _ _ YkRn(word_work F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_u256_mod;cbn[Yh body].
wwalk;unfold after,mod_price in*;try lia.
Qed.
Definition mod_table:specs:=[(strlit "digits_divmod",YkXQ);(strlit "u256_mod",Yfl mod_price);(strlit "u256_to_digits",Yfl 200); (strlit "mul64x64",Yfl 200);(strlit "u256_mul_full",Yfl 5000);(strlit "u256_add_carry",Yfl 500)].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[apply YkXR|apply specs_cons;[exact(Yu8 F _ _ _ _ _ mod_decl(YkXS F))|]].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _ YkRN);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ YkXO);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ full_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ YkXP);[vm_compute;reflexivity|vm_compute;discriminate]|apply specs_nil].
Qed.
Definition YkXT:N:=mod_price+20000.
Ltac fin4 H:=try(apply H;unfold after,YkXT,mod_price,YkRw,YkRs,YVI,round_price in*;lia).
Lemma third_quad(x y z:panSem.v 64):[One;One;quad]=List.map(shape_of(a:=64)) [x;y;z] ->quad=shape_of z.
Proof. intro S;cbn[List.map]in S;exact(f_equal(fun l=>match l with[_;_;q]=>q|_=>One end)S). Qed.
Lemma nonzero_quad(a b c d:word 64):(if word_cmp Equal(word_or a(word_or b(word_or c(word_or d(n2w 0))))) (n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->~(a=n2w 0/\b=n2w 0/\c=n2w 0/\d=n2w 0).
Proof. intros E(-> & -> & -> & ->);vm_compute in E;discriminate E. Qed.
Ltac nonzero:=match goal with|- four(panSem.RStruct[panSem.Val(Word ?a);_;_;_])_=>match goal with E:(if word_cmp Equal(word_or a(word_or ?b(word_or ?c(word_or ?d _))))_ then _ else _)=_|- _=>exact(nonzero_quad a b c d E)end end.
Ltac modulus:=match goal with|Bad:quad<>_|- YkXQ _ _ _ _=>split;[|let S:=fresh "Shp" in intro S;exfalso;exact(Bad(third_quad _ _ _ S))] | |- YkXQ _ _ _ _=>split;[|intros _;split;[split;[vm_compute;discriminate|]|split]]end.
Theorem YkXU F:@Yb9 F YE(Yh guestFn_u256_mulmod)YkXT.
Proof.
refine(YqE F mod_table 40 _[strlit "a";strlit "b";strlit "m"]_(mod_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|m[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=YkXT);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=YkXT).
assert(Hx:forall k,k<=YkXT ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=YkXT ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=YkXT)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_mulmod,mod_table;cbn[Yh body].
destruct(classic(quad=shape_of m))as[Good|Bad];[destruct(quad_words m Good)as(m0&m1&m2&m3& ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Theorem YkXV F:@Yb9 F YE(Yh guestFn_u256_addmod)YkXT.
Proof.
refine(YqE F mod_table 40 _[strlit "a";strlit "b";strlit "m"]_(mod_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|m[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=YkXT);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=YkXT).
assert(Hx:forall k,k<=YkXT ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=YkXT ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=YkXT)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_addmod,mod_table;cbn[Yh body].
destruct(classic(quad=shape_of m))as[Good|Bad];[destruct(quad_words m Good)as(m0&m1&m2&m3& ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Definition YkXW:N:=YkXT+100.
Theorem YkXX F:@Yb9 F YE(Yh guestFn_fn_mul)YkXW.
Proof.
refine(YqE F[(strlit "u256_mulmod",Yfl YkXT)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(Yu8 F _ _ _ _ _ YkXN(YkXU F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_fn_mul;cbn[Yh body].
wwalk;unfold after,YkXW in*;try lia.
Qed.
End QdJY.
Module QdJZ.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY Qmj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma shift_decl:Yk4(strlit "nlz32") [(strlit "x",One)] (Yh guestFn_nlz32)One.
Proof. look_up. Qed.
Lemma big_decl:Yk4(strlit "bn_divmnu") [(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "un",One);(strlit "vn",One)] (Yh guestFn_bn_divmnu)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition down_state(E:env)x c top(l:env) (_:world) (a:N):Prop:=exists i,i<=512/\l=upd x(ValWord(n2w i))E/\a+c*i<=top.
Definition down_with(E:env)x y c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=513/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*i<=top.
Definition up_state(E:env)x m c top(l:env) (_:world) (a:N):Prop:=exists i,i<=m/\l=upd x(ValWord(n2w i))E/\a+c*(m-i)<=top.
Lemma more_left i:i<wrap ->(if word_cmp Lower(n2w 0) (n2w i:word 64)then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<i.
Proof. intros B G;destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]. Qed.
Lemma more_up i m:i<wrap ->m<wrap ->(if word_cmp Lower(n2w i:word 64) (n2w m)then n2w 1 else n2w 0:word 64)<>n2w 0 ->i<m.
Proof. intros A B G;apply YsW in G;cbn[word_cmp]in G;rewrite YpC,!small_word in G by assumption;apply N.ltb_lt;exact G. Qed.
Definition up_with(E:env)x y m c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=m/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*(m-i)<=top.
Definition trial_state(E:env)top(l:env) (_:world) (a:N):Prop:=exists q r g,w2n q<2^32/\l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\a+60*(w2n q+(if g then 1 else 0))<=top.
Lemma trial_down(q x y:word 64):(if word_cmp Lower x(q*y)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<w2n q.
Proof.
intro G;apply YsW in G;destruct(N.eq_dec(w2n q)0)as[Z|];[|lia].
assert(q=n2w 0)as ->by(apply word_eq_w2n;exact Z);cbn[word_cmp]in G.
replace(n2w 0*y)%w with(n2w 0:word 64)in G by(rewrite<-(n2w_w2n y),word_mul_n2w,N.mul_0_l;reflexivity).
rewrite YpC in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;lia.
Qed.
Lemma one_less(q:word 64):0<w2n q ->w2n(q-n2w 1)%w=w2n q-1.
Proof. intro H;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac parts:=match goal with H:YkRO ?v|- _=>destruct H as(? & ? & -> & ?)end.
Ltac open_tracked:=match goal with|- tracked _ _ _ _ _ _ _=>refine(conj _(conj _ _));cbv beta;[try exact I| |]end.
Definition big_round:N:=257698200000.   Definition big_price:N:=513*big_round+250000.
Ltac fin Hx:=try(apply Hx;unfold after,big_price,big_round in*;lia).
Ltac fields:=progress(repeat match goal with|-context[EL ?i(?x::?l)]=>let v:=eval lazy in(EL i(x::l))in change(EL i(x::l))with v end);cbv iota beta.
Section Steps.
Variables(T:specs) (d:nat).
Definition kept p e w a kx kb kn kr:Prop:=vc T(goes T d)p e w a kx kb kn kr.
Lemma kept_goes p e w a kx kb kn kr:match p with While _ _=>False|_=>True end ->kept p e w a kx kb kn kr ->goes T(Datatypes.S d)p e w a kx kb kn kr.
Proof. intros N0 H;destruct p;try contradiction N0;exact H. Qed.
Lemma kept_seq p q e w a kx kb kn kr:kept p e w(after a(pcost(Seq p q)))kx kb(fun l w a=>kept q l w a kx kb kn kr)kr ->kept(Seq p q)e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_dec x sh t q e w a kx kb kn kr:kx(after a(pcost(Dec x sh t q))) ->ev e w t(fun v=>kept q((x,v)::e)w(after a(pcost(Dec x sh t q)))kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr) ->kept(Dec x sh t q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_if t p q e w a kx kb kn kr:kx(after a(pcost(If t p q))) ->ev e w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept p e w(after a(pcost(If t p q)))kx kb kn kr) /\(c=n2w 0 ->kept q e w(after a(pcost(If t p q)))kx kb kn kr))) ->kept(If t p q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_open p e w a kx kb kn kr:vc T(goes T d)p e w a kx kb kn kr ->kept p e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_turn t q I l w a(kx:N ->Prop) (kn:env ->world ->N ->Prop)kr:kx(after a(pcost(While t q))) ->ev l w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept q l w(after a(pcost(While t q)))kx kn I kr) /\(c=n2w 0 ->kn l w(after a(pcost(While t q)))))) ->turn T(goes T d)t q I l w a kx kn kr.
Proof. exact(fun A B=>conj A B). Qed.
End Steps.
Global Opaque kept.
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,big_round in*;lia|reduce;split;intro G].
Ltac one_step:=lazymatch goal with| |- goes _ _(While _ _)_ _ _ _ _ _ _=>fail| |- goes _ _ _ _ _ _ _ _ _ _=>apply kept_goes;[exact I|] | |- kept _ _(While _ _)_ _ _ _ _ _ _=>apply kept_open;cbn[vc] | |- kept _ _ ?p _ _ _ _ _ _ _=>first[apply kept_seq|apply kept_dec|apply kept_if|apply kept_open];reduce end.
Ltac downs:=match goal with|-context[(n2w ?i-n2w 1)%w]=>rewrite(YkRR i)by(unfold wrap;lia)end.
Ltac lwalk:=repeat first[exact I|parts|downs|progress intros|progress values|shifts|fields|open_tracked|unknown|one_step|match goal with|- _/\ _=>split end].
Lemma span_word m n:n<=m ->m<=512 ->(n2w m-n2w n+n2w 1:word 64)%w=n2w(m-n+1).
Proof. intros A B;apply word_eq_w2n;rewrite sum_value;rewrite ?sub_value;rewrite ?small_word;unfold wrap;try lia;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Definition big_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _)]=>0<w2n n/\w2n n<=w2n m/\w2n m<=512|_=>False end.
Definition big_table:specs:=[(strlit "div64by32",tracked three_words 4000(fun _ _ v _=>YkRO v));(strlit "nlz32",Yfl 200)].
Lemma fixed_low F f n m ps body sh:Yk4 f ps body sh ->Yamz f=Some m ->m<=n ->@spec_ok F f(Yfl n).
Proof.
intros D P Le;refine(Yu8 F f ps body sh n D _);intros s r t k M E Nt W;pose proof(@Yan0 F _ _ _ _ _ D P s r t k M E Nt W);lia.
Qed.
Lemma big_table_ok F:@specs_ok F big_table.
Proof. apply specs_cons;[apply YkRT|apply specs_cons;[|apply specs_nil]]. apply(fixed_low F _ 200 79 _ _ _ shift_decl);[vm_compute;reflexivity|vm_compute;discriminate]. Qed.
Lemma plus_one i:(n2w i+n2w 1:word 64)%w=n2w(i+1).
Proof. apply word_add_n2w. Qed.
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]end.
Theorem big_spec F:@spec_ok F(strlit "bn_divmnu") (tracked big_args big_price(fun _ _ _ _=>True)).
Proof.
apply(body_ok F big_table 40 _ _ _ _ _(big_table_ok F)big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[q]|?|? ?] [|[[r]|?|? ?] [|[[u]|?|? ?] [|[[m]|?|? ?] [|[[v]|?|? ?] [|[[n]|?|? ?] [|[[un]|?|? ?] [|[[vn]|?|? ?] [|? ?]]]]]]]]];try discriminate Sh;clear Sh;destruct Few as(N1&NM&Mx).
assert(Hr':forall v w' k,k<=big_price ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,big_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
- lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(down_state l(strlit "i")100 60000))end.
{ exists(n-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u1 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(down_state l(strlit "i")100 120000))end.
{ exists(m-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear i Le a Pay;intros l u2 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(down_with l(strlit "j") (strlit "i")big_round(513*big_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+big_round<=513*big_round+130000)by(unfold big_round in*;lia).
assert(Hx':forall k,k<=a+big_round ->kx k)by(intros;apply Hx;unfold big_price,big_round in*;lia).
lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(trial_state l(a+257698043000)))end.
1,3:do 2 eexists;exists true;split;[|split;[reflexivity|]];[first[assumption|reflexivity]|];cbv iota;unfold after;first[change(w2n(n2w 4294967295:word 64))with 4294967295;lia|match goal with H:w2n ?x<2^32|-context[w2n ?x]=>change(2^32)with 4294967296 in H;lia end].
all:intros l u4 b(qh&rh&g&Small& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try match goal with|L:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- trial_state _ _ _ _ _=>apply trial_down in L;pose proof(one_less x L)as Q1;do 2 eexists;exists true;split;[|split;[reflexivity|]];rewrite Q1;[|unfold after];change(2^32)with 4294967296 in*;cbv iota in*;lia| |- trial_state _ _ _ _ _=>do 2 eexists;exists false;split;[|split;[reflexivity|]];[assumption|unfold after;cbv iota in*;lia]end.
  all:assert(Cost':b<=a+257698043000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(up_with l(strlit "i") (strlit "k")n 100(a+257698100000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_up i1).
  all:assert(Cost1':c<=a+257698100000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(up_with l(strlit "i") (strlit "k")n 100(a+257698160000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+257698160000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(up_state l(strlit "j")513 60(513*big_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(up_state l(strlit "i")n 100(513*big_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
Qed.
End QdJZ.
Module QdJa.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QbQ Qa5U Qfb QdJH Qik QdJZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition row_spec(args:list rng) (c:N) (out:rng):spec:=fun vs w kx kr=>List.Forall2 ranged args vs/\(forall k,k<=c ->kx k) /\forall v w' k,k<=c ->ranged out v ->kr v w' k.
Lemma YkXY F f args c out:row_ok F f args(c,out) ->@spec_ok F f(row_spec args c out).
Proof.
intros R ps body sh D s w vs kx kr M W L Sh(A&Hx&Hr)r t k E Nt K.
destruct(R ps body sh D s vs M L Sh A r t k E Nt K)as[Le Out];cbn[fst snd]in Le,Out.
destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEl|exact(Hr _ _ _ Le(Out _ eq_refl))].
Qed.
Lemma YkXZ F f args c out:@spec_ok F f(row_spec args c out) ->row_ok F f args(c,out).
Proof.
intros R ps body sh D s vs M L Sh A r t k E Nt K;cbn[fst snd].
pose proof(R ps body sh D s _ vs(fun k=>k<=c) (fun v _ k=>k<=c/\ranged out v)M(YEl F s)L Sh(conj A(conj(fun k H=>H) (fun v _ k H O=>conj H O)))r t k E Nt K)as Q.
destruct r as[[]|];try(split;[exact Q|intros v1 X;discriminate X]).
destruct Q as(w' &_&Le&O);split;[exact Le|intros v0 X;injection X as<-;exact O].
Qed.
  Definition length_state:state2:=take trial_text(YK1,[]) (Row 600 "digits_len" [top;(0,512)]).
Lemma YkXa F:good F(YK1,[]).
Proof. split;[exact(@Yas2 F)|constructor]. Qed.
Lemma YkXb F:good F length_state.
Proof. unfold length_state;apply take_good;[apply trial_text_ok|apply YkXa]. Qed.
Definition length_price:N:=11271.
Example YkXc:snd length_state=[(strlit "digits_len",([top;(0,512)],(length_price,(0,512))))].
Proof. vm_compute;reflexivity. Qed.
Definition copy_price:N:=Eval vm_compute in match YaN YK1(strlit "memcpy")with Some n=>n|None=>0 end.
Definition clear_price:N:=Eval vm_compute in match YaN YK1(strlit "memzero")with Some n=>n|None=>0 end.
Example leaves_checked:(YaN YK1(strlit "memcpy"),YaN YK1(strlit "memzero"))=(Some copy_price,Some clear_price).
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma YkXd:Yk4(strlit "bn_mod") [(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "r",One);(strlit "q",One);(strlit "un",One);(strlit "vn",One)] (Yh guestFn_bn_mod)One.
Proof. look_up. Qed.
Lemma copy_decl:Yk4(strlit "memcpy") [(strlit "dst",One);(strlit "src",One);(strlit "n",One)] (Yh guestFn_memcpy)One.
Proof. look_up. Qed.
Lemma clear_decl:Yk4(strlit "memzero") [(strlit "dst",One);(strlit "n",One)] (Yh guestFn_memzero)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst YK1 YaN length_state.
Definition mod_table:specs:=[(strlit "digits_len",row_spec[top;(0,512)]length_price(0,512));(strlit "memcpy",Yfl copy_price);(strlit "memzero",Yfl clear_price); (strlit "bn_divmnu",tracked big_args big_price(fun _ _ _ _=>True))].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[apply big_spec|apply specs_nil]]]].
- pose proof(proj2(YkXb F))as R;rewrite YkXc in R;exact(YkXY F _ _ _ _(List.Forall_inv R)).
- refine(Yu8 F _ _ _ _ _ copy_decl _);exact(@Yas2 F _ _ _ _ _ copy_decl(f_equal fst leaves_checked)).
- refine(Yu8 F _ _ _ _ _ clear_decl _);exact(@Yas2 F _ _ _ _ _ clear_decl(f_equal snd leaves_checked)).
Qed.
Definition mod_price:N:=big_price+copy_price+clear_price+length_price+1000.
Definition mod_args:list rng:=[top;(0,512);top;(1,512);top;top;top;top].
Lemma YkXe a b n:inside(a,b)n ->a<=b ->a<=n<=b.
Proof. unfold inside;cbn[fst snd];intros H L;destruct(N.leb_spec a b);[exact H|lia]. Qed.
End QdJa.
Module QdJb.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 QDY QbQ Qa5U Qfb QdJH Qik QdJZ QdJa.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YK1 YaN length_state.
  Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r/\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Lemma next_range a A x(r:list(panSem.v 64)):List.Forall2 ranged(a::A) (panSem.Val(Word x)::r) ->inside a(w2n x) /\List.Forall2 ranged A r.
Proof. intro H;inversion H as[|? ? ? ? P Q];split;[exact P|exact Q]. Qed.
Theorem bn_mod_spec F:@spec_ok F(strlit "bn_mod") (row_spec mod_args mod_price top).
Proof.
apply(body_ok F mod_table 40 _ _ _ _ _(mod_table_ok F)YkXd eq_refl).
intros vs w kx kr Sh(A&Hx&Hr);unfold mod_args in A.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(u&v1& -> &S1);destruct(next_word _ _ S1)as(m&v2& -> &S2);destruct(next_word _ _ S2)as(v&v3& -> &S3);destruct(next_word _ _ S3)as(n&v4& -> &S4);destruct(next_word _ _ S4)as(r&v5& -> &S5);destruct(next_word _ _ S5)as(q&v6& -> &S6);destruct(next_word _ _ S6)as(un&v7& -> &S7);destruct(next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
(destruct(next_range _ _ _ _ A)as[_ A1];destruct(next_range _ _ _ _ A1)as[M1 A2];destruct(next_range _ _ _ _ A2)as[_ A3];destruct(next_range _ _ _ _ A3)as[N1 _];clear A A1 A2 A3).
(apply YkXe in M1;[|lia];apply YkXe in N1;[|lia]).
assert(Hr':forall v w' k,k<=mod_price ->kr v w' k)by(intros;apply Hr;[assumption|apply top_all]);clear Hr;rename Hr' into Hr.
unfold guestFn_bn_mod,mod_table;cbn[Yh body].
Ltac guards:=match goal with|- List.Forall2 ranged _ _=>constructor;[apply top_all|constructor;[apply inside_of;cbn[fst snd];lia|constructor]]end.
Ltac pay Hx Hr:=solve[apply Hx;unfold after,mod_price in*;lia|apply Hr;unfold after,mod_price in*;lia].
Ltac value:=match goal with|- shape_of ?v=One ->_=>destruct v as[[?]|?|? ?];intro;[|discriminate|discriminate] |H:ranged(0,512) (panSem.Val(Word _)) |- _=>apply YkXe in H;[|lia]end.
(repeat first[pay Hx Hr|guards|value|progress unfold row_spec|progress lwalk]).
  match goal with L:(if word_cmp Lower ?x n then _ else _)=n2w 0|- big_args _ _=>apply YzL in L;cbn[word_cmp]in L;rewrite YpC in L;apply N.ltb_ge in L end.
unfold big_args;lia.
Qed.
Definition mod_row:row:=(strlit "bn_mod",(mod_args,(mod_price,top))).
Lemma mod_row_fine F:row_fine F mod_row.
Proof. exact(YkXZ F _ _ _ _(bn_mod_spec F)). Qed.
Definition sharp_plan:list step:=[Row 2 "bit_length64" [top];Row 10 "u256_bit_length" [top];Row 2 "bit_length64" [(1,255)];Row 40 "u256_from_be" [top;(0,32)];Row 10 "min" [(32,32);(0,1024)];Row 1100 "be_top_bit" [top;(0,1024)];Row 10 "max" [(0,512);(0,512)];Row 600 "digits_len" [top;(0,256)];Row 1100 "bn_from_be" [top;(0,1024);top];Row 1100 "bn_mul" [top;(0,256);top;(0,256);top];Row 1100 "bn_to_be" [top;(0,256);top;(0,1024)];Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,1024);top];Sink 2 "pre_modexp"].
Definition sharp_state:state2:=List.fold_left(take trial_text)sharp_plan(YK1,[mod_row]).
Definition YkXf:N:=2270977039220978350.
Example sharp_checked:YaN(fst sharp_state) (strlit "pre_modexp")=Some YkXf.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma YkXg:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YkXh {F}:@Yb9 F YE(Yh guestFn_pre_modexp)YkXf.
Proof.
assert(G:good F sharp_state).
{ unfold sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Yas2 F)|constructor;[exact(mod_row_fine F)|constructor]]. }
exact(proj1 G _ _ _ _ _ YkXg sharp_checked).
Qed.
End QdJb.
Module QdJc.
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
Import QaR Qe9 QU Qaz QbZ Qap QT QN QQ Qbt QJ Qbf QdY Qfb Qpu QJB QHI Qik QJh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26.
Import lemmas.
Import Qa1y Qa26 Qj4 Qft QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5J Qbt Qa2s QkH Qga.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition low_carry(w:word 64):Prop:=w2n w<2^32.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-2^32<=w2n w.
Lemma YkXi a b:a<=N.lor a b.
Proof. apply N.ldiff_le;apply N.bits_inj;intro n;rewrite N.ldiff_spec,N.lor_spec,N.bits_0;destruct(N.testbit a n),(N.testbit b n);reflexivity. Qed.
Lemma YkXj(w:word 64):small_carry(word_asr w 32).
Proof.
assert(L:w2n(word_lsr w 32)<2^32).
{ pose proof(w2n_lt w)as B;change(dimword 64)with(2^64)in B;rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;change(2^32*2^32)with(2^64);exact B. }
unfold word_asr;destruct(word_msb w);[right|left;exact L].
rewrite YkV2;change(w2n(word_lsl word_T(dimindex 64-N.min 32(dimindex 64)):word 64))with(2^64-2^32);apply YkXi.
Qed.
Section Loops.
Context {F:Type}.
  Definition held neg(s:state 64 F)n:=mapped s/\exists a b c d w,Yi0 s r_key[a;b;c;d] /\Ya s c_key w/\n=1+Y7x neg w(limbs_value[a;b;c;d]).
Lemma YkXk neg(s u:state 64 F)n v:held neg s n ->eval s(YZx neg)=Some(ValWord v) ->v<>n2w 0 ->evaluate(YHf neg,dec_clock s)=(None,u) ->exists m,m<n/\held neg u m.
Proof.
intros(M&a&b&c&d&cw&R&C& ->)G Nz E;destruct(Yaqi _ _ _ G Nz)as(w&W&Pos).
assert(cw=w)as ->by(unfold Ya in C,W;rewrite C in W;now injection W).
assert(D:exists i j k' l w',Yi0 u r_key[i;j;k';l] /\Ya u c_key w' /\Y7x neg w' (limbs_value[i;j;k';l])<Y7x neg w(limbs_value[a;b;c;d])).
{ destruct neg;[exact(Yaqb(dec_clock s)u _ _ _ _ _(proj1 M)R W Pos E)|exact(Yaqe(dec_clock s)u _ _ _ _ _(proj1 M)R W Pos E)]. }
destruct D as(i&j&k' &l&w' &Rt&Wt&Lt);exists(1+Y7x neg w' (limbs_value[i;j;k';l]));split;[lia|].
split;[exact(YI _ _ _ _ E(M:mapped(dec_clock s)))|do 5 eexists;eauto].
Qed.
Lemma YkXl neg price n(s:state 64 F)r t k:@Yb9 F YE(YHf neg)price ->held neg s n ->let loop:=While(YZx neg) (YHf neg)in evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YE loop s=Some k ->k<=YE loop+(YE loop+price)*n.
Proof.
intros Paid H loop E Ok W;refine(Yn7 YE _ _(held neg)price _ n s r t H E Ok k W).
intros st m v out u I G Nz Clock Run Good;split;[intro h;exact(Paid(dec_clock st)out u h(proj1 I)Run Good)|].
destruct out as[out|].
- destruct out;try(destruct I as(_&a&b&c&d&w&_&_& ->);lia).
exfalso;apply(YE4(YHf neg)ltac:(destruct neg;reflexivity)_ _ Run).
- exact(YkXk neg st u m v I G Nz Run).
Qed.
  Lemma YkXm(s:state 64 F)w:Ya s c_key w ->eval s(YZx true)=Some(ValWord(if 2^63<=?w2n w then n2w 1 else n2w 0)).
Proof.
intro C;cbn[YZx eval];unfold Ya in C;rewrite C;change(Some(ValWord(if word_lt w(n2w 0)then n2w 1 else n2w 0))=Some(ValWord(if 2^63<=?w2n w then n2w 1 else n2w 0:word 64))).
assert(L:word_lt w(n2w 0)=(2^63<=?w2n w)).
{ pose proof(WORD_LT w(n2w 0))as L;rewrite !word_msb_w2n in L;change(INT_MIN 64)with(2^63)in L;change(w2n(n2w 0:word 64))with 0 in L;change(2^63<=?0)with false in L.
destruct(2^63<=?w2n w),(word_lt w(n2w 0));try reflexivity;exfalso.
- assert(X:false=true)by(apply(proj2 L);right;split;[reflexivity|intro H;discriminate H]);discriminate X.
- destruct(proj1 L eq_refl)as[(_&H)|(H&_)];[lia|discriminate H]. }
rewrite L;destruct(2^63<=?w2n w);reflexivity.
Qed.
Lemma YkXn neg(s t:state 64 F):evaluate(YHf neg,s)<>(Some panSem.Break,t).
Proof.
assert(Call0:forall dst f args(s0 t0:state 64 F),evaluate(panLang.Call(Some(dst,None))f args,s0)<>(Some panSem.Break,t0)).
{ intros dst f args s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock s0=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct dst as[[k x]|];[destruct(is_valid_value _ _ _ _)|];discriminate E. }
assert(Set0:forall k x e(s0 t0:state 64 F),evaluate(Assign k x e,s0)<>(Some panSem.Break,t0)).
{ intros k x e s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s0 e);[destruct(is_valid_value _ _ _ _)|];discriminate E. }
assert(Seq0:forall p q,(forall s0 t0:state 64 F,evaluate(p,s0)<>(Some panSem.Break,t0)) ->(forall s0 t0:state 64 F,evaluate(q,s0)<>(Some panSem.Break,t0)) ->forall s0 t0:state 64 F,evaluate(Seq p q,s0)<>(Some panSem.Break,t0)).
{ intros p q P Q s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p,s0))as[[r|]u]eqn:Ep;[injection E as ->_;exact(P _ _ Ep)|exact(Q _ _ E)]. }
assert(Dec0:forall x sh f args q,(forall s0 t0:state 64 F,evaluate(q,s0)<>(Some panSem.Break,t0)) ->forall s0 t0:state 64 F,evaluate(DecCall x sh f args q,s0)<>(Some panSem.Break,t0)).
{ intros x sh f args q Q s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh0]]|];[|discriminate E].
destruct(clock s0=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(q,_))as[o z]eqn:Eq;injection E as ->_;exact(Q _ _ Eq). }
destruct neg;apply Dec0;repeat first[apply Seq0|apply Call0|apply Set0].
Qed.
  Lemma YkXo neg:forall n(s t:state 64 F),held neg s n ->evaluate(While(YZx neg) (YHf neg),s)=(None,t) ->exists m,m<=n/\held neg t m/\eval t(YZx neg)=Some(ValWord(n2w 0)).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t H E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s(YZx neg))as[[[w]|?|? ?]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
{ apply bool_decide_spec in Z;subst w;injection E as<-;exists n;split;[apply N.le_refl|split;assumption]. }
assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
destruct(clock s=?0);[discriminate E|].
destruct(evaluate(YHf neg,dec_clock s))as[[r|]u]eqn:Run;[destruct r;try discriminate E|].
- exfalso;exact(YkXn neg _ _ Run).
- exfalso;exact(YE4(YHf neg)ltac:(destruct neg;reflexivity)_ _ Run).
- destruct(YkXk neg s u n w H G Nz Run)as(m&Lt&Hm);destruct(IH m Lt u t Hm E)as(m' &Le&Ht&Gt);exists m';split;[lia|split;assumption].
Qed.
Definition carry_rounds:N:=2*2^32+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Yb9 F YE(YHf true)p1 ->@Yb9 F YE(YHf false)p2 ->@Yb9 F YE rest p3 ->mapped s ->Yi0 s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->let L1:=While(YZx true) (YHf true)in let L2:=While(YZx false) (YHf false)in let q:=Seq L1(Seq L2 rest)in forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YE q s=Some k ->k<=2+(YE L1+(YE L1+p1)*carry_rounds)+(YE L2+(YE L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YE L1 s=Some j ->j<=YE L1+(YE L1+p1)*carry_rounds/\ (r1=None ->mapped u/\exists a' b' c' d' w',Yi0 u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<2^32)).
{ intros r1 u j E1 N1 W1;pose proof(YkXm s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=2^32)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y7x true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y7x true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y7x,carry_rounds,YaQC;destruct(_<? _);lia).
split;[pose proof(YkXl true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(YkXo true _ s u H E1)as(m&Le& (Mu&a' &b' &c' &d' &w' &R' &C' &Eq) &Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(YkXm u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y7x,debt in Le;change radix with(2^64)in Le;unfold YaQC in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_<? _)in Le;destruct(_<? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite YaS in W1;cbn[work_layer]in W1;unfold Yan in W1;rewrite G in W1.
injection E1' as<- <-;cbn in W1;injection W1 as<-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite YaS in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite<-?YaS in W;destruct(YaC YE L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as<-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu&a' &b' &c' &d' &w' &R' &C' &Lw);clear Next.
destruct(YaC YE(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite YaS in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YE L2+(YE L2+p2)*carry_rounds)+p3).
{ rewrite<-N.add_assoc;refine(QqJ.YGq L2 rest(YE L2+(YE L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y7x false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y7x false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y7x,carry_rounds,YaQD;destruct(_<? _);lia).
pose proof(YkXl false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as<-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition YkXp es rest:prog 64:=Seq(Assign Local c_key(panLang.Shift ast.Asr(Var Local(strlit "col")) (panLang.Const(n2w 32)))) (Dec r_key Yht(panLang.RStruct es) (Seq(While(YZx true) (YHf true)) (Seq(While(YZx false) (YHf false))rest))).
Definition YkXq es rest:=match YkXp es rest with Seq a d=>1+YE a+YE d|_=>0 end.
Definition loops_cost p1 p2 p3:=2+(YE(While(YZx true) (YHf true))+(YE(While(YZx true) (YHf true))+p1)*carry_rounds)
+(YE(While(YZx false) (YHf false))+(YE(While(YZx false) (YHf false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Yb9 F YE(YHf true)p1 ->@Yb9 F YE(YHf false)p2 ->@Yb9 F YE rest p3 -> @Yb9 F YE(YkXp es rest) (YkXq es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s r t k M E Nt W;unfold YkXp in E,W;set(q:=Seq(While(YZx true) (YHf true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key Yht(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite YaS in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YE A s=Some x/\x=YE A)by(destruct(YaC YE A s)as[x X];exists x;split;[exact X|];rewrite YaS in X;cbn in X;injection X as<-;reflexivity).
destruct Ka as(x&X& ->);pose proof X as X';rewrite YaS in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as<- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in*.
assert(Mu:mapped u)by exact M.
destruct(YaC YE D u)as[d Hd];assert(Kj:k=1+(YE A+d)).
{ pose proof Hd as Hd';rewrite YaS in Hd';rewrite X' in W;assert(Ww:YiK(YE(Seq A D)) (YnW(Some(YE A)) (work_layer YE(source_work YE)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as<-;reflexivity. }
assert(Ld:d<=YE D+loops_cost p1 p2 p3);[|change(YkXq es rest)with(1+YE A+YE D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaS in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as<- <-;apply Qfb.paid_eq in Hd;change(YE(Dec r_key Yht(panLang.RStruct es)q))with(YE D)in Hd;clear -Hd;lia].
destruct(bool_decide(Yht=shape_of v))eqn:Sv;[|injection E as<- <-;apply Qfb.paid_eq in Hd;change(YE(Dec r_key Yht(panLang.RStruct es)q))with(YE D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(Qh0.YFO v(eq_sym Sv))as(a&b&c&d0& ->).
change(set_locals(locals u|+ (r_key,Qft.quad a b c d0))u)with(set_var r_key(Qft.quad a b c d0)u)in E,Hd;destruct(evaluate(q,set_var r_key(Qft.quad a b c d0)u))as[o z]eqn:Eq;injection E as<- _.
destruct(YaC YE q(set_var r_key(Qft.quad a b c d0)u))as[h Hh].
assert(Kh:d=YE D+h)by(pose proof Hh as Hh';rewrite YaS in Hh';rewrite Hh' in Hd;apply Qfb.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(YkXj w)o z h Eq Nt Hh).
- exact Mu.
- unfold Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as<- <-;injection E as<- <-;rewrite X' in W;change(YiK(YE(Seq A D)) (Some(YE A))=Some k)in W;change(YkXq es rest)with(1+YE A+YE D);assert(Kk:k=1+YE A)by(injection W as<-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition YkXr d:prog 64:=let p:=Yh d in suffix_at(Nat.pred(YaWd p))p.
Definition YkXs d:list(exp 64):=match YkXr d with Seq _(Dec _ _(panLang.RStruct es)_)=>es|_=>[]end.
Definition YkXt d:prog 64:=match YkXr d with Seq _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Lemma YkXu:YkXr guestFn_p256_fp_mul=YkXp(YkXs guestFn_p256_fp_mul) (YkXt guestFn_p256_fp_mul). Proof. reflexivity. Qed.
Lemma YkXv:YkXr guestFn_p256_fp_sqr=YkXp(YkXs guestFn_p256_fp_sqr) (YkXt guestFn_p256_fp_sqr). Proof. reflexivity. Qed.
Definition carry_quote c d:=match prefix_price c(Nat.pred(YaWd(Yh d))) (Yh d),Ydp c(YHf true),Ydp c(YHf false),Ydp c(YkXt d)with|Some a,Some p1,Some p2,Some p3=>Some(a+(YkXq(YkXs d) (YkXt d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Yds F c ->YkXr d=YkXp(YkXs d) (YkXt d) ->carry_quote c d=Some n ->@Yb9 F YE(Yh d)n.
Proof.
intros Env Sh;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(Ydp c(YHf true))as[p1|]eqn:Q1;[|discriminate];destruct(Ydp c(YHf false))as[p2|]eqn:Q2;[|discriminate];destruct(Ydp c(YkXt d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
apply(@prefix_price_sound F c Env _ _ _ A);change(suffix_at(Nat.pred(YaWd(Yh d))) (Yh d))with(YkXr d);rewrite Sh.
exact(carry_tail_price _ _ p1 p2 p3(@Yeg F c Env _ _ Q1) (@Yeg F c Env _ _ Q2) (@Yeg F c Env _ _ Q3)).
Qed.
End QdJc.
Module QmW.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QN QT Qbf QbQ Qmf Qa5K Q7i QdY Qfb QxI QrO QdJU QdJT QdJX QdJY QdJb QdJc.
Open Scope N_scope.
  Definition YkXw:N:=2121713847054.
Definition YkXx:N:=2121713846756.
Definition YkXy(o:option N) (k:N):bool:=match o with Some n=>n=?k|None=>false end.
Lemma YkXz:YkXy(carry_quote(YaN Yaqn)guestFn_p256_fp_mul)YkXw=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkY0:YkXy(carry_quote(YaN Yaqn)guestFn_p256_fp_sqr)YkXx=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkY1 {F}:@Yds F(YaN Yaqn).
Proof. unfold Yaqn;apply Qmf.YKD,Qa2m.YaW9. Qed.
Lemma YkY2 F c d k:@Yds F c ->YkXr d=YkXp(YkXs d) (YkXt d) ->YkXy(carry_quote c d)k=true ->@Yb9 F YE(Yh d)k.
Proof.
intros E T Q;destruct(carry_quote c d)as[n|]eqn:C;[|discriminate Q];apply N.eqb_eq in Q;subst n;exact(carry_quote_sound F c d k E T C).
Qed.
Theorem YkY3 F:@Yb9 F YE(Yh guestFn_p256_fp_mul)YkXw.
Proof. exact(YkY2 F _ _ _ YkY1 YkXu YkXz). Qed.
Theorem YkY4 F:@Yb9 F YE(Yh guestFn_p256_fp_sqr)YkXx.
Proof. exact(YkY2 F _ _ _ YkY1 YkXv YkY0). Qed.
Definition fact(f:string) (n:N):mlstring*N:=(strlit f,n).
Definition YkY5:list(mlstring*N):=[fact "keccak256" 3322741437784;fact "frame_open" 5856480364847;fact "u256_mod" 4380867042020;fact "u256_mulmod" 4380867062020;fact "u256_addmod" 4380867062020;fact "fn_mul" 4380867062120;fact "p256_fp_mul" 2121713847054;fact "p256_fp_sqr" 2121713846756;fact "pre_alt_bn128_pairing_check" 1464665194170740573;fact "pre_alt_bn128_add" 97357413;fact "pre_alt_bn128_mul" 237851970;fact "pre_modexp" 2270977039220978350;fact "pre_bls_g1_add" 325676997;fact "pre_bls_g1_msm" 27516779231976984;fact "pre_bls_g2_add" 326244772;fact "pre_bls_g2_msm" 44941879462507839;fact "pre_bls_pairing" 88251401443984480;fact "pre_bls_map_fp_to_g1" 349605277;fact "pre_bls_map_fp2_to_g2" 876196812;fact "pre_kzg_point_evaluation" 2797778455].
Lemma YbqP:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)).
Proof. vm_compute;reflexivity. Qed.
Section Facts.
Context {F:Type}.
Lemma named f p0 n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p0 ->@Yb9 F YE p0 n ->@YPU F(fact f n).
Proof. intros D B ps p sh E;cbn[fact fst snd]in*;rewrite E in D;cbn in D;injection D as<-;exact B. Qed.
Lemma YkY6:@Yb9 F YE(Yh guestFn_keccak256)YkWe.
Proof. rewrite<-QrO.sharp_checked;exact(YkWd F). Qed.
Local Opaque YaN Yi evaluate.
Lemma open_value:@Yb9 F YE(Yh guestFn_frame_open)5856480364847.
Proof. exact(YahZ _ _ _ _ _ YbqP(f_equal snd checked_constructor_prices)). Qed.
Lemma YkY7:@YPU F(fact "keccak256" 3322741437784).
Proof. refine(named "keccak256" (Yh guestFn_keccak256)_ _ _);[vm_compute;reflexivity|exact YkY6]. Qed.
Lemma YkY8:@YPU F(fact "frame_open" 5856480364847).
Proof. refine(named "frame_open" (Yh guestFn_frame_open)_ _ _);[vm_compute;reflexivity|exact open_value]. Qed.
Lemma YkY9:@YPU F(fact "u256_mod" 4380867042020).
Proof. refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(YkXS F)]. Qed.
Lemma YkYA:@YPU F(fact "u256_mulmod" 4380867062020).
Proof. refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(YkXU F)]. Qed.
Lemma YkYB:@YPU F(fact "u256_addmod" 4380867062020).
Proof. refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(YkXV F)]. Qed.
Lemma YkYC:@YPU F(fact "fn_mul" 4380867062120).
Proof. refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(YkXX F)]. Qed.
Lemma YkYD:@YPU F(fact "p256_fp_mul" 2121713847054).
Proof. refine(named "p256_fp_mul" (Yh guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|exact(YkY3 F)]. Qed.
Lemma YkYE:@YPU F(fact "p256_fp_sqr" 2121713846756).
Proof. refine(named "p256_fp_sqr" (Yh guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|exact(YkY4 F)]. Qed.
Lemma YkYF:@YPU F(fact "pre_alt_bn128_pairing_check" 1464665194170740573).
Proof. refine(named "pre_alt_bn128_pairing_check" (Yh guestFn_pre_alt_bn128_pairing_check)_ _ _);[vm_compute;reflexivity|exact YkXM]. Qed.
Lemma YkYG:@YPU F(fact "pre_alt_bn128_add" 97357413).
Proof. refine(named "pre_alt_bn128_add" (Yh guestFn_pre_alt_bn128_add)_ _ _);[vm_compute;reflexivity|exact YkWj]. Qed.
Lemma YkYH:@YPU F(fact "pre_alt_bn128_mul" 237851970).
Proof. refine(named "pre_alt_bn128_mul" (Yh guestFn_pre_alt_bn128_mul)_ _ _);[vm_compute;reflexivity|exact YkWl]. Qed.
Lemma YkYI:@YPU F(fact "pre_modexp" 2270977039220978350).
Proof. refine(named "pre_modexp" (Yh guestFn_pre_modexp)_ _ _);[vm_compute;reflexivity|exact YkXh]. Qed.
Lemma YkYJ:@YPU F(fact "pre_bls_g1_add" 325676997).
Proof. refine(named "pre_bls_g1_add" (Yh guestFn_pre_bls_g1_add)_ _ _);[vm_compute;reflexivity|exact YkWn]. Qed.
Lemma YkYK:@YPU F(fact "pre_bls_g1_msm" 27516779231976984).
Proof. refine(named "pre_bls_g1_msm" (Yh guestFn_pre_bls_g1_msm)_ _ _);[vm_compute;reflexivity|exact YkWp]. Qed.
Lemma YkYL:@YPU F(fact "pre_bls_g2_add" 326244772).
Proof. refine(named "pre_bls_g2_add" (Yh guestFn_pre_bls_g2_add)_ _ _);[vm_compute;reflexivity|exact YkWr]. Qed.
Lemma YkYM:@YPU F(fact "pre_bls_g2_msm" 44941879462507839).
Proof. refine(named "pre_bls_g2_msm" (Yh guestFn_pre_bls_g2_msm)_ _ _);[vm_compute;reflexivity|exact YkWt]. Qed.
Lemma YkYN:@YPU F(fact "pre_bls_pairing" 88251401443984480).
Proof. refine(named "pre_bls_pairing" (Yh guestFn_pre_bls_pairing)_ _ _);[vm_compute;reflexivity|exact YkWv]. Qed.
Lemma YkYO:@YPU F(fact "pre_bls_map_fp_to_g1" 349605277).
Proof. refine(named "pre_bls_map_fp_to_g1" (Yh guestFn_pre_bls_map_fp_to_g1)_ _ _);[vm_compute;reflexivity|exact YkWx]. Qed.
Lemma YkYP:@YPU F(fact "pre_bls_map_fp2_to_g2" 876196812).
Proof. refine(named "pre_bls_map_fp2_to_g2" (Yh guestFn_pre_bls_map_fp2_to_g2)_ _ _);[vm_compute;reflexivity|exact YkWz]. Qed.
Lemma YkYQ:@YPU F(fact "pre_kzg_point_evaluation" 2797778455).
Proof. refine(named "pre_kzg_point_evaluation" (Yh guestFn_pre_kzg_point_evaluation)_ _ _);[vm_compute;reflexivity|exact YkX1]. Qed.
Lemma YkYR:List.Forall(@YPU F)YkY5.
Proof. exact(List.Forall_cons _ YkY7(List.Forall_cons _ YkY8(List.Forall_cons _ YkY9(List.Forall_cons _ YkYA(List.Forall_cons _ YkYB(List.Forall_cons _ YkYC(List.Forall_cons _ YkYD(List.Forall_cons _ YkYE(List.Forall_cons _ YkYF(List.Forall_cons _ YkYG(List.Forall_cons _ YkYH(List.Forall_cons _ YkYI(List.Forall_cons _ YkYJ(List.Forall_cons _ YkYK(List.Forall_cons _ YkYL(List.Forall_cons _ YkYM(List.Forall_cons _ YkYN(List.Forall_cons _ YkYO(List.Forall_cons _ YkYP(List.Forall_cons _ YkYQ(List.Forall_nil _))))))))))))))))))))). Qed.
End Facts.
End QmW.
Module Qlx.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbQ QdY Qfb QxI Qzr Qik Qga Qoe QmW.
Open Scope N_scope.
  Definition sharp_plan:list order:=[Do(Row 40 "bit_length64" [top]);Do(Row 10 "u256_bit_length" [top]);Do(Row 10 "max" [(0,256);(0,256)]);Do(Row 40 "u256_from_be" [top;(0,32)]);Do(Row 40 "is_zero_bytes" [top;(0,32)]);Do(Sink 300 "fp_reduce");Do(Sink 300 "fp_sqr");Do(Sink 300 "fp_mul");Do(Sink 300 "fp_add");Do(Sink 300 "fp_pow");Do(Sink 300 "fp_sqrt");Do(Sink 300 "fp_neg");Do(Sink 300 "secp256k1_decompress_r");Do(Sink 300 "mod_half");Do(Sink 300 "mod_sub");Do(Sink 300 "modinv_bin");Do(Sink 300 "fn_inv");Do(Sink 300 "fp_sub");Do(Sink 300 "ec_double");Do(Sink 300 "ec_add_affine");Do(Sink 300 "fp_inv");Do(Sink 300 "ec_to_affine");Do(Sink 300 "ec_mul2");Do(Sink 300 "secp256k1_recover");Do(Sink 300 "secp256k1_address_of_point");Do(Sink 300 "secp256k1_ecrecover");Do(Sink 300 "pre_ecrecover");Do(Sink 300 "blake2_g");Do(Sink 300 "blake2b_f");Do(Row 40 "blake2b_f" [(0,2^32-1);top;top;top;top;top]);Do(Sink 300 "pre_blake2f");Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify");Do(Sink 300 "pre_p256verify");Do(Sink 300 "pre_sha256");Do(Sink 300 "pre_ripemd160");Do(Sink 300 "pre_identity");Do(Sink 300 "op_addmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_from_be");Do(Sink 300 "op_keccak");Do(Sink 300 "address_to_u256");Do(Sink 300 "op_address");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_read_length");Do(Sink 300 "_rlp_validate_items_body");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "get_account");Do(Sink 300 "op_balance");Do(Sink 300 "op_origin");Do(Sink 300 "op_caller");Do(Sink 300 "op_calldataload");Do(Sink 300 "ext_code_of");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_blockhash");Do(Sink 300 "op_coinbase");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_blobhash");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_mload");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "set_storage");Do(Sink 300 "op_push");Do(Row 12 "rlp_be_len" [top]);Do(Row 12 "rlp_put_be" [top;top;(0,0)]);Do(Row 12 "rlp_put_be" [top;top;(1,1)]);Do(Row 12 "rlp_put_be" [top;top;(2,2)]);Do(Row 12 "rlp_put_be" [top;top;(3,3)]);Do(Row 12 "rlp_put_be" [top;top;(4,4)]);Do(Row 12 "rlp_put_be" [top;top;(5,5)]);Do(Row 12 "rlp_put_be" [top;top;(6,6)]);Do(Row 12 "rlp_put_be" [top;top;(7,7)]);Do(Row 12 "rlp_put_be" [top;top;(8,8)]);Merge "rlp_put_be" [top;top]0 8[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8)];Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Row 40 "rlp_encode_bytes" [top;top;(20,20)]);Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "compute_create2_contract_address");Do(Row 40 "op_push" [(0,32)]);Do(Row 20 "op_log" [(0,4)])].
Definition YkYS:list string:=[
"keccak256";"frame_open";"u256_mod";"u256_mulmod";"u256_addmod";"fn_mul";"p256_fp_mul";"p256_fp_sqr";"pre_alt_bn128_pairing_check";"pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_modexp";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp_to_g1";"pre_bls_map_fp2_to_g2";"pre_kzg_point_evaluation";"fp_reduce";"fp_sqr";"fp_mul";"fp_add";"fp_pow";"fp_sqrt";"fp_neg";"secp256k1_decompress_r";"mod_half";"mod_sub";"modinv_bin";"fn_inv";"fp_sub";"ec_double";"ec_add_affine";"fp_inv";"ec_to_affine";"ec_mul2";"secp256k1_recover";"secp256k1_address_of_point";"secp256k1_ecrecover";"pre_ecrecover";"blake2_g";"blake2b_f";"pre_blake2f";"p256_fp_reduce";"p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_ec_double";"p256_ec_add_affine";"p256_ec_mul2";"p256_verify";"pre_p256verify";"pre_sha256";"pre_ripemd160";"pre_identity";"op_addmod";"op_mulmod";"u256_exp";"op_exp";"u256_from_be";"op_keccak";"address_to_u256";"op_address";"ws_account_leaf";"rlp_read_length";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"op_balance";"op_origin";"op_caller";"op_calldataload";"ext_code_of";"op_extcodesize";"op_extcodecopy";"op_extcodehash";"op_blockhash";"op_coinbase";"op_prevrandao";"op_selfbalance";"op_blobhash";"calculate_blob_gas_price";"op_blobbasefee";"op_mload";"ws_storage_root_of";"set_storage";"op_push";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"compute_contract_address";"is_account_alive";"ws_account_has_storage";"account_has_storage";"account_deployable";"is_zero_bytes";"precompile_index";"calculate_delegation_cost";"compute_create2_contract_address"].
Definition planned:state2:=List.fold_left(YkWL trial_text)sharp_plan(YkW1 YkY5,[]).
Definition YkYT:list N:=Eval vm_compute in List.map(fun f=>match YaN(fst planned) (strlit f)with Some n=>n|None=>0 end)YkYS.
Definition YkYU:list(mlstring*N):=List.combine(List.map strlit YkYS)YkYT.
Definition sharp_rows:list row:=Eval vm_compute in snd planned.
Definition Y8G(m:mlstring ->option N) (a:mlstring*N):bool:=match m(fst a)with Some n=>n=?snd a|None=>false end.
Definition kept(m:mlstring ->option N) (R:list row) (P:list(mlstring*N)) (T:list row):bool:=andb(List.forallb(Y8G m)P) (list_eqb YkW9 R T).
Lemma YkYV:kept(YaN(fst planned)) (snd planned)YkYU sharp_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkYW F r P T:good F r ->kept(YaN(fst r)) (snd r)P T=true ->List.Forall(@YPU F)P/\List.Forall(row_fine F)T.
Proof.
intros[Env All]K;apply andb_true_iff in K as[A B];apply(YkWB _ row_same)in B;subst T;split;[|exact All].
apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)A a Ia)as C;unfold Y8G in C.
destruct(YaN(fst r) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Local Opaque sharp_plan YkW1.
Lemma YkYX F:good F planned.
Proof. unfold planned;apply(YkWN F _ _ _(trial_text_ok F));split;[exact(YkW3 _ YkYR)|exact(List.Forall_nil _)]. Qed.
Theorem YkYY F:List.Forall(@YPU F)YkYU.
Proof. exact(proj1(YkYW F _ _ _(YkYX F)YkYV)). Qed.
Theorem YP5 F:List.Forall(row_fine F)sharp_rows.
Proof. exact(proj2(YkYW F _ _ _(YkYX F)YkYV)). Qed.
End Qlx.
Module QdJd.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY Qs5 QBG QB4 QDY QES QdJ8 Qbf Qpn QdJB QdIm QbQ QfP Qa4y QyA QJ Qi2.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YkYZ:=capped_prices|+ (strlit "u256_div",YkRx) |+ (strlit "taylor_exponential",YkSE).
Definition YkYa:=List.map strlit["tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item";"tx_list_item";"decode_access_list";"decode_blob_hashes";"decode_authorizations";"decode_transaction_rlp";"decode_transaction";"tx_is_blob";
"calculate_blob_gas_price";"calculate_excess_blob_gas";"check_gas_limit";"calculate_base_fee_per_gas";"header_hash";"validate_header"].
Definition YkYb:=List.fold_left YkOG YkYa YkYZ.
Lemma YkYc:Yk4(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yh guestFn_taylor_exponential)quad.
Proof. look_up. Qed.
Lemma YkYd F:@Yds F(YaN YkYb).
Proof.
unfold YkYb;apply YkOJ;unfold YkYZ.
refine(YlM _ _ _ _ _ _ _ YkYc(YkSF F)).
refine(YlM _ _ _ _ _ _ _ Ya2X(YkRy F)).
exact(capped_prices_sound F).
Qed.
Definition row_price:N:=56341126927409727819588448997034420583729840468612188.
Example row_checked:YmK(YaN YkYb)1(snd YamX)=Some row_price.
Proof. vm_compute;reflexivity. Qed.
Definition YkYe:N:=109530524002835908756503959249853264059599998943990637997159467.
Definition header_price:N:=82987632264943605647606226640311.
Local Opaque YkYb.
Lemma row_work F:@Yb9 F YE(snd YamX)row_price.
Proof. exact(Y9J _ 1(YkYd F)_ _ row_checked). Qed.
Definition YkYf f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some YkYe else if bool_decide(f=strlit "validate_header")then Some header_price else Yc3B f.
Definition YkYg:N:=4975575380680476856083435321677240213820247963648982070747286386969.
Local Opaque YkYf.
Local Transparent YkYf.
Local Opaque YkYf YkYg.
  Import Qgf.
End QdJd.
Module QdJe.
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
Import QaR Qe9 QU Qaz QbZ Qap QT QN QQ Qbt QfC QdY Qs5 QBG QB4 QDY QES QdJ8 QdJA QdIm QbQ Qa0B QJ Qi2 QdJd QrO QqJ QaHR QaHQ QbB Qbe QaHN QaO QaHT QaHS QaHU QaHO QxN Qmv QaHG Qb4 QaEZ QaEa QaHV Qbf Qpn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition header_table:=List.fold_left YkOG(List.map strlit["hdr_raw_field";"hdr_uint_field";"hdr_bytes_field";"hdr_word_field";"hdr_u256_field";"decode_header";"header_hash";"validate_header"]) (YkYb|+ (strlit "keccak256",sharp_most)).
Lemma YkYh:Yk4(strlit "keccak256") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_keccak256)One.
Proof. look_up. Qed.
Lemma YkYi F:@Yds F(YaN header_table).
Proof.
unfold header_table;apply YkOJ.
exact(YlM _ _ _ _ _ _(YkYd F)YkYh(YkWd F)).
Qed.
Definition step_price:N:=4980625628067429749485.
Definition YkYj:N:=1088673528209.
Definition row_price:N:=54960859726360.
Example header_quotes:Ydp(YaN header_table)Yc2F=Some step_price/\Ydp(YaN header_table)Yc2c=Some YkYj/\ Ydp(YaN header_table) (snd Yzs)=Some row_price/\YaN header_table(strlit "htab_new")=Some 441.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque header_table.
Lemma quoted F p n:Ydp(YaN header_table)p=Some n ->@Yb9 F YE p n.
Proof. exact(Yeg _(YkYi F)p n). Qed.
Definition YkYk:N:=1+(Yc2o Yc2k+(1+(Yc2h Yc2c YkYj 255+Yc2o Yc2l))).
Definition parse_grade:N:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Yc2h Yc2F step_price 256+YkYk)).
Lemma YkYl {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->Qb4.Ybr s Yc2Y YkYk.
Proof.
intros M N Cap;rewrite header_links_exact;unfold YkYk;apply YxV.
- exact(fun r t k=>@Yc2n F Yc2k(Yc2o Yc2k)eq_refl s r t k M).
- intros u Assigned;destruct(YcZ _ _ _ _ Assigned)as(w&V& ->);injection V as<-.
eapply YGq;[exact M| |exact(@Yc2n F Yc2l(Yc2o Yc2l)eq_refl)].
intros r t k E Good W;destruct header_step_counters as(_&_&Inc&Stay).
eapply N.le_trans;[exact(Yc2i _ _ Inc Stay(quoted F _ _(proj1(proj2 header_quotes))) (set_var(strlit "i")(ValWord(n2w 1))s)t 1 n r k M(YaT _ _ _) (Yat s(strlit "i")_(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap E Good W)|].
unfold Yc2h;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma parse_work {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->Qb4.Ybr s Yc2C parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply Yps;[|exact E|exact Nt|exact W];intros v V;injection V as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yat;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(YxV Yc2E Yc2Y en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite Yc2V in Run,Work;destruct header_step_counters as(Inc&Stay&_).
eapply N.le_trans;[exact(Yc2i _ _ Inc Stay(quoted F _ _(proj1 header_quotes))en z 0 n out j M(YaT _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Yc2h;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(YkYl z n(YI _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaO.Ybf(strlit "n")Yc2E eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
Definition headers_grade:N:=1+(Yc2o Yc2t+Yc2x(strlit "hs")8 Yc2u(Yc2x(strlit "hashes")32 Yc2C parse_grade)).
Theorem headers_work F:@Yb9 F YE headers_body headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yc2t Yc2v)in E,W.
refine(YxV Yc2t Yc2v s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Yc2n F Yc2t(Yc2o Yc2t)eq_refl s r t k M).
- intros u G;destruct(Yc2z _ _ G)as(n& -> &N&Cap).
apply(Yc2y _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Yc2y _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(parse_work b n Mb Nb Cap).
Qed.
Definition rows_extra(g:exp 64)(b:prog 64):=match g with Cmp _(Var Local k)_=>Some(if bool_decide(k=strlit "cap")then Yc33 else(YE(While g b)+row_price)*Yj3 16)|_=>None end.
Definition YkYm f:=if bool_decide(f=strlit "htab_new")then Some 441 else None.
Definition database_quote:=normal_quote_using rows_extra YkYm(Yh guestFn_nodedb_build).
Definition database_price:N:=106847201924645153735000.
Example database_checked:database_quote=Some database_price.
Proof. vm_compute;reflexivity. Qed.
Definition headers_price:N:=1275040161062873765617921.
Example headers_checked:headers_grade=headers_price.
Proof. vm_compute;reflexivity. Qed.
Lemma YkYn F:@Yds F YkYm.
Proof.
intros f ps p sh n D;unfold YkYm;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;subst f|discriminate].
intros[= <-];exact(YkYi F _ _ _ _ _ D(proj2(proj2(proj2 header_quotes)))).
Qed.
Lemma rows_work F:let g:=fst Yzs in let b:=snd Yzs in @Yb9 F YE(While g b) (YE(While g b)+(YE(While g b)+row_price)*Yj3 16).
Proof.
apply(YbnN _ _(strlit "slice_arr")(strlit "i")16 1 false row_price); [apply YbnO|reflexivity|reflexivity|split;reflexivity||discriminate|exact(quoted F _ _(proj1(proj2(proj2 header_quotes))))].
Qed.
Lemma database_from F n:database_quote=Some n ->@Yb9 F YE(Yh guestFn_nodedb_build)n.
Proof.
intro Q;refine(@YBK F rows_extra YkYm(YkYn F)_ n _ Q).
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra E;apply some_value' in E;subst extra;intros s r t k M E Nt W;pose proof(@Yc34 F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra E;apply some_value' in E;subst extra;exact(rows_work F).
Qed.
Theorem database_work F:@Yb9 F YE(Yh guestFn_nodedb_build)database_price.
Proof. exact(database_from F _ database_checked). Qed.
End QdJe.
Module QdJf.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdIm QbQ Qa4y QyA Qa0B QJ Qi2 QrO Qbf Qpn QdJ7 QdJe QdJN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition list_table:=header_table|+ (strlit "decode_access_list",records_price) |+ (strlit "decode_blob_hashes",hashes_price) |+ (strlit "decode_authorizations",grants_price).
Definition YkYo:=List.fold_left YkOG(List.map strlit["decode_transaction_rlp";"decode_transaction"])list_table.
Lemma YkYp F:@Yds F(YaN YkYo).
Proof.
unfold YkYo;apply YkOJ;unfold list_table.
refine(YlM _ _ _ _ _ _ _ authorizations_decl(grants_work F)).
refine(YlM _ _ _ _ _ _ _ hashes_decl(hashes_work F)).
exact(YlM _ _ _ _ _ _(YkYi F)access_decl(records_work F)).
Qed.
Local Transparent Yi guestAst.
Lemma transaction_decl:Yk4(strlit "decode_transaction") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction)One.
Proof. look_up. Qed.
Lemma YkYq:Yk4(strlit "tx_is_blob") [(strlit "tx",One)] (Yh guestFn_tx_is_blob)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition YbrF:N:=2736849966716626033607687.
Example YhyC:YaN YkYo(strlit "decode_transaction")=Some YbrF.
Proof. vm_compute;reflexivity. Qed.
Definition YbKo(vs:list(panSem.v 64)):N:=match vs with[_;_;panSem.Val(Word n)]=>Y3Z(w2n n)|_=>0 end.
Lemma YkYr F:@spec_ok F(strlit "memeq") (priced YbKo(fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil Yhw5 eq_refl).
intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(Yhw4 a b n w kx kr Hx(fun v w' k H=>Hr v w' k H I)).
Qed.
Definition row_specs:specs:=[(strlit "decode_transaction",Yfl YbrF);(strlit "tx_is_blob",Yfl 100);(strlit "memeq",priced YbKo(fun _ _=>True))].
Lemma row_specs_ok F:@specs_ok F row_specs.
Proof.
apply specs_cons;[exact(Yu8 F _ _ _ _ _ transaction_decl(YkYp F _ _ _ _ _ transaction_decl YhyC))|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ YkYq);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[apply YkYr|apply specs_nil].
Qed.
Definition YkYs:N:=2000.
Definition YkYt:N:=YbrF+YkYs*2^63+10000.
Lemma same_known a b:YbKo[a;b;ValWord(n2w 32)]=1820.
Proof. reflexivity. Qed.
Definition YkYu(E:env)a0(l:env) (_:world) (a:N):Prop:=exists j v,j<2^63/\l=upd(strlit "j") (ValWord(n2w j)) (upd(strlit "k")v E) /\a<=a0+YkYs*j.
Lemma YkYv F:@Yb9 F YE(snd YamX)YkYt.
Proof.
refine(YqE F row_specs 60 _(List.map strlit["i";"k";"nvh";"vh";"txs"])_(row_specs_ok F)_).
intros vs w L;destruct vs as[|i[|k[|nvh[|vh[|txs[|? ?]]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=YkYt).
assert(Hx:forall k,k<=YkYt ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=YkYt)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=YkYt)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold YamX,YAy,guestFn_is_valid_versioned_hashes,row_specs;cbn[Yh body snd].
mwalk;rewrite ?same_known in*;try(apply Hx;unfold after,YkYt in*;lia).
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>apply(Ye1(YkYu E a))end.
{ exists 0;exists k;split;[reflexivity|split;[reflexivity|lia]]. }
intros l u b(j&v&Small& -> &Pay).
assert(Room:b<=YbrF+YkYs*2^63+5000)by(unfold after in*;change(2^63)with 9223372036854775808 in*;unfold YkYs in*;lia).
take Hx;[unfold after,YkYt in*;lia| |].
- apply YsW in G;assert(Vj:w2n(n2w j:word 64)=j)by(apply small_word;unfold wrap;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkRD _ _ G ltac:(rewrite Vj;exact Small))as Next;rewrite Vj in Next.
mwalk;rewrite ?same_known in*;try(apply Hx;unfold after,YkYt in*;lia).
eexists(j+1),_;split;[exact Next|split;[rewrite plus_one;reflexivity|unfold after,YkYs in*;lia]].
- mwalk;try(apply Hx;unfold after,YkYt in*;lia).
Qed.
Definition YkYw:N:=5356461770901080816666454415547595.
Definition YkYx:N:=80812733203199172166202781434119.
Example slot_header_checked:YaN YkYo(strlit "validate_header")=Some YkYx.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YkYo.
Definition YkYy f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some YkYw else if bool_decide(f=strlit "validate_header")then Some YkYx else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc3B f.
Definition YkYz:N:=5437274512607591911302557369678608.
Local Opaque YkYy.
Local Transparent YkYy.
Local Opaque YkYy YkYz.
Import Qgf QkA.
End QdJf.
Module QdJg.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbQ QdY Qfb QxI Qik Qga Qoe Qlx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YkZ0:list order:=[Do(Row 40 "is_zero_bytes" [top;(24,24)]);Do(Row 400 "memcpy" [top;top;(8,8)]);Do(Row 400 "memcpy" [top;top;(32,32)]);Do(Row 400 "memcpy" [top;top;(48,48)]);Do(Row 400 "memcpy" [top;top;(96,96)]);Do(Sink 300 "extract_deposit_data")].
Definition YkZ1:state2:=List.fold_left(YkWL trial_text)YkZ0(YkW1 YkYU,sharp_rows).
Definition Y3o:N:=Eval vm_compute in match YaN(fst YkZ1) (strlit "extract_deposit_data")with Some n=>n|None=>0 end.
Lemma YkZ2:Y8G(YaN(fst YkZ1)) (strlit "extract_deposit_data",Y3o)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YkZ0 YkW1 YkYU sharp_rows.
Lemma YkZ3 F:good F YkZ1.
Proof. unfold YkZ1;apply(YkWN F _ _ _(trial_text_ok F));split;[exact(YkW3 _(YkYY F))|exact(YP5 F)]. Qed.
Theorem YkZ4 F:@YPU F(strlit "extract_deposit_data",Y3o).
Proof.
pose proof YkZ2 as C;unfold Y8G in C;cbn[fst snd]in C.
destruct(YaN(fst YkZ1)_)as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(proj1(YkZ3 F)_ _ _ _ _ D Q).
Qed.
End QdJg.
Module QdJh.
Import Qfb Qik Qga Qoe.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QfC QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJA QdIm QJ Qi2 QrO Qbf QdJ7 Qa4y QdJf QdJN Qpp QsA QdJg.
Import Qa4y QdJf QdJN Qpp QsA QdJg.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YkZ5:prog 64:=Yh guestFn_process_general_purpose_requests.
Definition YTk:prog 64:=match YkZ5 with Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq w _)))))))=>w|_=>panLang.Skip end.
Definition YkZ6:exp 64:=match YTk with While g _=>g|_=>Const(n2w 0)end.
Definition YXj:prog 64:=match YTk with While _ b=>b|_=>panLang.Skip end.
Definition log_loop:prog 64:=match YXj with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq w _))))=>w|_=>panLang.Skip end.
Definition log_guard:exp 64:=match log_loop with While g _=>g|_=>Const(n2w 0)end.
Definition log_row:prog 64:=match log_loop with While _ b=>b|_=>panLang.Skip end.
Lemma loop_shapes:YTk=While YkZ6 YXj/\log_loop=While log_guard log_row.
Proof. split;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma YkZ7:Yk4(strlit "extract_deposit_data") [(strlit "data",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_extract_deposit_data)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition YVe:N:=Eval vm_compute in YiN Yhd.
Lemma YkZ8 n:YiN n<=YVe.
Proof. change YVe with(300+20*Yhd);unfold YiN;lia. Qed.
Definition log_specs:specs:=[(strlit "extract_deposit_data",Yfl Y3o);(strlit "alloc",Yfl 100);(strlit "memeq",priced YbKo(fun _ _=>True)); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied)].
Lemma log_specs_ok F:@specs_ok F log_specs.
Proof.
apply specs_cons;[exact(Yu8 F _ _ _ _ _ YkZ7(YkZ4 F _ _ _ YkZ7))|].
apply specs_cons;[apply YQf|apply specs_cons;[apply YkYr|apply specs_cons;[apply Y8j|apply specs_nil]]].
Qed.
Lemma YkZ9 a b:YbKo[a;b;ValWord(n2w 20)]=1400.
Proof. reflexivity. Qed.
Definition YkZA:N:=Eval vm_compute in YVe+Y3o+10000.
Local Opaque YiN.
Lemma YkZB F:@Yb9 F YE log_row YkZA.
Proof.
refine(YqE F log_specs 60 _(List.map strlit["j";"lp";"dep";"dep_n";"dep_cap"])_(log_specs_ok F)_).
intros vs w L;destruct vs as[|j[|lp[|dep[|dep_n[|dep_cap[|? ?]]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=YkZA).
assert(Hx:forall k,k<=YVe+Y3o+9000 ->kx k)by(intros z H;apply(N.le_trans _ _ _ H);vm_compute;discriminate).
change(fun(_:env) (_:world) (k:N)=>k<=YkZA)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=YkZA)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold log_row,log_loop,YXj,YTk,YkZ5,guestFn_process_general_purpose_requests,log_specs;cbn[Yh body].
mwalk;rewrite ?same_known,?YkZ9 in*;repeat match goal with H:_<=YiN ?n|- _=>apply(fun A=>N.le_trans _ _ _ A(YkZ8 n))in H end;try(apply Hx;unfold after in*;lia).
Qed.
Definition log_extra:N:=Eval vm_compute in(4+YkZA)*Yj3 8.
Theorem log_loop_work F:@Yb9 F YE log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@YamW F log_guard log_row(strlit "lp") (strlit "j")8 1 false YkZA eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate) (YkZB F)).
Qed.
Definition row_quote:option N:=normal_quote_using(fun _ _=>Some log_extra) (fun _=>None)YXj.
Definition receipt_price:N:=Eval vm_compute in match row_quote with Some n=>n|None=>0 end.
Lemma receipt_checked:row_quote=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Lemma receipt_row_work F:@Yb9 F YE YXj receipt_price.
Proof.
refine(@YBK F(fun _ _=>Some log_extra) (fun _=>None)_ YXj receipt_price _ receipt_checked);[intros f args p sh k D H;discriminate H|].
pose proof(log_loop_work F)as W;rewrite(proj2 loop_shapes)in W.
unfold YXj,YTk,YkZ5,Yh;cbn[guestFn_process_general_purpose_requests body loop_obligations];repeat split.
intros extra E;apply some_value' in E;subst extra;exact W.
Qed.
Definition receipt_extra:N:=Eval vm_compute in(4+receipt_price)*Yj3 8.
Theorem receipt_loop_work F:@Yb9 F YE YTk(4+receipt_extra).
Proof.
rewrite(proj1 loop_shapes);exact(@YamW F YkZ6 YXj(strlit "rp") (strlit "i")8 1 false receipt_price eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate) (receipt_row_work F)).
Qed.
End QdJh.
Module QdJi.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork.
Import Qva Qa3 Qe4 QdIm QfP Qbf.
Import string.
Import QSV Qs5 QdIs QdIt QdIu Qgf QdJ4 QdJh.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Phase.
Local Opaque YmK normal_quote_using YRH YkZ5 receipt_extra.
End Phase.
  End QdJi.
Module QdJj.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaO QaP QaT QkC QaEx Qh5 Qab Qaw QcE Qb7 Qai Qfy QvS Qy4 QwR QXI.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QgV Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork.
Import Qva Qa3 Qe4 QcL Qdk QdIm QfP.
Import string.
Import Qxf QSV QrJ QdIs QdIt Qgf QdJ4.
Import Qmj QsC Qa1 Qad Qci Qar Qc6 QcM QfH QdIu Qs5 Qpp QdJh.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition YkZC(p:prog 64):bool:=match p with Dec v _ _ _=>bool_decide(v=strlit "rls")|_=>false end.
Theorem YkZD {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YkZ5 u ->has_heap u.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yli YkZC start u YkZ5 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
Definition YkZE:prog 64:=match Yh guestFn_alloc with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition YkZF:prog 64:=match Yh guestFn_alloc with Dec _ _ _(Seq _(Dec _ _ _(Seq a _)))=>a|_=>panLang.Skip end.
Lemma YeBW:exists e1 e2,Yh guestFn_alloc=Dec(strlit "p")One e1(Seq YkZE(Dec(strlit "q")One e2(Seq YkZF(Seq(Assign Global(strlit "heap_ptr") (Var Local(strlit "q"))) (panLang.Return(Var Local(strlit "p"))))))).
Proof. do 2 eexists;reflexivity. Qed.
Lemma YkZG {F} key sh e q(s t:state 64 F)r:evaluate(Dec key sh e q,s)=(r,t) ->resumes r=true ->exists v u,evaluate(q,set_var key v s)=(r,u) /\globals t=globals u.
Proof.
intros E R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- _;discriminate R].
destruct(bool_decide _)eqn:Bs in E;[|injection E as<- _;discriminate R].
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in E.
destruct(evaluate(q,set_var key v s))as[r1 u]eqn:B1;injection E as<- <-;exists v,u;split;[exact B1|reflexivity].
Qed.
Lemma YkZH {F} p q(s t:state 64 F)r:evaluate(Seq p q,s)=(r,t) ->(exists x,r=Some x/\evaluate(p,s)=(r,t)) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[r1 u]eqn:P;destruct r1 as[x|].
- left;exists x;injection E as<- <-;auto.
- right;exists u;auto.
Qed.
Lemma YkZI {F}(s t:state 64 F)r:mapped s ->has_heap s ->evaluate(Yh guestFn_alloc,s)=(r,t) ->resumes r=true -> (forall v,r<>Some(panSem.Return v)) ->room t<=room s/\has_heap t.
Proof.
intros M H E R No;destruct YeBW as(e1&e2&Sh);rewrite Sh in E.
assert(Data:forall a b:state 64 F,globals a=globals b ->room b<=room s/\has_heap b ->room a<=room s/\has_heap a).
{ intros a b G(A&h&B);unfold room,has_heap;rewrite G;split;[exact A|exists h;exact B]. }
destruct(YkZG _ _ _ _ _ _ _ E R)as(p&u&E1&G1);apply(Data t u G1).
assert(M1:mapped(set_var(strlit "p")p s))by exact M.
destruct(YkZH _ _ _ _ _ E1)as[(x& -> &A)|(w&A&B)].
{ exact(YeB YkZE _ _ _ ltac:(vm_compute;reflexivity)M1 H A R). }
destruct(YeB YkZE _ _ _ ltac:(vm_compute;reflexivity)M1 H A eq_refl)as(L1&H1).
pose proof(YI _ _ _ _ A M1)as M2.
destruct(YkZG _ _ _ _ _ _ _ B R)as(q&y&E2&G2);apply(Data u y G2).
assert(M3:mapped(set_var(strlit "q")q w))by exact M2.
destruct(YkZH _ _ _ _ _ E2)as[(x& -> &A2)|(z&A2&B2)].
{ destruct(YeB YkZF _ _ _ ltac:(vm_compute;reflexivity)M3 H1 A2 R)as(L2&H2).
split;[exact(N.le_trans _ _ _ L2 L1)|exact H2]. }
exfalso;destruct(YkZH _ _ _ _ _ B2)as[(x& -> &A3)|(o&A3&B3)].
- rewrite evaluate_eqn in A3;cbn[evaluate_body]in A3;destruct(eval z _)as[v|];[destruct(is_valid_value _ _ _ _)|];first[discriminate A3|injection A3 as Eq _;rewrite<-Eq in R;discriminate R].
- rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;destruct(eval o _)as[v|];[|injection B3 as Eq _;rewrite<-Eq in R;discriminate R].
destruct(_<=?_)in B3;injection B3 as Eq _;[exact(No _(eq_sym Eq))|rewrite<-Eq in R;discriminate R].
Qed.
Lemma YkZJ {F}(s t:state 64 F)v:panSem.code s=Yi ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return v),t) ->exists n,Ya s(strlit "n")n.
Proof.
intros C E;unfold Yh in E;cbn[guestFn_alloc body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P0&U& ->).
apply Y47 in U;[|exact C];destruct U as[first D].
destruct(YPx _ _ _ first)as(avail&n&Diff&Size&space).
cbn[eval set_var set_locals locals]in Size;rewrite FLOOKUP_UPDATE in Size;exists n;exact Size.
Qed.
Lemma YkZK:Yamz(strlit "alloc")=Some 84.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_paid {F} C root(start:state 64 F):Yby C root start(Yh guestFn_alloc)84.
Proof.
intros s Re M H r t k E Nt W.
pose proof(Yan0 _ _ _ _ _ QB4.alloc_decl YkZK s r t k M E Nt W)as Cost.
destruct(resumes r)eqn:R.
2:{ unfold owed;rewrite R;split;[lia|discriminate]. }
assert(G:room t<=room s/\has_heap t).
{ destruct(classic(exists v,r=Some(panSem.Return v)))as[(v& ->)|No].
2:{ exact(YkZI s t r M H E R(fun v e=>No(ex_intro _ v e))). }
destruct(YkZJ s t v(proj1 M)E)as(n&N0);destruct H as(low&H);destruct(YkVK low s H)as(hp& (hq&Hq&Lo&Hi) &Rs).
destruct(Qad.YdX s t n v(proj1 M)N0 E)as(p&P&Up&Top&_&_&Gt).
rewrite Hq in P;injection P as<-;pose proof(Up Hi)as Up'.
assert(P2:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Qad.Yab hq n)))by(rewrite Gt,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
rewrite(YvV s hq Hq Hi),(YvV t _ P2 Top).
split;[lia|exists(w2n(Qad.Yab hq n));eexists;split;[exact P2|split;[apply N.le_refl|exact Top]]]. }
unfold owed;rewrite R;split;[pose proof(N.mul_le_mono_l _ _ C(proj1 G));lia|intros _;exact(proj2 G)].
Qed.
Definition requests_tail:prog 64:=match YkZ5 with Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))))))=>q|_=>panLang.Skip end.
Definition YkZL c:=rate_quote(YmK YRH 2)YRH(Ybp[(strlit "process_checked_system_transaction",c)])100%nat requests_tail.
Definition YkZM s:=rate_quote(YmK YRH 2)YRH(Ybp[(strlit "process_unchecked_system_transaction",s);(strlit "alloc",84)])100%nat(Yh guestFn_process_checked_system_transaction).
Lemma YkZN {F} C root(start:state 64 F)l f p n ps sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->Ycq C root start(Ybp l) ->Yby C root start p n ->Ycq C root start(Ybp((f,n)::l)).
Proof.
intros D E B;refine(YzF C root start l f n E _);intros qs body rt D2;rewrite D in D2;injection D2 as _<- _;exact B.
Qed.
Lemma no_rate {F} C root(start:state 64 F):Ycq C root start(Ybp[]).
Proof. intros g qs body rt m _ Q;discriminate Q. Qed.
Local Opaque receipt_extra YmK YRH.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:Yh1 root start YRH.
Theorem checked_paid s c:Yby C root start(Yh guestFn_process_unchecked_system_transaction)s ->YkZM s=Some c ->Yby C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(YkZN C root start _ _ _ _ _ _ YkQA(YkZN C root start _ _ _ _ _ _ QB4.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(YkVQ C _ _ _ root start(fun p n H=>YUB _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
Theorem requests_paid c t:Yby C root start(Yh guestFn_process_checked_system_transaction)c ->YkZL c=Some t ->Yby C root start YkZ5(200+receipt_extra+t).
Proof.
intros S Q.
pose proof(YkVQ C _ _ _ root start(fun p n H=>YUB _ _ _ 2 env p n H)env(YkZN C root start _ _ _ _ _ _ YkQB(no_rate C root start)S)_ _ _ Q)as Tail.
pose proof(Yr3 C root start YTk _ ltac:(vm_compute;reflexivity) (Ydz root start _ _(receipt_loop_work F)))as Loop.
assert(Alloc:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->Yby C root start body 84).
{ intros ps body rt D;rewrite QB4.alloc_decl in D;injection D as _<- _;apply alloc_paid. }
refine(Y0a _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(YkVO _ _ _ _ _ _ _ _ _ _ Alloc(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_dec _ _ _ _ _ _ _ _(paid_seq _ _ _ _ _ _ _ Loop Tail))))))))_).
repeat match goal with|-context[YE ?p]=>let v:=eval vm_compute in(YE p)in change(YE p)with v end;lia.
Qed.
End Price.
Theorem YkZO C s c t:Yx9 C(Yh guestFn_process_unchecked_system_transaction)s ->YkZM s=Some c ->YkZL c=Some t ->phase_ok Requests(200+receipt_extra+t+C*2952790018).
Proof.
intros S Qc Qt;refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)(Yad _ _ covered_table S))).
intros input ctxt s0 k((D&Facts) & (Env&Sys)).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkVN _ _ _ _ _(requests_paid C _ _ Env c t(checked_paid C _ _ Env s c Sys Qc)Qt)u r z j At Mu(YkZD _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(room_cap u));lia.
Qed.
End QdJj.
Module QdJk.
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
Import QaR Qe9 QU Qaz QbZ Qap QT QN QQ QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7.
Import Qpp QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJN QJ Qad Qew Qc6 QcM.
  Theorem YkZP {F} C D d root(start:state 64 F)g body price:floor_ok body=true ->1<=d ->Yby C root start body price ->YE(While g body)+price<=D*d -> (forall s v r u,reached root start(While g body)s ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->evaluate(body,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+d<=room s) ->Yby(C+D)root start(While g body) (2*YE(While g body)+price).
Proof.
intros Fl Pos Pay Rate step s;remember(room s)as n eqn:Rn;revert s Rn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->Re M H r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ Re M H G Nz B)as next.
destruct(YaC YE body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
pose proof(YeB body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaS,J in W.
destruct res as[res|];[destruct res|];cbn[Yku]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];try(destruct(Low eq_refl)as(Low' &_));nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(next ltac:(auto))as smaller;destruct(YaC YE(While g body)u)as[h Hw];destruct(IH(room u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[|exact Y2];assert(D*(room u+d)<=D*room s)by(apply N.mul_le_mono_l;exact smaller);nia.
Qed.
  Definition YkZQ(w:world):Prop:=exists h,wg w(strlit "heap_ptr")=Some(ValWord h) /\w2n h<=w2n Yy.
Definition space(w:world):N:=match wg w(strlit "heap_ptr")with Some(panSem.Val(Word p))=>1+(if w2n p<=?w2n Yy then w2n Yy-w2n p else 1+w2n Yy)|_=>1+(1+w2n Yy)end.
Lemma YkZR {F}(s:state 64 F)w:YN8 s w ->room s=space w.
Proof. intros[_ G];unfold room,Yo8,space;rewrite G;destruct(wg w _)as[[[p]| |]|];reflexivity. Qed.
Lemma YkZS {F}(s:state 64 F)w:YN8 s w ->(has_heap s<->YkZQ w).
Proof.
intros[_ G];unfold has_heap,YkZQ;split.
- intros(low&h&H&_&U);exists h;rewrite<-G;split;assumption.
- intros(h&H&U);exists(w2n h),h;rewrite G;split;[exact H|split;[apply N.le_refl|exact U]].
Qed.
  Definition YkZT:spec:=fun vs w kx kr=>(forall k,kx k) /\YkZQ w/\forall v w' k,YkZQ w' ->space w'<=space w ->kr v w' k.
Lemma YkZU F f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f YkZT.
Proof.
intros D Fl ps' body' sh' D' s w vs kx kr M W L Sh(Hx&Hw&Hr)r t k E Nt K;rewrite D in D';injection D' as<- <- <-.
destruct r as[[]|];try apply Hx.
destruct(YeB body s t _ Fl M(proj2(YkZS s w W)Hw)E eq_refl)as(Le&H).
pose proof(YEl _ t)as Wt;eexists;split;[exact Wt|].
apply Hr;[exact(proj1(YkZS t _ Wt)H)|rewrite<-(YkZR t _ Wt),<-(YkZR s w W);exact Le].
Qed.
Definition YkZV:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word n)]=> (forall k,kx k) /\YkZQ w/\forall v w' k,YkZQ w' ->space w'+w2n n<=space w ->kr v w' k|_=>False end.
Local Transparent Yi guestAst.
Lemma YkZW:Yk4(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Lemma alloc_takes {F}(s t:state 64 F)n v:mapped s ->has_heap s ->Ya s(strlit "n")n ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return v),t) ->room t+w2n n<=room s/\has_heap t.
Proof.
intros M(low&H)N0 E;destruct(YkVK low s H)as(hp& (hq&Hq&Lo&Hi) &R).
destruct(Qad.YdX s t n v(proj1 M)N0 E)as(p&P&Up&Top&_&_&G).
rewrite Hq in P;injection P as<-;pose proof(Up Hi)as Up'.
assert(P2:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Qad.Yab hq n)))by(rewrite G,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
rewrite(YvV s hq Hq Hi),(YvV t _ P2 Top).
split;[lia|exists(w2n(Qad.Yab hq n));eexists;split;[exact P2|split;[apply N.le_refl|exact Top]]].
Qed.
Lemma YkZX F:@spec_ok F(strlit "alloc")YkZV.
Proof.
intros ps' body' sh' D' s w vs kx kr M W L Sh H r t k E Nt K;rewrite YkZW in D';injection D' as<- <- <-.
destruct vs as[|[[n]|?|? ?][|? ?]];cbn[YkZV]in H;try contradiction;destruct H as(Hx&Hw&Hr).
destruct r as[[]|];try apply Hx.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(alloc_takes s t n _ M(proj2(YkZS s w W)Hw)N0 E)as(Le&H).
pose proof(YEl _ t)as Wt;eexists;split;[exact Wt|].
apply Hr;[exact(proj1(YkZS t _ Wt)H)|rewrite<-(YkZR t _ Wt),<-(YkZR s w W);exact Le].
Qed.
  Theorem YkZY {F} T n p xs d:@specs_ok F T -> (forall vs w,length vs=length xs ->YkZQ w ->goes T n p(ZIP(xs,vs))w 0(fun _=>True) (fun _ _ _=>True) (fun _ w' _=>space w'+d<=space w) (fun _ _ _=>True)) ->forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(p,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+d<=room s.
Proof.
intros Ts H s r u M Hh E R;destruct(YhsS _ s xs)as(vs&L&En);pose proof(YEl _ s)as W0.
destruct(YaC YE p s)as[k K].
pose proof(goes_sound T n Ts p s _ _ 0 _ _ _ _ M En W0(H vs _ L(proj1(YkZS s _ W0)Hh))_ _ _ E ltac:(destruct R as[->| ->];discriminate)K)as Out.
destruct R as[->| ->];cbn[outcome]in Out;[|destruct Out];destruct Out as(l&w' &_&W' &Q).
rewrite(YkZR u _ W'),(YkZR s _ W0);exact Q.
Qed.
End QdJk.
Module Qrk.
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
Import Qb4 QaR Qe9 QU Qaz QbZ Qap QT QN QaO QdY Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qxb QJ.
Import alist.
Open Scope N_scope.
Import QiX.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma at_grow gap s key sh f args q a b:mapped s ->has_heap s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+gap<=room s) ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yd8 C en q b) ->Yd8 C s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+(b-C*gap))).
Proof.
intros M H P Ok Less Q r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeB _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd)as Lt.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);clear -X X2 Lt;assert(C*room z+C*gap<=C*room s)by nia;lia|exact Y2].
Qed.
End Rules.
Definition alloc_name:mlstring:=strlit "alloc".
Lemma alloc_decl:FLOOKUP Yi alloc_name=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_less {F} gap(s:state 64 F)e n body ls rt v z:mapped s ->has_heap s ->eval s e=Some(ValWord n) ->gap<=w2n n ->QJ.entry_call s alloc_name[e]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+gap<=room s.
Proof.
intros M H Ev Pos(vs&Args&L&Ck)E;cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
refine((fun Q=>_)(QdJk.alloc_takes _ z n v(M:mapped(set_locals _(dec_clock s)))H _ E)).
- destruct Q as[Q _];match type of Q with _<=room ?x=>change(room x)with(room s)in Q end;lia.
- unfold Ya;cbn;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(Yyb T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
  Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint grow fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YE p)) (grow fuel(setr x(range l e)l)q) |Seq a b=>plus(Some 1) (plus(flat_at l a) (grow fuel(behind a l)b)) |DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YE p)) (plus(call_part f args l) (match args with[e]=>if andb(Yd0 f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else grow fuel(rdrop x l)q|_=>grow fuel(rdrop x l)q end))else None|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YvT root start f args out.
Hypothesis Xs:YBe root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(YkVa p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact R.
- destruct(YkVb a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(Ydr x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem grow_ok fuel:forall p l n(s:state 64 F),grow fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yd8 C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yd8 C s q m).
{ intros q m Qm Rq;destruct(YNG T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(Yz8 C s q m Ok M H B). }
destruct p;cbn[grow]in Q;try exact(Fl _ _ Q Re).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YI _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yd8 C s(DecCall y sh f args ?q)_=>assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body a); [intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;exact(proj1(YGj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];assert(Pl:grow fuel(rdrop y l)q=Some b ->Yd8 C s(DecCall y sh f args q) (YE(DecCall y sh f args q)+(a+b))); [intro Qp;apply YkVY;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with Yd0 ?f _=_=>destruct(Ydr f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply(at_grow C(fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less(fst(flat(range l e)))s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(YNG T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(Yz8 C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End Qrk.
Module Qkz.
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
Import Qb4 QaR Qe9 Qaz QbZ Qap QT QN QaO QdY Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qxb QJ Qch Qag QaS.
Import alist.
Import QiX.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition evm_tag:mlstring:=strlit "EvmErr".
Definition alive(r:option(panSem.result 64)):bool:=match r with Some(Exception tag _)=>Yd0 tag evm_tag|_=>resumes r end.
Lemma YkZZ r:alive r=true ->resumes r=true.
Proof. destruct r as[[]|];cbn;intro H;first[exact H|reflexivity]. Qed.
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Definition YcD s p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->alive r=true ->k+C*room t<=b+C*room s/\has_heap t.
Lemma YkZa s p b:Yd8 C s p b ->YcD s p b.
Proof.
intros P r t k E Nt W A;destruct(P r t k E Nt W)as(X&Y);pose proof(YkZZ r A)as R;unfold owed in X;rewrite R in X;exact(conj X(Y R)).
Qed.
Lemma YkZb s t p b:evaluate(p,s)=(None,t) ->YcD s p b ->Yd8 C s p b.
Proof.
intros E P r u k E' Nt W;rewrite E in E';injection E' as<- <-;destruct(P None t k E ltac:(discriminate)W eq_refl)as(X&Y);split;[exact X|intros _;exact Y].
Qed.
Lemma Yjx s p a b:YcD s p a ->a<=b ->YcD s p b.
Proof. intros P L r t k E Nt W A;destruct(P r t k E Nt W A)as(X&Y);split;[lia|exact Y]. Qed.
Lemma YXV s key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->YcD(set_var key v s)q n) ->YcD s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W A;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;discriminate A].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;discriminate A].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaS in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaC YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J A)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YE(Dec key sh e q)+j+C*room z<=YE(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma YjP s p q a b:YcD s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->YcD u q b) ->YcD s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W A;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J A)as(X&Y);injection W as<-;split;[change(1+j+C*room u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaC YE q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J eq_refl)as(X&Y).
destruct(Q u eq_refl Y _ _ _ E Nt Hw A)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+C*room t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma YkZc s e p q n:(forall w,eval s e=Some(ValWord w) ->YcD s(if negb(bool_decide(w=n2w 0))then p else q)n) ->YcD s(If e p q) (YE(If e p q)+n).
Proof.
intros P r t k E Nt W A;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;discriminate A].
rewrite<-?YaS in W;specialize(P w eq_refl).
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
- destruct(YaC YE q s)as[j J];rewrite J in W;injection W as<-.
destruct(P _ _ _ E Nt J A)as(X&Y);split;[lia|exact Y].
- destruct(YaC YE p s)as[j J];rewrite J in W;injection W as<-.
destruct(P _ _ _ E Nt J A)as(X&Y);split;[lia|exact Y].
Qed.
Lemma Yxp s key sh f args q a b:mapped s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->YcD(set_locals ls(dec_clock s))body a) -> (forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YcD en q b) ->YcD s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros M P Q r t k E good W A.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection E as<- <-;first[discriminate A|destruct(Bd _ _ _ B Good J A)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X;injection W as<-;split;[change(room(empty_locals z))with(room z);nia|exact Y]]].
destruct(Bd _ _ _ B Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe good Hw A)as(X2&Y2);change(room entry)with(room z)in X2 end.
injection W as<-;split;[lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room y)end;nia|exact Y2].
Qed.
  Lemma YDh gap s key sh f args q a b:mapped s ->has_heap s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z<=room s ->room z+gap<=room s) -> (forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YcD en q b) ->YcD s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+(b-C*gap))).
Proof.
intros M H P Ok Less Q r t k E good W A.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeB _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection E as<- <-;first[discriminate A|injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);injection W as<-;split;[nia|exact Y]]].
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd U)as Lt.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe good Hw A)as(X2&Y2);change(room entry)with(room z)in X2 end.
injection W as<-;split;[lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room y)end;clear -X X2 Lt;assert(C*room z+C*gap<=C*room s)by nia;lia|exact Y2].
Qed.
Lemma alive_call s kind f args a b:mapped s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->YcD(set_locals ls(dec_clock s))body a) ->Yg5(panLang.Call kind f args)=true -> (forall dst tag key h,kind=Some(dst,Some(tag,(key,h))) ->tag=evm_tag) -> (forall dst tag key h en,kind=Some(dst,Some(tag,(key,h))) ->child_run(panLang.Call kind f args)s h en ->mapped en ->has_heap en ->YcD en h b) ->YcD s(panLang.Call kind f args) (YE(panLang.Call kind f args)+(a+b)).
Proof.
intros M P Pure Tg Hd r t k E good W A.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;try solve[injection E as<- <-;discriminate A].
- destruct(Bd _ _ _ B Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(W0:Some(YE(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;discriminate A|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room z)end;nia|exact Y]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|discriminate A].
destruct Y as(low&Al);destruct kd.
+split;[lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room z)end;nia|exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold Yg5 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[YazT]in D;apply bool_decide_spec in D;congruence. }
destruct(YkVK low z Al)as(hp&Hp&Rz).
lazymatch goal with|-_+C*room ?u<=_/\ _=>assert(Au:YaK(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkVL _ u Au)as Ru end.
split;[nia|eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;try solve[injection E as<- <-;destruct(Bd _ _ _ B Good J A)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X;injection W as<-;split;[change(room(empty_locals z))with(room z);nia|exact Y]].
pose proof(Tg _ _ _ _ eq_refl)as T0;subst label.
destruct(bool_decide(eid=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst eid|injection E as<- <-;destruct(Bd _ _ _ B Good J A)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X;injection W as<-;split;[change(room(empty_locals z))with(room z);nia|exact Y]].
destruct(Bd _ _ _ B Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct(FLOOKUP(eshapes s)evm_tag)as[shape|]eqn:Sh;[|injection E as<- <-;discriminate A].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|injection E as<- <-;discriminate A].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?YaS in W.
lazymatch type of E with evaluate(_,?entry)=_=>destruct(YaC YE handler entry)as[h Hw];destruct(Hd _ _ _ _ entry eq_refl(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V)Mz Y _ _ h E good Hw A)as(X2&Y2);change(room entry)with(room z)in X2;change(source_work YE handler entry)with(source_work YE handler entry)in W;rewrite Hw in W end.
injection W as<-;split;[nia|exact Y2].
Qed.
Lemma YkZd s p q a b:mapped s ->has_heap s ->floor_ok p=true ->Qb4.Ybr s p a -> (forall u,evaluate(p,s)=(None,u) ->room u+1<=room s) ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->YcD u q b) ->YcD s(Seq p q) (1+(a+(b-C))).
Proof.
intros M H Ok P Less Q r t k E Nt W A;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J)as Le;injection W as<-.
destruct(YeB p s u _ Ok M H L(YkZZ _ A))as(U&Y);split;[change(1+j+C*room u<=1+(a+(b-C))+C*room s);nia|exact Y].
- destruct(YaC YE q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X.
destruct(YeB p s u _ Ok M H L eq_refl)as(_&Hu);pose proof(Less u eq_refl)as Lt.
destruct(Q u eq_refl Hu _ _ _ E Nt Hw A)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+C*room t<=1+(a+(b-C))+C*room s);nia|exact Y2].
Qed.
Lemma Ysv s p b:floor_ok p=true ->mapped s ->has_heap s ->Qb4.Ybr s p b ->YcD s p b.
Proof. intros Ok M H B;exact(YkZa _ _ _(Yz8 C s p b Ok M H B)). Qed.
Lemma YkZe s tag e:Yd0 tag evm_tag=false ->YcD s(panLang.Raise tag e)0.
Proof.
intros Ne r t k E Nt W A;exfalso;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- <-;first[discriminate A|cbn in A;congruence].
Qed.
End Rules.
End Qkz.
Module QdJl.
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
Import QT QU QN Qap Qaz Qsv Qek QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT Qa6 Qao Qbb QoE.
Import alignment.
Import QbZ QaDh Qc6 QcM.
  Theorem YkZf {F} (s t:state 64 F)tab heap cap lanes ret k:mapped s ->Ya s(strlit "t")tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w(8*lanes)) ->Yi9 cap(8*lanes) ->YjM cap(8*lanes) ->evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_grow)s=Some k ->forall C,12<=C ->k+C*room t<=471+C*room s.
Proof.
intros M T H B L D V E S Fit Big Run Work C Rate.
pose proof(Yaae s t tab cap(8*lanes)ret k M T D V E S Fit Run Work)as Price.
rewrite Yaaf in Price.
destruct(Ybk1 s t tab heap cap(8*lanes)ret(proj1 M)T H B L D V E S Fit Big Run)as(((nodes&order& (_&Sep&_) &_&Keys&_&_&Ord) &_) &ord&stop&Ord' &Stop&End&Limit&_).
rewrite Ord in Ord';injection Ord' as<-.
rewrite(YvV s heap H L),(YvV t stop Stop Limit).
nia.
Qed.
Lemma YkZg {F} (s t:state 64 F)tab heap cap lanes k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w(8*lanes)) ->Yi9 cap(8*lanes) ->YjM cap(8*lanes) ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->evaluate(Yt2,s)=(None,t) ->source_work YE Yt2 s=Some k ->forall rate,12<=rate ->k+rate*room t<=473+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp B Lim E W rate R12;unfold Yt2 in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
cbn[extra.OPT_MMAP eval]in E,W;rewrite T in E,W;cbn[option.OPTION_BIND Basics.compose]in E,W.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite(proj1 M),Fn in E,W;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
destruct(YaC YE(Yh guestFn_htab_grow)entry)as(j&J);rewrite J in W;injection W as<-.
pose proof(YkZf entry z tab heap cap lanes _ j M ltac:(reflexivity)Hp B Lim Dc C Ds S Fit Big R J rate R12)as Bound.
destruct(negb _)in E;[discriminate E|injection E as<-].
change(2+(j+0)+rate*room z<=473+rate*room entry);lia.
Qed.
End QdJl.
Module QdJm.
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
Import QT QU QN Qbb QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrl Qbb Qap Qaz QsX Qil QZ QbZ Qbf QlO QpB QQ QcG Qh5 Qbe Qao Qek.
Import Qae Qad QoE Qsv QdJl Qc6 QcM.
Lemma YkZh {F} (s t:state 64 F)tab heap cap lanes ret k:mapped s ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 80)%w ->Yl s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yl s tab 8=panSem.Word(n2w(8*lanes)) ->Yi9 cap(8*lanes) ->YjM cap(8*lanes) ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->eval s Yy5=Some(ValWord(n2w 1)) ->let p:=Seq(If Yy5 Yt2 panLang.Skip)Yabd in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YE p s=Some k ->forall rate,12<=rate ->k+rate*room t<=496+rate*room s.
Proof.
intros M T Dc C Ds S Fit Big Hp Low Lim G p E W rate Rate.
destruct(YaaY _ _ _ _ _ _(fun a b v R=>YiD(If Yy5 Yt2 panLang.Skip)eq_refl a b _ R)E W)as(u&j&h&Guard&J&End&H& ->).
pose proof(YI _ _ _ _ Guard M)as Mu.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YeB(If Yy5 Yt2 panLang.Skip)s u _ ltac:(vm_compute;reflexivity)M Hs Guard eq_refl))as Hu.
pose proof(proj1(YeB Yabd u t _ ltac:(vm_compute;reflexivity)Mu Hu End eq_refl))as Lt.
pose proof(N.mul_le_mono_l _ _ rate Lt)as Lr.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite G in Guard.
rewrite YaS in J;cbn[work_layer]in J;rewrite G in J.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard,J.
rewrite<-YaS in J;destruct(YaC YE Yt2 s)as(a&A);rewrite A in J;injection J as<-.
pose proof(YkZg _ _ _ heap cap lanes _ M T Dc C Ds S Fit Big Hp Low Lim Guard A rate Rate)as Cost.
pose proof(Yeg _ Yvy _ _(eq_refl:Ydp Yta Yabd=Some 15)u _ _ _ Mu End ltac:(discriminate)H)as Last.
change(1+(7+a+h)+rate*room t<=496+rate*room s);lia.
Qed.
Lemma YPB {F} key sh e q(s t:state 64 F)out k:evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) ->source_work YE(Dec key sh e q)s=Some k ->exists v u j,eval s e=Some v/\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\ source_work YE q(set_var key v s)=Some j/\ room t=room u/\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaS in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-YaS in W.
destruct(YaC YE q entry)as(j&J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as -> <-;injection W as<-.
exists v,u,j;auto.
Qed.
Theorem YkZi {F} (s t:state 64 F)tab free next heap cap lanes ret k:mapped s ->Ya s(strlit "t")tab -> (forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w(8*lanes)) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) ->cap<dimword 64 ->Yi9 cap(8*lanes) ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_new_node)s=Some k ->YjM cap(8*lanes) ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->forall rate,12<=rate ->k+rate*room t<=512+rate*room s.
Proof.
intros M T Fields Small Fits E W Big Hp Low Lim rate Rate.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(N.mul_le_mono_l _ _ rate(proj1(YeB(Yh guestFn_htab_new_node)s t _ ltac:(vm_compute;reflexivity)M Hs E eq_refl)))as Drop.
destruct(Fields _ _(or_introl eq_refl))as(Df&Fv).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
destruct(Fields _ _(or_intror(or_intror(or_introl eq_refl))))as(Dc&Cv).
destruct(Fields _ _(or_intror(or_intror(or_intror eq_refl))))as(Ds&Sv).
rewrite Yabf in E,W.
destruct(YPB _ _ _ _ _ _ _ _ E W)as(f&last&a&Read&Body&A&Loc1& ->).
rewrite(Ydt _ _ _ _ T Df Fv)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(F1:Ya one(strlit "f")free)by apply YaT.
destruct(bool_decide(free=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst free.
assert(G:eval one YGF=Some(ValWord(n2w 0)))by(cbn[YGF eval];rewrite F1;reflexivity).
destruct(Yabh _ _ _ _ _ _ _ G Body A)as(b&Rest&B& ->).
destruct(YPB _ _ _ _ _ _ _ _ Rest B)as(v&u&c&Read&End&C&Loc2& ->).
change(eval one(Ye3 64)=Some v)in Read;rewrite(Ydt _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord next)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(N2:Ya two(strlit "next")next)by apply YaT.
assert(Test:eval two Yy5=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yy5;cbn[eval];rewrite(Ydt two tab 80 _ T2 Dc Cv),N2;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
destruct(cap<?w2n next).
+pose proof(YkZh two u tab heap cap lanes ret c M T2 Dc Cv Ds Sv Fits Big Hp Low Lim Test End C rate Rate).
rewrite Loc1,Loc2;change(5+(6+(5+c))+rate*room u<=512+rate*room two);lia.
+destruct(Yabh _ _ _ _ _ _ _ Test End C)as(d&Fin&D& ->).
pose proof(Yeg _ Yvy _ _(eq_refl:Ydp Yta Yabd=Some 15)two _ _ _ M Fin ltac:(discriminate)D).
change(5+(6+(5+(9+d)))+rate*room t<=512+rate*room s);lia.
- assert(G:eval one YGF=Some(ValWord(n2w 1)))by(cbn[YGF eval];rewrite F1;cbn[ValWord word_cmp];rewrite Z;reflexivity).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
rewrite YaS in A;cbn[work_layer]in A;rewrite(evaluate_eqn(If _ _ _))in A;cbn[evaluate_body]in A;rewrite G in A.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body,A.
destruct(evaluate(Yabc,one))as[[r|]u]eqn:R;[injection Body as -> ->|exact(False_ind _(Yabi one u R))].
rewrite<-YaS in A;destruct(YaC YE Yabc one)as(j&J);rewrite J in A;injection A as<-.
pose proof(Yeg _ Yvy _ _(eq_refl:Ydp Yta Yabc=Some 21)one _ _ _ M R ltac:(discriminate)J).
change(5+(1+(4+j))+rate*room t<=512+rate*room s);lia.
Qed.
End QdJm.
Module QdJn.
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
Import QT QU QN Qap Qaz QAZ Qek QQ Qbf QlO QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT Qa6 Qao Qbb Qgn Qes QoE QkN QdJm QcM Qc6 QbZ.
Lemma bind_credit {F} key sh f es q(s t:state 64 F)out k:evaluate(DecCall key sh f es q,s)=(Some(panSem.Return out),t) ->source_work YE(DecCall key sh f es q)s=Some k ->exists vs b ls rt val z u j h,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YE b(set_locals ls(dec_clock s))=Some j/\ let cont:=set_var key val(set_locals(locals s)z)in evaluate(q,cont)=(Some(panSem.Return out),u) /\ source_work YE q cont=Some h/\ room t=room u/\ k=YE(DecCall key sh f es q)+(j+h).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(b,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(cont:=st)in*end.
destruct(evaluate(q,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaC YE b entry)as(j&J);rewrite J in W.
destruct(YaC YE q cont)as(h&H);rewrite H in W;injection W as<-.
exists vs,b,ls,rt,v,z,u,j,h;repeat split;assumption.
Qed.
Lemma YkZj {F} (s t:state 64 F)tab free next cap stride q ret k n heap lanes rate:stride=8*lanes ->YjM cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->12<=rate ->floor_ok q=true ->mapped s ->Ya s(strlit "t")tab ->Ydj s tab free next cap stride ->cap<dimword 64 ->Yi9 cap stride -> (forall(entry z:state 64 F)idx,mapped entry ->Ya entry(strlit "t")tab ->memory entry=memory s ->memaddrs entry=memaddrs s ->globals entry=globals s ->evaluate(Yh guestFn_htab_new_node,entry)=(Some(panSem.Return idx),z) ->let cont:=set_var(strlit "n")idx(set_locals(locals s)z)in forall u h,evaluate(q,cont)=(Some(panSem.Return ret),u) ->source_work YE q cont=Some h ->h<=n) ->let p:=DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]q in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YE p s=Some k ->k+rate*room t<=2+512+n+rate*room s.
Proof.
intros Str Big Hp Low Lim C Fl M T Head Fit Sizes Post p E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
subst stride.
pose proof(YkZi entry z tab free next heap cap lanes val j M ltac:(reflexivity)Head Fit Sizes Call J Big Hp Low Lim rate C)as Price.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YeB(Yh guestFn_htab_new_node)entry z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz.
pose proof(YI _ entry _ _ Call M)as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
pose proof(N.mul_le_mono_l _ _ rate(proj1(YeB q cont u _ Fl Mz Hz Tail eq_refl)))as Drop.
change(rate*room u<=rate*room z)in Drop.
pose proof(Post entry z val M ltac:(reflexivity)eq_refl eq_refl eq_refl Call u h Tail H).
rewrite End;change(2+(j+h)+rate*room u<=2+512+n+rate*room entry);lia.
Qed.
Theorem YkZk {F} (s t:state 64 F)tab heap free next cap stride size ret k:mapped s ->Ya s(strlit "t")tab ->Ydj s tab free next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->memaddrs s(tab+n2w 0)%w ->Yl s tab 0=panSem.Word(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_new_leaf)s=Some k ->forall lanes rate,stride=8*lanes ->12<=rate ->k+rate*room t<=643+96*YrA size+rate*room s.
Proof.
intros Map T Header Hp Low Lim D Len Small Size Fits Large E W.
intros lanes rate Str C;rewrite Y1P in E,W.
replace(643+96*YrA size)with(2+512+(129+96*YrA size))by lia.
eapply(YkZj s t tab free next cap stride Y1O ret k _ heap lanes rate Str Large Hp Low Lim C ltac:(vm_compute;reflexivity)Map T Header Small Fits);[|exact E|exact W].
intros entry z idx M Te Mem Dom Gl Run;cbv zeta;intros u h End Cost.
assert(Head:YZP entry tab heap cap stride).
{ destruct(Header 80(n2w cap) (or_intror(or_intror(or_introl eq_refl))))as(Dc&Cell80).
destruct(Header 8(n2w stride) (or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
unfold YZP,Yn,Yl in*;rewrite Gl,Dom,Mem;auto. }
pose proof(YacD _ _ _ _ _ _ _(proj1 M)Te Head Low Lim Fits Large Run)as Equal.
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Dc:memaddrs cont(tab+n2w 0)%w)by(change(memaddrs z(tab+n2w 0)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),Dom;exact D).
assert(Lc:Yl cont tab 0=panSem.Word(n2w size))by(change(Yl z tab 0=panSem.Word(n2w size));rewrite Equal;unfold Yl;rewrite Mem;exact Len).
exact(YaZE cont tab size(YI _ _ _ _ Run M)Tc Dc Lc Size _ _ _ End ltac:(discriminate)Cost).
Qed.
Theorem YkZl {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Ydj s tab free next cap stride ->cap<dimword 64 ->Yi9 cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_new_internal)s=Some k ->forall heap lanes rate,stride=8*lanes ->YjM cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->12<=rate ->k+rate*room t<=557+rate*room s.
Proof.
intros M T Fields Fit Sizes E W heap lanes rate Str Big Hp Low Lim C.
eapply(YkZj s t tab free next cap stride Yabm ret k 43 heap lanes rate Str Big Hp Low Lim C ltac:(vm_compute;reflexivity)M T Fields Fit Sizes);[|exact E|exact W].
intros entry z idx Map _ _ _ _ Call;cbv zeta;intros u h End Work.
pose proof(YI _ _ _ _ Call Map)as Mz.
lazymatch type of End with evaluate(_,?st)=_=>exact(Yeg Yta Yvy _ _ Yabn st _ _ _ Mz End ltac:(discriminate)Work)end.
Qed.
End QdJn.
Module QdJo.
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
Import QT QU QN Qap Qaz Qek QQ Qbf QlO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT Qa6 Qao Qbb Qgn Qes QoE Qzu.
Import QdJn QcM Qc6.
Theorem YkZm {F} (s t:state 64 F)tab free next cap stride ret k:mapped s ->Ya s(strlit "t")tab ->Ydj s tab free next cap stride ->cap<dimword 64 ->Yi9 cap stride ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->source_work YE YoZ s=Some k ->forall heap lanes rate,stride=8*lanes ->YjM cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->12<=rate ->k+rate*room t<=653+rate*room s.
Proof.
intros M T Head Fit Sizes E W heap lanes rate Str Big Hp Low Lim C.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal") [Var Local(strlit "t");Var Local(strlit "d")]YuZ)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;destruct(FLOOKUP(locals s) (strlit "d"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YkZl st z tab free next cap stride val j M eq_refl Head Fit Sizes Call J heap lanes rate Str Big Hp Low Lim C)as ACost;pose proof(YI _ st _ _ Call M)as Map end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Yeg Yta Yvy YuZ 93 Yabr st _ _ _ Map Tail ltac:(discriminate)H)as Relink end.
assert(Hs:has_heap s)by(exists 0,heap;split;[exact Hp|lia]).
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(proj2(YeB(Yh guestFn_htab_new_internal)st z _ ltac:(vm_compute;reflexivity)M Hs Call eq_refl))as Hz end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YeB YuZ st u _ ltac:(vm_compute;reflexivity)Map Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
change(j+rate*room z<=557+rate*room s)in ACost.
rewrite End;change(3+(j+h)+rate*room u<=653+rate*room s);lia.
Qed.
End QdJo.
Module QdJp.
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
Import QQ Qap Qaz QT QU QN QdL QOe QaR Qa34 Qw9 Qh3 QAh Qa35 Qek Q2j Qa0B Qbe Qsz Qab QdJm QdJn Qc6 QAZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YkZn {F} (s t:state 64 F)tail size price ret k:mapped s ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->YabB size=Some price ->evaluate(YabD tail,s)=(Some(panSem.Return ret),t) ->source_work YE(YabD tail)s=Some k ->exists(cont u:state 64 F)d h,cont=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s) /\ Ya cont(strlit "d")d/\ w2n d<=size*8/\ mapped cont/\ evaluate(tail,cont)=(Some(panSem.Return ret),u) /\ source_work YE tail cont=Some h/\ room t=room u/\ k<=8+price+h.
Proof.
intros M Size Fit P E W;change(Some(11+229*size)=Some price)in P;injection P as<-.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Run&J&Tail&H&Ret& ->).
cbn[extra.OPT_MMAP]in A;change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Size;rewrite Size in A.
destruct(eval s(Var Local(strlit "key"))),(eval s Yo7);try discriminate A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),(proj1 database_declarations)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>pose proof(YabC st z size _ j M eq_refl ltac:(lia)Run ltac:(discriminate)J)as Bound;destruct(YabU st z size _ eq_refl Fit Run)as(d& -> &Width);pose proof(@YCa F _(fun x=>x) (fun _=>false)ltac:(intros f Fail;discriminate Fail) (Yh guestFn_htab_first_diff)eq_refl st z _(proj1 M)Run)as Frame;pose proof(YI _ st _ _ Run M)as Map end.
do 4 eexists;split;[|split;[|split;[exact Width|split;[|split;[exact Tail|split;[exact H|split;[exact Ret|];change(8+(j+h)<=8+(11+229*size)+h);lia]]]]]]; [apply YaXv;[reflexivity|exact Frame]|apply YaT|exact Map].
Qed.
Theorem YkZo {F} (s t:state 64 F)tail nodes root bits live tag d width ret k:mapped s ->YqH s nodes bits live tag ->live root ->Ya s(strlit "d")d ->w2n d<=w2n bits ->w2n d<=width ->eval s(YvI 40)=Some(ValWord nodes) ->eval s(YvI 56)=Some(ValWord root) ->evaluate(YE1 tail,s)=(Some(panSem.Return ret),t) ->source_work YE(YE1 tail)s=Some k ->exists(u fin:state 64 F)h,mapped u/\ Yj u=Yj s/\ FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\ FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\ evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YE tail u=Some h/\ room t=room fin/\ k<=13+YabH width+h.
Proof.
intros M O Live D Cut Width Nodes Root E W.
destruct(YPB _ _ _ _ _ _ _ _ E W)as(n&last&a&Read&Body&A&R1& ->).
change(eval s(YvI 40)=Some n)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(YPB _ _ _ _ _ _ _ _ Body A)as(zero&next&b& [= <-] &More&B&R2& ->).
destruct(YPB _ _ _ _ _ _ _ _ More B)as(i&fin&c&Read&Run&C&R3& ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YvI 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YvI 56)=eval s(YvI 56))by(unfold YvI;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabW s nodes root)in*.
destruct(YaaY _ _ _ _ _ _(@Yacq F)Run C)as(u&j&h&Loop&J&End&H& ->).
pose proof(YabK entry u nodes bits live tag root d width None j M O Live ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]])ltac:(repeat(apply Yat;[discriminate|]);exact D) (YaT _ _ _)Cut Width Loop ltac:(discriminate)J)as Cost.
pose proof(proj1(Y6X(strlit "t")YsI eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(Y6X(strlit "value")YsI eq_refl entry u _ Loop)I)as Val.
unfold Yacm in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabW in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YI _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+YabH width+h);lia.
Qed.
Definition YkZp size:=option_map(fun search=>search+(1300+96*YrA size)) (YabX size).
End QdJp.
Module QdJq.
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
Import QQ Qap Qaz QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QOe QaR Qab Qa37 Qa2x Qsz Qbf QlO Qe9 QbZ QQx QdJn QdJp Qc6 QcM.
Lemma YkZq {F} (s t:state 64 F)ret k rest rate:has_heap s ->mapped s -> (forall u h,evaluate(YZ5,s)=(Some(panSem.Return ret),u) ->source_work YE YZ5 s=Some h ->h+rate*room u<=rest+rate*room s) ->evaluate(Yacv,s)=(Some(panSem.Return ret),t) ->source_work YE Yacv s=Some k ->k+rate*room t<=N.max 19(6+rest)+rate*room s.
Proof.
intros Hs M Tail E W;unfold Yacv in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaS in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Yacu)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Test.
- destruct(evaluate(YQa,s))as[[r|]u]eqn:R;[injection E as -> ->|exact(False_ind _(Yacx _ _ R))].
rewrite<-YaS in W;destruct(YaC YE YQa s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Yeg _ Yvy _ _ Yacy s _ _ _ M R ltac:(discriminate)H).
pose proof(N.mul_le_mono_l _ _ rate(proj1(YeB YQa s t _ ltac:(vm_compute;reflexivity)M Hs R eq_refl))).
change(1+(4+h)+rate*room t<=N.max 19(6+rest)+rate*room s);lia.
- rewrite(evaluate_eqn panLang.Skip)in E,W;cbn[evaluate_body]in E,W.
rewrite<-YaS in W;destruct(YaC YE YZ5 s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Tail _ _ E H);change(1+(5+h)+rate*room t<=N.max 19(6+rest)+rate*room s);lia.
Qed.
Theorem YkZr {F} (s t:state 64 F)size rest price ret k rate:has_heap s ->mapped s ->Ya s(strlit "klen") (n2w size) ->size+32<dimword 64 -> (forall fuel val(u:state 64 F)h,let cont:=set_clock fuel(set_var(strlit "eq")val s)in evaluate(YZ5,cont)=(Some(panSem.Return ret),u) ->source_work YE YZ5 cont=Some h ->h+rate*room u<=rest+rate*room s) ->Yad0 size rest=Some price ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->source_work YE YqM s=Some k ->k+rate*room t<=price+rate*room s.
Proof.
intros Hs M Len Fit Tail Quote E W;unfold Yad0 in Quote;destruct(YWS size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+N.max 19(6+rest))=Some price)in Quote;assert(P:price=8+p+N.max 19(6+rest))by congruence.
rewrite Yacw in E,W;destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&body&ls&sh&val&z&fin&j&h&A&L&Call&J&End&H&Same& ->).
cbn[extra.OPT_MMAP]in A;change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite Len in A;destruct(eval s Yo7),(eval s(Var Local(strlit "key")));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZn entry size p j Price eq_refl Fit J)as Cmp.
pose proof(YZw entry z _(proj1 M)Call)as Frame.
lazymatch type of End with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Eq:cont=set_clock(clock cont) (set_var(strlit "eq")val s))by(apply YaXv;[reflexivity|exact Frame]).
pose proof(YkZq cont fin ret h rest rate ltac:(rewrite Eq;exact Hs) (YI _ entry _ _ Call M)ltac:(intros u n;rewrite Eq;apply Tail)End H)as Post.
rewrite Eq in Post;rewrite Same;change(8+(j+h)+rate*room fin<=price+rate*room s);change(h+rate*room fin<=N.max 19(6+rest)+rate*room s)in Post;lia.
Qed.
Definition YkZs size:=match YkZp size with Some rest=>Yad0 size rest|None=>None end.
End QdJq.
Module QdJr.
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
Import QT QU QN Qap Qaz QAZ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QN QT Qa6 Qao Qbb Qgn Qzu.
Import QdJn QcM Qc6 QdJo QnJ Qau Qa8.
Definition YkZt {F}(s:state 64 F)hp r:=exists e:state 64 F,YGr e hp r/\memory s=memory e/\memaddrs s=memaddrs e/\globals s=globals e.
Lemma YkZu {F} (s t:state 64 F)hp r value ret k rate:mapped s ->Ya s(strlit "t")(Yq r) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YkZt s hp r ->12<=rate ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->source_work YE YjI s=Some k ->k+rate*room t<=1300+96*YrA(Yau r)+rate*room s.
Proof.
intros M T V(e&Ready&Mem&Dom&Gl)C E W.
destruct(YeUZ e hp r Ready)as(pos&next&live&slots&Rd&Pool&Bal&Nx&C2&Sb&An&S8).
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&val&z&u&j&h&A&L&Call&J&Tail&H&End& ->).
pose proof A as Args;pose proof L as Lookup.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A.
destruct(FLOOKUP(locals s) (strlit "key"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Te:Ya entry(strlit "t")(Yq r))by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(Val value))by reflexivity.
pose proof(YeUW e entry _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans(proj1 M)(eq_sym(proj1(proj1 Ready))))Mem Dom ltac:(change(globals entry)with(globals s);rewrite Gl;reflexivity)Te)as Re.
pose proof(YeUb e entry _ _ _ _ _ Pool Mem Dom)as Pe.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Tc:Ya cont(strlit "t")(Yq r))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof(YI _ entry _ _ Call M)as Mc.
destruct(YeUc entry z r hp pos next live slots value val Re M Ve Pe Bal Nx C2 Sb An S8 Call cont(proj1 Mc)eq_refl eq_refl eq_refl Tc)as(_&pos2&free2&next2&R2).
destruct Re as(_&_&Lay&Head&Hp&Low&Lim&Small&Fit&Large&Size&_).
destruct Lay as(_&_&_&_&_& (D&Cell) &_).
pose proof(YkZk entry z _ _ _ _ _ _ _ val j M Te Head Hp Low Lim D Cell Small Size Fit Large Call J(table_lanes r)rate eq_refl C)as Leaf.
destruct R2 as(_&_&_&H2&Hp2&Lo2&Hi2&Sm2&F2&L2&_).
pose proof(YkZm cont u _ _ _ _ _ ret h Mc Tc H2 Sm2 F2 Tail H hp(table_lanes r)rate eq_refl L2 Hp2 Lo2 Hi2 C)as Internal.
change(room cont)with(room z)in Internal.
rewrite End;change(4+(j+h)+rate*room u<=1300+96*YrA(Yau r)+rate*room entry);lia.
Qed.
End QdJr.
Module QdJs.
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
Import Qap Qaz QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QaR Qab QsX Qe9 QbZ QQx QeM QxY QdJq Qc6 QcM QAZ.
Definition set_leaf_branch:=Seq(If YmV YqD panLang.Skip)YqM.
Lemma YkZv {F} (s t:state 64 F)ret k a b rate: (forall u h,evaluate(YqD,s)=(Some(panSem.Return ret),u) ->source_work YE YqD s=Some h ->h+rate*room u<=a+rate*room s) -> (forall u h,evaluate(YqM,s)=(Some(panSem.Return ret),u) ->source_work YE YqM s=Some h ->h+rate*room u<=b+rate*room s) ->evaluate(set_leaf_branch,s)=(Some(panSem.Return ret),t) ->source_work YE set_leaf_branch s=Some k ->k+rate*room t<=N.max(5+a) (6+b)+rate*room s.
Proof.
intros First Cmp E W;unfold set_leaf_branch in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite YaS in W;cbn[work_layer]in W;rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s YmV)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Test.
- destruct(evaluate(YqD,s))as[[r|]u]eqn:R;[injection E as -> ->|exact(False_ind _(YaaO _ _ R))].
rewrite<-YaS in W;destruct(YaC YE YqD s)as(h&H);rewrite H in W;injection W as<-.
pose proof(First _ _ eq_refl H);change(1+(4+h)+rate*room t<=N.max(5+a) (6+b)+rate*room s);lia.
- rewrite(evaluate_eqn panLang.Skip)in E,W;cbn[evaluate_body]in E,W.
rewrite<-YaS in W;destruct(YaC YE YqM s)as(h&H);rewrite H in W;injection W as<-.
pose proof(Cmp _ _ E H);change(1+(5+h)+rate*room t<=N.max(5+a) (6+b)+rate*room s);lia.
Qed.
Definition YkZw size root:=option_map(fun comparison=>18+YK0 root(size*8)+N.max(5+(655+96*YrA size)) (6+comparison)) (YkZs size).
Eval vm_compute in(List.map(fun size=>YkZw size(n2w 1)) [20;28;32;52;60]).
End QdJs.
Module QdJt.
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
Import QQ Qap Qaz QT QU QN QdL QOe QaR Qa34 Qh3 QAh Qzu QdN Qes Qae QaL Qad Qil QsX QZ Qbe Qab Qa37 Qsz Qbf QlO Qe9 QbZ.
Import QQx QeM QxY QoE Qek QdJn QdJm Qc6 QcM QAZ.
Import QdJr QdJp QdJq QdJs QnJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma same_data {F}(s u:state 64 F)hp r:YkZt s hp r ->memory u=memory s ->memaddrs u=memaddrs s ->globals u=globals s ->YkZt u hp r.
Proof. intros(e&Ready&M&D&G)A B C;exists e;rewrite A,B,C;auto. Qed.
Theorem YkZx {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root bits live tag value ret k price free rec:tab=Yq rec ->size=Yau rec ->YkZt s heap rec ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->YqH s nodes bits live tag ->live root ->size*8<=w2n bits ->Yao s tab 56 root ->Ydj s tab free idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->YkZp size=Some price ->evaluate(YZ5,s)=(Some(panSem.Return ret),t) ->source_work YE YZ5 s=Some k ->forall lanes rate,stride=8*lanes ->12<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Tab Bytes Packet M T V K O Live Wbit(Dr&R)Head Hp Low Limit Min Next Layout Quote E W.
intros lanes rate Str Rate;unfold YkZp,YabX in Quote;destruct(YabB size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(5+(2+(5+(1+YabH(8*size)))))+(1300+96*YrA size))=Some price)in Quote.
assert(P:price=8+p+(5+(2+(5+(1+YabH(8*size)))))+(1300+96*YrA size))by congruence.
destruct(YkZn _ _ _ _ _ _ _ M K ltac:(pose proof(w2n_lt bits);lia)Price E W)as(cont&z&d&j&Same&D&Bound&Map&Setup&J&R1&Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in*.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_&_&_&_&_&_&_&_& (Dn&N) &_).
rewrite Same in Setup,J,D,Map.
destruct(YkZo st z YjI nodes root bits live tag d(8*size)ret j Map O Live D ltac:(lia)ltac:(lia) (Ydt st tab 40 nodes Ts Dn N) (Ydt st tab 56 root Ts Dr R)Setup J)as(u&fin&h&Mu&Frame&Tu&Vu&Alloc&H&R2&Prefix).
change(Yj u=Yj s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(U:YkZt u heap rec)by exact(same_data s u heap rec Packet Mem Dom Globals).
pose proof(YkZu u fin heap rec value ret h rate Mu ltac:(rewrite<-Tab;exact Tu')Vu' U Rate Alloc H)as Cost.
rewrite<-Bytes in Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
Theorem YkZy {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root bits live tag value ret k price free rec:tab=Yq rec ->size=Yau rec ->YkZt s heap rec ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->YqH s nodes bits live tag ->live root ->size*8<=w2n bits ->Yao s tab 56 root ->Ydj s tab free idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->YkZs size=Some price ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->source_work YE YqM s=Some k ->forall lanes rate,stride=8*lanes ->12<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Tab Bytes Packet M T V K O Live Bits Slot Head Hp Low Limit Min Next Layout Quote E W.
intros lanes rate Str Rate;unfold YkZs in Quote;destruct(YkZp size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(pose proof(w2n_lt bits);change(dimword 64)with 18446744073709551616 in*;lia).
eapply(YkZr s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in*.
refine(YkZx cont u tab heap idx size stride keys nodes order pos cap root bits live tag value ret h rest free rec Tab Bytes Packet M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lanes rate Str Rate);try assumption;try exact Slot;try exact Head;try exact Hp;try exact Layout;try exact O.
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Lemma YkZz {F} (s t:state 64 F)tab heap idx size stride cap ret k lanes rate free:stride=8*lanes ->12<=rate ->mapped s ->Ya s(strlit "t")tab ->Ydj s tab free idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->Yao s tab 0(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yi9 cap stride ->YjM cap stride ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->source_work YE YqD s=Some k ->k+rate*room t<=655+96*YrA size+rate*room s.
Proof.
intros Eq Rate Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&Last& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YkZk entry z tab heap free idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J lanes rate Eq Rate)as Bound.
pose proof(YI _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Yeg Yta Yvy _ _ YaaM st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YeB(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YeB q st u _ ltac:(vm_compute;reflexivity)Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*YrA size+rate*room entry);lia.
Qed.
Theorem Yka0 {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root live tag value ret k price free rec:tab=Yq rec ->size=Yau rec ->YkZt s heap rec ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YqH s nodes(n2w(size*8))live tag ->live root ->Yao s tab 56 root ->Ydj s tab free idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->YkZw size root=Some price ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_set)s=Some k ->forall lanes rate,stride=8*lanes ->12<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Tab Bytes Packet M T V O Live Root Head Hp Low Lim Min Next Layout Quote E W.
intros lanes rate Eq Rate;unfold YkZw in Quote;destruct(YkZs size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+YK0 root(size*8)+N.max(5+(655+96*YrA size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+YK0 root(size*8)+N.max(5+(655+96*YrA size)) (6+cmp))by congruence.
pose proof Layout as((Hdr&RN&RO) &RK&Room&Count&Sz&Len&Str&Ks&Ns&_).
change(w2n Yy)with 2952790016 in RO.
assert(Fits:Yi9 cap stride/\ YjM cap stride).
{ unfold Yi9,YjM;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YPB _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(YPB _ _ _ _ _ _ _ _ Body A)as(v&mid&b&_&B&J&R2& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=YK0 root(size*8)).
{ eapply(YaYj entry tab(n2w size)nodes root live tag(size*8)M eq_refl);[| | |exact Call|discriminate|exact Cost].
- intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];assumption.
- intro;rewrite word_mul_n2w;split;assumption.
- rewrite w2n_n2w,N.mod_small by lia;lia. }
pose proof(YzB entry z _(proj1 M)Call)as Frame.
destruct(YPB _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&_&End&H1&R4& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YI _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydj st0 tab free idx cap stride)by(unfold Ydj,Yl in*;rewrite Mem,Dom;exact Head).
assert(Hp0:Yn st0 heap)by(unfold Yn;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yao s tab off w ->Yao st0 tab off w)by(unfold Yao,Yl;intros;rewrite Mem,Dom;assumption).
assert(Lu:YdQ st0 tab keys nodes order pos size stride cap)by(unfold YdQ,Yao,Yl in*;rewrite Dom,Mem;exact Layout).
assert(Ou:YqH st0 nodes(n2w(size*8))live tag)by(unfold YqH,Yly,YfQ in*;rewrite Dom,Mem;exact O).
pose proof(YkZv st0 last ret h1(655+96*YrA size)cmp rate(fun u n=>YkZz st0 u tab heap idx size stride cap ret n lanes rate free Eq Rate Map Ts Hu Hp0 Low Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits)) (fun u n Run Work=>YkZy st0 u tab heap idx size stride keys nodes order pos cap root(n2w(size*8))live tag value ret n cmp free rec Tab Bytes(same_data s st0 heap rec Packet Mem Dom Gl)Map Ts Vs Len0 Ou Live ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Slots _ _ Root)Hu Hp0 Low Lim Min Next Lu Cmp Run Work lanes rate Eq Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End QdJt.
Module QdJu.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QN QT QsX Qa6 Qao Qbb Qgn QdL.
Import Q6L.
Import alignment.
Import Parameters.
Import Q8y QaBb Qab.
Import QdJs.
Definition Yka1(size:N):=match YkZw size(n2w 1)with Some k=>k|None=>0 end.
Lemma Yka2 size root:size=20 \/size=28 \/size=32 \/size=52 \/size=60 ->root<>n2w 0 ->YkZw size root=Some(Yka1 size).
Proof.
intros Width NZ;unfold YkZw,YK0,YaYh.
destruct(bool_decide(root=n2w 0))eqn:R;[apply bool_decide_spec in R;contradiction|].
destruct Width as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity.
Qed.
End QdJu.
Module QdJv.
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
Import QQ Qap Qaz QT QU QN QdL QaR Qes Qae QaL Qad QZ Qab Qsz Qe9 QbZ.
Import QeM QxY QoE Qek QdJn QdJm Qc6 QcM QAZ.
Import QnJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa8 QdJt Qdj QdJu Qd4.
Lemma Yka3 {F}(s t:state 64 F)other ret k rate n:Ya s(strlit "leaf")(n2w 0) -> (forall u j,evaluate(YqD,s)=(Some(panSem.Return ret),u) ->source_work YE YqD s=Some j ->j+rate*room u<=n+rate*room s) ->let p:=Seq(If YmV YqD panLang.Skip)other in evaluate(p,s)=(Some(panSem.Return ret),t) ->source_work YE p s=Some k ->k+rate*room t<=5+n+rate*room s.
Proof.
intros Zero Arm p E W.
assert(G:eval s YmV=Some(ValWord(n2w 1)))by(cbn[YmV eval];rewrite Zero;reflexivity).
unfold p in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaS in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in E,W;cbn[evaluate_body]in E,W;rewrite G in E,W.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in*.
destruct(evaluate(YqD,s))as[[r|]u]eqn:R.
- injection E as -> ->;rewrite<-YaS in W.
destruct(YaC YE YqD s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Arm _ _ eq_refl J).
change(1+(4+j)+rate*room t<=5+n+rate*room s);lia.
- exact(False_ind _(YaaO s u R)).
Qed.
Theorem Yka4 {F} (s t:state 64 F)tab next cap size ret k free hp stride lanes rate:mapped s ->Ya s(strlit "t")tab ->Yep s tab ->Ydj s tab free next cap stride ->Yn s hp ->w2n tab+88<=w2n hp ->w2n hp<=w2n Yy ->Yao s tab 0(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yi9 cap stride ->YjM cap stride ->stride=8*lanes ->12<=rate ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_set)s=Some k ->k+rate*room t<=702+96*YrA size+rate*room s.
Proof.
intros Map T Empty Head Hp Low Lim Len Sm Size Fit Big Eq Rate E W.
destruct(YPB _ _ _ _ _ _ _ _ E W)as(len&u&c1&_&E1&W1&R1& ->).
destruct(YPB _ _ _ _ _ _ _ _ E1 W1)as(vstride&v&c2&_&E2&W2&R2& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ E2 W2)as(vs&b&ls&rt&val&z&u2&j&h&A&L&Call&J&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Te:Ya entry(strlit "t")tab)by reflexivity.
pose proof(YaZK entry tab Te Empty _ _ _ Call ltac:(discriminate)J)as Lookup.
pose proof(YaZJ entry z tab val Te Empty Call)as ->.
pose proof(YaaQ entry z tab _ Te Empty Call)as Mem;change(memory z=memory s)in Mem.
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
pose proof(YI _ _ _ _ Call(Map:mapped entry))as Mz.
destruct(YPB _ _ _ _ _ _ _ _ Tail H)as(keys&last&cost&_&Final&Work&R4& ->).
lazymatch type of Final with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YzB entry z _(proj1 Map)Call)as Frame.
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Hd:Ydj st0 tab free next cap stride)by(unfold Ydj,Yl in*;change(memory st0)with(memory z);change(memaddrs st0)with(memaddrs z);rewrite Mem,Dom;exact Head).
assert(Ln:Yao st0 tab 0(n2w size))by(unfold Yao,Yl;change(memory st0)with(memory z);change(memaddrs st0)with(memaddrs z);rewrite Mem,Dom;exact Len).
assert(Ptr:Yn st0 hp)by(unfold Yn;rewrite Gl;exact Hp).
pose proof(Yka3 st0 last _ ret cost rate(655+96*YrA size)Zero(fun u j=>YkZz st0 u tab hp next size stride cap ret j lanes rate free Eq Rate Mz T0 Hd Ptr Low Lim Ln Sm Size Fit Big)Final Work)as Price.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+cost))))+rate*room last<=702+96*YrA size+rate*room st0);lia.
Qed.
Lemma Yka5 size:Ylj size ->702+96*YrA size<=Yka1 size.
Proof. intros[[->|[->|[->| ->]]]| ->];vm_compute;discriminate. Qed.
Theorem Yka6 {F} (s t:state 64 F)hp r value ret k rate:YGr s hp r ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->12<=rate ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_set)s=Some k ->k+rate*room t<=Yka1(Yau r)+rate*room s.
Proof.
intros Ready V Rate Run Work.
pose proof Ready as(M&T&Hp&Lim&Base&Width&S8&Data).
destruct Data as(Half&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Before&Shape).
pose proof Lay as((B&NR&OR) &_&KR&_&Sz&Len&_).
assert(Low:w2n(Yq r)+88<=w2n hp)by lia.
assert(Min:2<=Yc5(table_arrays_at r))by(unfold Yc5;lia).
destruct Shape as[(_&Empty&_)|(_&root&tag& (Index&_))].
- rewrite YGa in OR.
pose proof(Yka5 _ Width)as Le.
refine(N.le_trans _ _ _(Yka4 s t _ _ _ _ ret k _ hp _(table_lanes r)rate M T Empty Head Hp Low Lim Len _ _ _ _ eq_refl Rate Run Work) (proj1(N.add_le_mono_r _ _ _)Le)).
all:try(unfold Yi9,YjM;intros d[->|[->| ->]]);change(dimword 64)with 18446744073709551616;nia.
- destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
rewrite word_mul_n2w in Tree.
assert(NZ:root<>n2w 0)by(intro E;specialize(Before root Top);rewrite E in Before;change(0<0<w2n next)in Before;lia).
refine(Yka0 s t _ hp next _ _ _ _ _ pos _ root live tag value ret k _ _ r eq_refl eq_refl _ M T V Tree Top Root Head Hp Low Lim Min ltac:(lia)Lay(Yka2 _ _ _ NZ)Run Work(table_lanes r)rate eq_refl Rate).
+exists s;auto.
+unfold Ylj in Width;tauto.
Qed.
End QdJv.
Module QdJw.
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
Import QT QN QaA QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAF QjA Qeg QUd.
Import Parameters.
Import Qdm QdJv QdJu QnJ Qau Qd4 Qc6 QcM QbZ Qap Qaz QJ.
Open Scope N_scope.
Lemma Yka7 n:Ylj n ->Yka1 n<=60718.
Proof. intros[[->|[->|[->| ->]]]| ->];vm_compute;discriminate. Qed.
Definition Yka8 {F} root(start:state 64 F):=forall u,reached root start(Yh guestFn_htab_set)u ->exists hp r,YGr u hp r.
Theorem union_write_credit {F} root(start s t:state 64 F)k rate:Yka8 root start ->reached root start YIk s ->mapped s ->12<=rate ->evaluate(YIk,s)=(None,t) ->source_work YE YIk s=Some k ->k+rate*room t<=60728+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")Ybkv(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(Ykz _ _ _ _ Run))]. }
destruct(P _(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(hp&row&Ready).
destruct(Y2K _ _ _ Look)as(tab&key&val&_&T&K&V).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YaC YE(Yh guestFn_htab_set)en)as(j&J).
pose proof(Yka6 en z hp row(Word val)rv j rate Ready V Rate Exec J)as Cost.
pose proof(Yka7 _(proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold YIk in Work;rewrite YaS in Work;cbn[work_layer]in Work;unfold YgT in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(Ykz _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(6+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.
End QdJw.
Module Qnf.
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
Import QaR Qe9 Qaz QbZ Qap QT QN QdY QhR Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qxb QJ Qch.
Import alist.
Import QiX.
Import Qrk Qkz.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition Yka9:YbP:=(alloc_name,([],0)).
Definition lethal(p:prog 64):bool:=match p with panLang.Raise tag _=>negb(Yd0 tag evm_tag)|_=>false end.
Definition YkaA(k:option(option(varkind*mlstring)*option(mlstring*(mlstring*prog 64)))):bool:=match k with Some(_,Some(tag,_))=>Yd0 tag evm_tag|_=>true end.
Definition gap_of f(l:renv) (args:list(exp 64)):N:=if Yd0 f alloc_name then match args with[e]=>fst(flat(range l e))|_=>0 end else 0.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list YbP.
Variable R:list YbP.
Fixpoint awalk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>if lethal p then Some 0 else if special(Yka9::R)p then match p with|Seq a b=>if YKW a then plus(Some 1) (plus(Yyb T X l a) (option_map(fun n=>n-C) (awalk fuel(stay a l)b)))else plus(Some 1) (plus(awalk fuel l a) (if gone l a then Some 0 else awalk fuel(behind a l)b)) |If e a b=>let g:=flat(range l e)in plus(Some(YE p)) (if snd g=?0 then awalk fuel(refine e false l)b else if 1<=?fst g then awalk fuel(refine e true l)a else match awalk fuel(refine e true l)a,awalk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end) |Dec x _ e q=>plus(Some(YE p)) (awalk fuel(setr x(range l e)l)q) |DecCall x sh f args q=>plus(Some(YE p)) (match Ybp R f(List.map(range l)args)with Some n=>plus(Some n) (awalk fuel(rdrop x l)q)|None=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*gap_of f l args) (awalk fuel(rdrop x l)q))else None end) |panLang.Call kind f args=>if negb(YkaA kind)then walk C T X P fuel l p else if Yg5 p then plus(Some(YE p)) (plus(Ybp R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>awalk fuel[]h|_=>Some 0 end))else None|_=>Yyb T X l p end else Yyb T X l p end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YvT root start f args out.
Hypothesis Xs:YBe root start X.
Definition Ybx(a:YbP):Prop:=forall ps body sh,FLOOKUP Yi(fst a)=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,reached root start body s ->mapped s ->has_heap s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged(fst(snd a))vs ->YcD C s body(snd(snd a)).
Lemma YFE a:Ycf C root start a ->Ybx a.
Proof. intros H ps body sh D s vs Re M Hp Lo Sh V;exact(YkZa C s body _(H ps body sh D s vs Re M Hp Lo Sh V)). Qed.
Hypothesis Ps:List.Forall(Ycf C root start)P.
Hypothesis Rs:List.Forall Ybx R.
Lemma YkaB f es n vs body ls sh(s:state 64 F)l:Ybp R f(List.map(range l)es)=Some n ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->knows s l ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->YcD C(set_locals ls(dec_clock s))body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as[|[g[pats k]]r Hd Hr IH];cbn[Ybp]in Q;[discriminate Q|].
destruct(Ydr f g)as[->|Df];cbn[andb]in Q;[|exact(IH Hr Q)].
destruct(Qfb.fits _ pats)eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D(set_locals _(dec_clock s))vs Rb M H eq_refl Shp(fits_sound _ _ _ Ft A)).
Qed.
Lemma leaf_alive l p n(s:state 64 F):Yyb T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YcD C s p n.
Proof. intros Q Re M H K;destruct(YNG T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(Ysv C s p n Fl M H B). Qed.
Theorem YkaC fuel:forall p l n(s:state 64 F),awalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YcD C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[awalk]in Q].
destruct(lethal p)eqn:Le.
{ injection Q as<-;destruct p;try discriminate Le;apply YkZe;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(special(Yka9::R)p)eqn:Sp;[|exact(leaf_alive l p n s Q Re M H K)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(leaf_alive l _ n s Q Re M H K).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YXV;intros v V Shp.
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(YKW p1)eqn:Cp;apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
+destruct(awalk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
destruct(YNG T X root start Ts Xs l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply YkZd;[exact M|exact H|exact Fl|exact B|intros u E;exact(YkVU s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(YkVa p1 l s u K E)).
+apply YjP;[exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkVb p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YI _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YkZc;intros w V.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(awalk fuel _ p1)as[a|];[|discriminate Q];destruct(awalk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(Yjx C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(awalk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(awalk fuel _ p2)as[b|];[|discriminate Q];injection Q as<-.
exact(Yjx C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(YkaA kind)eqn:Hk;cbn[negb]in Q;[|exact(YkZa C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
apply alive_call;[exact M| |exact Pure| |].
+intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(YkaB _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+intros dst tag key hd ->;cbn[YkaA]in Hk;destruct(Ydr tag evm_tag);[assumption|discriminate Hk].
+intros dst tag key hd en ->Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->).
assert(Cont:forall b,awalk fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YcD C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth)). }
destruct(Ybp R _ _)as[a0|]eqn:Rt.
+apply YgJ in Q as(a&b& [= <-] &Qb& ->);apply Yxp;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(YkaB _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply YgJ in Q as(a&b&Qa&Qb& ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
destruct(awalk fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply YDh;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
*intros body ls rt En r t k E Nt W;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(proj1(YGj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
*intros body ls rt v z En E Fr;unfold gap_of.
destruct(Ydr f alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as<-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
  Definition YkaD fuel(a:mlstring*list rng):list YbP:=match FLOOKUP Yi(fst a)with None=>R|Some(ps,(p,_))=>match awalk fuel(List.combine(List.map fst ps) (snd a))p with None=>R|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma YkaE fuel a:List.Forall Ybx(YkaD fuel a).
Proof.
unfold YkaD;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(awalk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in*;rewrite D in D';injection D' as<- <- <-.
refine(YkaC fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition Ygn C T X P fuel l R:list YbP:=List.fold_left(fun R a=>YkaD C T X P R fuel a)l R.
Lemma YOt {F:Type} root(start:state 64 F)C T X P fuel l:(forall f args out,T f args=Some out ->YvT root start f args out) ->YBe root start X ->List.Forall(Ycf C root start)P ->forall R,List.Forall(Ybx C root start)R ->List.Forall(Ybx C root start) (Ygn C T X P fuel l R).
Proof. intros Ts Xs Ps;induction l as[|a l IH];intros R E;[exact E|unfold Ygn in*;cbn[List.fold_left];apply IH;exact(YkaE C T X P R root start Ts Xs Ps E fuel a)]. Qed.
End Qnf.
Module QdJx.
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
Import Qb4 QaR Qe9 QU Qaz QbZ QT QN QQ QdY.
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
Import QN QT QU Qaa Qa1 Qbb QfR QZ Qag QaP Qat QZ0.
Import alignment.
Import Qau Qa8.
Import Qgl QdN QG.
Import QN QT QU QZ Qaa QQ Qab Qa1 Qgb Qi7 QJ QaP Qat QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qgl.
Import Qaz Qh5 Qa6 Qao Qgn QdL Qb4 Qrl Q6L Q8y QXJ Qg7 QaBb QaT.
Import Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbL.
Import QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QCh QdB QG Qau QBR QAN QQ.
Import QcIz QcIv Qey Qw5 QcJ0.
Import Qx9 QZ0 Qat.
Import QcJ2 QcJ3 QcJ4.
Import QcJ7 Qab.
Import QcJ9 Q2f Qi7.
Import QcJA.
Import QcJB QcJC.
Import QcJD QT.
Import QcJE QcJ0 QcJF QHG Qag QJ.
Import Qs5 QsA QcJH QcJJ Qpp QcJP QcJO QcJQ QcJS QcJZ QTU Qaz QbZ.
Local Opaque source_work.
Local Abbreviation Ybr:=(Qb4.Ybr).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import QdB QCh Q8W QdIN QdIO QdIP QdIQ QcJa Qx9 QcJ2 QcJ4.
Local Definition sourceBase:N:=2701131776.
  Lemma YkaF {F}(s:state 64 F)hp tab segs owns:Yov s hp tab 20 24 segs owns ->exists ks ns ord pos cap,YdQ s tab ks ns ord pos 20 24 cap/\w2n ord+(cap+1)*8<=w2n hp/\2<=cap/\ Yl s tab 80=panSem.Word(n2w cap) /\Ywl segs tab 24 ks ns ord cap.
Proof.
intros[Empty|(Pop&_)].
- destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
exists ks,ns,ord,(n2w 0),(2*half);split;[exact Layout|split;[exact End|split;[lia|split;[exact(proj2(Head 80(n2w(2*half))ltac:(auto)))|exact Sep]]]].
- destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&H) &_).
exists ks,ns,ord,pos,(2*half);split;[exact Layout|split;[exact End|split;[lia|split;[exact(proj2(H 80(n2w(2*half))ltac:(auto)))|exact Sep]]]].
Qed.
Lemma YkaG {F}(s:state 64 F)hp tab segs owns:Yov s hp tab 20 24 segs owns ->YVl s hp tab 20 24 segs tab 88.
Proof.
intros Index;destruct(YkaF s hp tab segs owns Index)as(ks&ns&ord&pos&cap&Lay&End&Min&Cap&Sep).
exists ks,ns,ord,pos,cap;split;[exact Lay|split;[exact End|split;[exact Min|split;[exact Cap|split;[exact Sep|]]]]].
left;split;reflexivity.
Qed.
Lemma YkaH {F}(s:state 64 F)hp tab segs owns:Yov s hp tab 20 24 segs owns ->w2n tab+88<=w2n hp.
Proof.
intros Index;destruct(YkaF s hp tab segs owns Index)as(ks&ns&ord&pos&cap&Lay&End&_).
destruct Lay as((Nf&Nr&_) &Kf&Kr&_);lia.
Qed.
Theorem YkaI {F}(X Y:word 64->N->Prop)(start en z:state 64 F)v hp acc rows R out Q parts records zones bs r8 r24:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Ypx X en hp acc rows R out Q ->Yz6 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yq r8) ->Yl en bs 24=Word(Yq r24) ->YaD en hp r8 ->YaD en hp r24 ->Yau r8=20 ->Yau r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->evaluate(listbody,en)=(Some(panSem.Return v),z) ->exists tab,FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord tab) /\YSf z tab(YCv 24).
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 Run.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QcJa.Yhxr in At,Run;unfold QcJa.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(sr&u1&E1&Run1&Z1);clear Run.
pose proof(QcJa.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yq r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QcJa.one_shape _ _ _ E1)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(cp&u2&E2&Run2&Z2);clear Run1.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QcJa.one_shape _ _ _ E2)))as At2.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(iv&u3&E3&Run3&Z3);clear Run2.
assert(Siv:One=shape_of iv)by(cbn[eval]in E3;injection E3 as<-;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 Siv))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")iv _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YNs X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yq r24))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3 Siv.
destruct(seq_split _ _ s3 u3 _ Run3 ltac:(vm_compute;reflexivity)(or_intror(ex_intro _ v eq_refl)))as(s4&Lp1&Run4);clear Run3.
pose proof(Yhvo X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yap _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QcJa.Yhxq in*;destruct(returned_decl _ _ _ _ _ _ _ Run4)as(ar&u5&E5&Run5&Z5);clear Run4.
pose proof(QcJa.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YC.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yq r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QcJa.one_shape _ _ _ E5)))as At5;clear At4.
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YNs X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yq r8))by(unfold s5,Ya;looks;reflexivity).
clearbody s5;assert(Ok:Some(panSem.Return v)=None \/exists w,Some(panSem.Return v)=Some(panSem.Return w))by(right;exists v;reflexivity).
destruct(seq_split _ _ s5 u5 _ Run5 eq_refl Ok)as(s6&A6&Run6);destruct(seq_split _ _ s6 u5 _ Run6 eq_refl Ok)as(s7&A7&Run7).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))(seq_right_run _ _ _ _ A7))as At7.
destruct(YEQ _ _ _ _ A6)as(c6&_& ->);destruct(YEQ _ _ _ _ A7)as(c7&_& ->).
set(s7:=set_var(strlit "i")c7 _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YNs X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yq r8))by(unfold s7,Ya;looks;exact L5).
clearbody s7;destruct(seq_split _ _ s7 u5 _ Run7 ltac:(vm_compute;reflexivity)Ok)as(s8&Lp2&Run8).
pose proof(Yhvp X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
pose proof Cat8 as(M8&_& (hp' &rows' &Q' &parts' &records' &zones' &_&Rd' &Wc') &Keep8).
destruct(Yhvi X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8(n2w 0))as(E' &T).
assert(S0:sem s8 hp' rows' R out Q' records' zones'(n2w 0)[]s8).
{ pose proof(YhtZ X s8 hp' acc rows' R out Q' records' zones' Rd' M8)as E0;pose proof E0 as(_&_&_& (h&H&_) &_);split;[exact E0|exists h;split;[exact H|intros x c[]]]. }
destruct(proj2(T s8 u5 _ S0 Run8)v eq_refl)as(Enc&_).
pose proof Wc' as(Dir&_);pose proof Dir as(_&Name&_&_&Index&_).
pose proof(YkaG s8 hp' acc parts' _ Index)as Piece.
pose proof(Yhsy X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' _ _(or_introl Piece))as Away.
assert(Room:w2n acc+88<=w2n hp')by exact(YkaH s8 hp' acc parts' _ Index).
pose proof(Yhtb s8 hp' R out records' zones' u5 acc 88 24 Enc Away Room ltac:(vm_compute;discriminate))as Cell.
destruct(YkMa s8 hp' acc parts' records' zones' M8 Dir)as(_&pos& (Dom&Slot) &Le).
pose proof Enc as(Mu&_&Gl&_).
exists acc;split;[rewrite Z1,Z2,Z3,Z5;change(FLOOKUP(globals u5)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gl by discriminate;exact Name|].
exists pos;split;[|exact Le].
rewrite Z1,Z2,Z3,Z5;split;[change(memaddrs u5(acc+n2w 24)%w);rewrite(proj2 Mu),<-(proj2 M8);exact Dom|change(Yl u5 acc 24=panSem.Word pos);rewrite Cell;exact Slot].
Qed.
End QdJx.
Module QdJy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QG Qaq QJ SiteTracker Qav.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qano Qanl Qaey QcC QSc Qey QcF.
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation replay:=(Yh guestFn_validate_block_access_list_gas_limit).
Local Definition shape(p:prog 64):bool:=match p with Dec a _ _(Dec b _ _ _)=>bool_decide(a=strlit "items") &&bool_decide(b=strlit "cap")|_=>false end.
Local Definition named(f:funname):=bool_decide(f=strlit "validate_block_access_list_gas_limit").
Local Example origin_checked:forallb(Yrn shape named)(functions guestAst)=true/\ forallb(YaF(Yip shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\ guest_callers(strlit "validate_block_access_list_gas_limit")=[strlit "execute_block"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YkaJ {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start replay entry ->exists en site caller args ls rt,reached QG.entry_call start block en/\lreach block en site caller/\ YN site(strlit "validate_block_access_list_gas_limit")args/\QJ.entry_call caller(strlit "validate_block_access_list_gas_limit")args replay ls rt/\entry=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct origin_checked as(D&Parents&Names).
destruct(Ygi shape(fun _=>false)named D Parents QG.entry_call start entry replay C eq_refl eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(YPj _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Yf2 _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
pose proof(YbD _ _ _ _ _ _ _ _ _ Earlier Call Act)as Visited.
pose proof(Yf2 _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdOy(functions guestAst)name params pc r(strlit "validate_block_access_list_gas_limit")args DF A)as Owner.
change(List.In name(guest_callers(strlit "validate_block_access_list_gas_limit")))in Owner;rewrite Names in Owner;destruct Owner as[<-|[]].
rewrite(proj2 ProofBatch0060.QSc.declarations)in Decl;injection Decl as _<- _.
exists(set_locals bindings(dec_clock s)),q,u,args,ls,sh;auto.
Qed.
End QdJy.
Module QdJz.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 QdJ7 QrO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y62.
  Definition sharp_bloom_table:specs:=[(strlit "heap_mark",Yfl 2);(strlit "heap_release",Yfl 5);(strlit "alloc",Yfl 84);(strlit "keccak256",priced sharp_price YkQu)].
Lemma sharp_bloom_table_ok F:@specs_ok F sharp_bloom_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkQr);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply keccak_spec|apply specs_nil].
Qed.
Definition sharp_entry_price:N:=sharp_base+2000.
Definition bit_state h m b p n a0(l:env) (_:world) (a:N):Prop:=exists j,j<=3/\ l=[(strlit "idx",ValWord(n2w(2*j)));(strlit "h",ValWord h);(strlit "mark",ValWord m);(strlit "bloom",ValWord b);(strlit "entry",ValWord p);(strlit "n",ValWord n)] /\a<=a0+200*j.
Lemma sharp_short n:n<136 ->sharp_steps n=sharp_base.
Proof. intro H;unfold sharp_steps;rewrite(N.div_small n 136 H),N.min_0_l;lia. Qed.
Local Opaque sharp_steps.
Theorem sharp_entry_spec F:@spec_ok F(strlit "add_to_bloom") (guarded YkRA(fun _=>sharp_entry_price)entry_in).
Proof.
apply(body_ok F sharp_bloom_table 30 _ _ _ _ _(sharp_bloom_table_ok F)YkQq eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[b]|?|? ?] [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold YkRA in Few;unfold guestFn_add_to_bloom,sharp_bloom_table;open_step.
walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
all:pose proof(sharp_short _ Few)as St.
all:repeat match goal with H:_<=sharp_price _|-_=>cbn[sharp_price]in H;rewrite St in H end.
all:try(apply Hx;unfold after,sharp_entry_price in*;lia).
match goal with H:YkQu _ _|-_=>cbn[YkQu]in H;specialize(H Few);rename H into In end.
match goal with|- goes _ _ _[(_,_);(_,ValWord ?h);(_,ValWord ?m);_;_;_]_ _ _ _ _ _=>apply(Ye1(bit_state h m b p n(sharp_base+400))) | |- goes _ _ _[(_,_);(_,panSem.Val(Word ?h));(_,panSem.Val(Word ?m));_;_;_]_ _ _ _ _ _=>apply(Ye1(bit_state h m b p n(sharp_base+400)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u a(j&Le& -> &Pay);reduce;split;[apply Hx;unfold after,sharp_entry_price in*;lia|split;intro G].
- assert(Lt:j<3).
{ destruct(N.eq_dec j 3)as[->|D];[exfalso;apply YsW in G;vm_compute in G;discriminate G|lia]. }
walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
exists(j+1);split;[lia|split;[rewrite word_add_n2w;replace(2*j+2)with(2*(j+1))by lia;reflexivity|unfold after in*;lia]].
- walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
apply Hr;[unfold after,sharp_entry_price in*;lia|exact In].
Qed.
Definition sharp_log_table:specs:=[(strlit "memzero",guarded fits YZt(fun _ _=>True));(strlit "add_to_bloom",guarded YkRA(fun _=>sharp_entry_price)entry_in)].
Lemma sharp_log_table_ok F:@specs_ok F sharp_log_table.
Proof. apply specs_cons;[apply YkQn|apply specs_cons;[apply sharp_entry_spec|apply specs_nil]]. Qed.
Definition YkaK:N:=sharp_entry_price+100.
Definition YkaL:N:=sharp_entry_price+YkaK*2^63+300.
Definition YkaM:N:=6000+YkaL*3888119743.
Definition log_state p n logs(o:panSem.v 64)a0(l:env) (_:world) (a:N):Prop:=exists i,inside p(8*i) /\ l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "logs",ValWord logs);(strlit "out",o)] /\a<=a0+YkaL*i.
Definition topic_state i p n logs(o:panSem.v 64)log nt a0(l:env) (_:world) (a:N):Prop:=exists j,j<2^63/\ l=[(strlit "j",ValWord(n2w j));(strlit "nt",ValWord nt);(strlit "log",ValWord log);(strlit "i",ValWord i);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "logs",ValWord logs);(strlit "out",o)] /\a<=a0+YkaK*j.
Ltac few_bytes:=match goal with|- YkRA _=>vm_compute;reflexivity end.
Theorem YkaN F:@Yb9 F YE(Yh guestFn_logs_bloom)YkaM.
Proof.
refine(YqE F sharp_log_table 30 _[strlit "logs";strlit "out"]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs as[|lg[|o[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=YkaM);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=YkaM).
assert(Hx:forall k,k<=YkaM ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=YkaM ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=YkaM)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as[[lg]|?|? ?].
2,3:unfold guestFn_logs_bloom,sharp_log_table;open_step;gwalk;try solve[settle];apply Hx;YYx;unfold after,YkaM in*;lia.
unfold guestFn_logs_bloom,sharp_log_table;open_step.
gwalk;try solve[settle];try(apply Hx;YYx;unfold after,YkaM in*;lia).
match goal with|- goes _ _ _[_;(_,panSem.Val(Word ?x));(_,panSem.Val(Word ?y));_;_]_ _ _ _ _ _=>generalize x y end.
intros p n;apply(Ye1(log_state p n lg o 5000)).
{ exists 0;split;[left;reflexivity|split;[reflexivity|YYx;unfold after in*;lia]]. }
intros l u a(i&In& -> &Pay);reduce;pose proof(Y5M _ _ In)as Top;unfold Yhd in Top.
assert(Rest:a<=YkaM-900)by(unfold YkaM;nia).
split;[apply Hx;unfold after,YkaM in*;lia|split;intro G].
2:{ gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,YkaM in*;lia. }
split;[apply Hx;unfold after,YkaM in*;lia|intro D].
pose proof(next_cell p i In D)as In';clear D;pose proof(Y5M _ _ In')as Top';unfold Yhd in Top'.
assert(Room:a+YkaL<=YkaM-900)by(unfold YkaM;nia).
match goal with|-context[(strlit "log",panSem.Val(Word ?x))]=>generalize x end;intro log.
gwalk;try solve[settle|few_bytes];try(apply Hx;YYx;unfold after,YkaL in*;lia).
match goal with|-context[(strlit "nt",panSem.Val(Word ?x))]=>generalize x end;intro nt.
apply(Ye1(topic_state(n2w i)p n lg o log nt(a+sharp_entry_price+150))).
{ exists 0;split;[reflexivity|split;[reflexivity|unfold after in*;lia]]. }
intros l u' b(j&Small& -> &Cost);reduce.
assert(Full:b+sharp_entry_price+100<=a+YkaL)by(unfold YkaL;change(2^63)with 9223372036854775808 in*;unfold YkaK in*;nia).
split;[apply Hx;unfold after;lia|split;intro G'].
- apply YsW in G';assert(Vj:w2n(n2w j:word 64)=j)by(apply small_word;unfold wrap;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkRD _ _ G' ltac:(rewrite Vj;exact Small))as Next;rewrite Vj in Next.
gwalk;try solve[settle|few_bytes];try(apply Hx;unfold after in*;lia).
exists(j+1);split;[exact Next|split;[rewrite word_add_n2w;reflexivity|unfold after,YkaK in*;lia]].
- split;[apply Hx;unfold after;lia|].
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]].
unfold after,YkaL in*;change(2^63)with 9223372036854775808 in*;unfold YkaK in*;nia.
Qed.
End QdJz.
Module QxM.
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
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY Qs5 QBG QB4 QDY QES QdJ8 QdIm QbQ QJ Qi2 QrO Qbf Qpn QsA Qpp QdJe QdJ9 QdJ7 QdJz QdIt QdIs QcJT QEs.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YkaO:N:=10000.
Lemma YkaP F:@Yb9 F YE(Yh guestFn_u256_to_be_min)YkaO.
Proof.
refine(Yhxf[(strlit "u256_byte_length",_);(strlit "u256_limb",_)]20 _[strlit "a";strlit "out"]_ _ _);[tables;[exact(Yhx3 F)|exact(Yhwy F)]|].
intros[|a[|o[|? ?]]]w kx L Hx;try discriminate L;clear L;unfold YkaO in Hx.
unfold guestFn_u256_to_be_min;walk;try solve[apply Hx;unfold after;lia].
match goal with H:YEO 0 32(panSem.Val(Word ?len)) |- goes _ _ _ _ ?w _ _ _ _ _=>unfold YEO in H;apply(Ye1(fun l _ a0=>exists c:word 64,l=[(strlit "i",ValWord c);(strlit "len",ValWord len);(strlit "a",a);(strlit "out",o)] /\w2n c<=w2n len/\a0<=600+250*w2n c))end.
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia].
- intros l w2 a0(c& -> &Le&Co);reduce;split;[apply Hx;unfold after;lia|split;intro G].
+apply lower_test in G;assert(E:=add_one c ltac:(unfold wrap;lia)).
destruct o as[[o]|?|? ?];walk;try solve[apply Hx;unfold after;lia].
all:eexists;split;[reflexivity|rewrite E;unfold after;lia].
+walk;apply Hx;unfold after;lia.
Qed.
Definition YkaQ f:=match FLOOKUP Yi f with Some(ps,_)=>ps|None=>[]end.
Local Transparent Yi guestAst.
Lemma YkaR:Yk4(strlit "compute_requests_hash") (YkaQ(strlit "compute_requests_hash")) (Yh guestFn_compute_requests_hash)One/\ Yk4(strlit "logs_bloom") (YkaQ(strlit "logs_bloom")) (Yh guestFn_logs_bloom)One/\ Yk4(strlit "trie_lookup") (YkaQ(strlit "trie_lookup")) (Yh guestFn_trie_lookup) (Comb[One;One;One]) /\ Yk4(strlit "rlp_encode_word") (YkaQ(strlit "rlp_encode_word")) (Yh guestFn_rlp_encode_word)One/\ Yk4(strlit "rlp_encode_list_header") (YkaQ(strlit "rlp_encode_list_header")) (Yh guestFn_rlp_encode_list_header)One/\ Yk4(strlit "rlp_encode_bytes") (YkaQ(strlit "rlp_encode_bytes")) (Yh guestFn_rlp_encode_bytes)One/\ Yk4(strlit "u256_to_be_min") (YkaQ(strlit "u256_to_be_min")) (Yh guestFn_u256_to_be_min)One/\ Yk4(strlit "rlp_write_header") (YkaQ(strlit "rlp_write_header")) (Yh guestFn_rlp_write_header)One/\ Yk4(strlit "rlp_be_len") (YkaQ(strlit "rlp_be_len")) (Yh guestFn_rlp_be_len)One.
Proof. unfold Yk4;vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YkaS:=header_table|+ (strlit "compute_requests_hash",requests_hash_price) |+ (strlit "logs_bloom",YkaM) |+ (strlit "trie_lookup",trie_lookup_price) |+ (strlit "rlp_encode_word",QcJT.word_cost) |+ (strlit "rlp_encode_list_header",QcJT.header_cost) |+ (strlit "rlp_encode_bytes",QcJT.Yhxb) |+ (strlit "u256_to_be_min",YkaO) |+ (strlit "rlp_write_header",380) |+ (strlit "rlp_be_len",113).
Lemma YkaT F:@Yds F(YaN YkaS).
Proof.
destruct YkaR as(K0&K1&K2&K3&K4&K5&K6&K7&K8).
unfold YkaS.
refine(YlM _ _ _ _ _ _ _ K8(QEs.length_price)).
refine(YlM _ _ _ _ _ _ _ K7(YkPa)).
refine(YlM _ _ _ _ _ _ _ K6(YkaP F)).
refine(YlM _ _ _ _ _ _ _ K5(Yhxj F)).
refine(YlM _ _ _ _ _ _ _ K4(Yhxi F)).
refine(YlM _ _ _ _ _ _ _ K3(Yhxh F)).
refine(YlM _ _ _ _ _ _ _ K2(trie_lookup_work F)).
refine(YlM _ _ _ _ _ _ _ K1(YkaN F)).
refine(YlM _ _ _ _ _ _ _ K0(requests_hash_work F)).
exact(YkYi F).
Qed.
Definition YkaU:=List.map strlit["trap_with";"alloc";"memcpy";"htab_copy";"memzero";"htab_new";"htab_slot";"htab_item";"htab_has";"heap_mark";"heap_release";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_mark";"scratch_alloc";"_rlp_validate_items_body";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"mpt_fail";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";"ws_storage_root_of";"u256_is_zero";"htab_get";"bswap64";"st_be32";"st_be64";"encode_account";"cache_get_root";"rlp_header_len";"rlp_list_header_len";"encode_header";"rlp_bytes_encoded_len";"rlp_word_encoded_len";"withdrawal_rlp_len";"block_rlp_length";"rlp_finish_list";"encode_withdrawal_rlp";"encode_execution_requests";"key_to_nibbles";"mpt_nibble_key";"nibble_list_to_compact";"rlp_value_encoded_len";"_node_rlp_begin";"node_ref_len";"node_hash_cached";"node_write_ref";"_node_rlp_finish";"_node_needs_rlp";"mpt_new";"memeq";"max";"state_fresh_tx";"lst_new";"bal_init";"track_ancestor_access"].
Definition sharp_table:=List.fold_left YkOG YkaU YkaS.
Theorem YkaV F:@Yds F(YaN sharp_table).
Proof. exact(YkOJ F YkaU YkaS(YkaT F)). Qed.
  Definition sharp_rows:list(mlstring*N):=[(strlit "_collapse_branch",239807680610043823558); (strlit "_create_branch_from_two_leaves",2590459778205); (strlit "_decode_step",688454782106479); (strlit "_delete_ext_finish",7651819651722); (strlit "_insert_into_leaf",387381633239573463454); (strlit "_node_needs_rlp",29); (strlit "_node_rlp_begin",1014182691666); (strlit "_node_rlp_finish",136510249569767204638874096326873); (strlit "_resolve_step",163001643906831); (strlit "_rlp_validate_items_body",41947896023615520373664); (strlit "_split_extension",2590459778263); (strlit "access_gas_cost",793210000270723820716); (strlit "access_list_payload_len",5331109037302060416746); (strlit "account_deployable",9942929155795913808730160781464511322683842554634308951876613); (strlit "account_exists",4971464577897956904384986909197130561459315621981125553036380); (strlit "account_exists_and_is_empty",4971464577897956904384986909197130561459315621986226766137537); (strlit "account_has_storage",4971464577897956904345173872267380761224526932648082185738968); (strlit "acct_copy",3825909825731); (strlit "acct_empty",122); (strlit "acct_is_empty",5101213101155); (strlit "acct_new",112); (strlit "add_balance_change",19906518464874900118630276530937953086188); (strlit "add_code_change",19906518464874900118630276530937953086194); (strlit "add_nonce_change",19906518464874900118906977692043596360409); (strlit "add_sat",13); (strlit "add_storage_read",39813036929749800235581899338415304220880); (strlit "add_storage_write",39813036929749800236817831200280967106388); (strlit "add_to_bloom",1087449531102801044945833436341); (strlit "add_touched_account",19906518464874900118187554669343014021607); (strlit "addr_from_words",294); (strlit "address_to_u256",1199038364791120855187); (strlit "alloc",84); (strlit "auth_list_payload_len",34753665834868795242671); (strlit "auth_payload_len",1734); (strlit "bal_ensure_account",19906518464874900118187554669343014021602); (strlit "bal_init",1427); (strlit "bal_list_remove_idx",70575579403538810898811579334524); (strlit "bal_remove_change",70575579404332020899082303155265); (strlit "bal_sort_gt",590295810358705651714); (strlit "be_top_bit",2471863705877079916421); (strlit "bit_length64",102); (strlit "blake2_init",378); (strlit "blake2b_f",21951625455366186073507); (strlit "block_env",8); (strlit "block_rlp_length",19904036871893814080481); (strlit "bls_consts_init",5448); (strlit "bls_g1_msm_discount",16); (strlit "bls_g2_msm_discount",18); (strlit "bls_lib_init",5452); (strlit "bls_precompiles_init",7088); (strlit "bn254_init",567); (strlit "bn254_parse_g1",2398076737353621059971); (strlit "bn254_parse_g2",9776774371938654843583); (strlit "bn_from_be",996124179980315787233); (strlit "bn_mul",13611294676837538538092262439501699219459); (strlit "bn_to_be",848550227390639374299); (strlit "bswap64",34); (strlit "buffer_read",6416369603459); (strlit "cache_get_root",1143699957318391448279); (strlit "calculate_base_fee_per_gas",17523468172079); (strlit "calculate_blob_gas_price",80812733192315593074064617128665); (strlit "calculate_delegation_cost",4971464577897956904404893427662005461579882806672960894198076); (strlit "calculate_excess_blob_gas",80812733192315593074064617132523); (strlit "calculate_intrinsic_cost",1033017673228947991718); (strlit "calculate_message_call_gas",114); (strlit "calculate_total_blob_gas",7); (strlit "ceil32",31); (strlit "charge_gas",33); (strlit "charge_state_gas",82); (strlit "charge_with_memory",5180919556265); (strlit "check_gas_limit",2333); (strlit "check_transaction",5774933600027452043145338937190340445453469268418100055513284); (strlit "child_message",2590459778028); (strlit "clear_account_preserving_balance",5705885480938198553930380822167561204301800471502582470488897); (strlit "code_imm",26); (strlit "common_prefix_length",387381625547900583936); (strlit "compact_to_nibbles",4665743689610); (strlit "compute_contract_address",1087449531923681163877728135090); (strlit "compute_create2_contract_address",2174899061744433499526657558896); (strlit "compute_requests_hash",1797457863082861036648644); (strlit "copy_from_buffer",11597289159955); (strlit "count_tokens_in_data",368934881474191032317); (strlit "create_ether",5338675029418077729177590384147220782998745601419486497072028); (strlit "create_finish",5338675029418077729197496902613183132647805372845607007885886); (strlit "credit_state_gas_refund",51); (strlit "cur_msg",5); (strlit "decode_access_list",56341126927329761435787059396517107100725750975129900); (strlit "decode_account_from_leaf",1143699139850593075372); (strlit "decode_authorizations",79966380727048507807425634807718045370740); (strlit "decode_blob_hashes",3054258610744624021940246236627115); (strlit "decode_bytes_list",2250502776992565297240); (strlit "decode_header",4980625624744688311655); (strlit "decode_payload",2767011611056432745581); (strlit "decode_requests",1484962897933618917187); (strlit "decode_single",22); (strlit "decode_stateless_input",14554481074156836243526); (strlit "decode_transaction",56341126927409727819568366515079486936941476800433610); (strlit "decode_transaction_rlp",56341126927409727819568366515079486936941476800433596); (strlit "destroy_account",367210451520120824772696956485215321421242424756264897262739); (strlit "destroy_storage",367210451520120824752790438020340421303054870083095973416923); (strlit "digits_divmod",43556142965880123371144357134395198407457); (strlit "digits_len",405828369621610135537); (strlit "digits_to_u256",44); (strlit "divmnu",43556142965880123370332700395151978135785); (strlit "ec_add",54203); (strlit "ec_add_affine",43430); (strlit "ec_double",17912); (strlit "ec_is_infinity",24); (strlit "ec_on_curve",6381); (strlit "ec_set_affine",22); (strlit "ec_set_infinity",30); (strlit "ecp_is_inf",332041393326771929093); (strlit "ecp_set_inf",7771379333422); (strlit "emit_transfer_log",20484558859338); (strlit "encode_account",1866297479592); (strlit "encode_execution_requests",35287789703042230811534252770826); (strlit "encode_header",3172839997039250765213); (strlit "encode_withdrawal_rlp",4448008986978); (strlit "evm_init",1087449531001343957721350458887); (strlit "ext_code_of",4971464577897956904404893427662005461579089596668864260551569); (strlit "extend_memory",5180919555733); (strlit "extend_memory_cost1",470); (strlit "extend_memory_cost2",994); (strlit "extract_deposit_data",3652455345724040349323); (strlit "fe_add",4648579506574807006989); (strlit "fe_eq",5101213101113); (strlit "fe_is_zero",332041393326771929084); (strlit "fe_neg",2490310449950789468034); (strlit "fe_set_one",2590459777802); (strlit "fe_set_zero",2590459777794); (strlit "fe_sub",4574792530279968800529); (strlit "fee_mul",1729); (strlit "fn_add",87112285931760246742288714268790396817722); (strlit "fn_mul",130668428897640370113433071403185595227066); (strlit "fork_init",175244073881160299763); (strlit "fp12_conj",3825909826773); (strlit "fp12_copy",3825909825645); (strlit "fp12_frob",115013); (strlit "fp12_is_one",12872592434638); (strlit "fp12_mul",11477730113408); (strlit "fp12_set_one",7771379333425); (strlit "fp12_sqr",11477730113412); (strlit "fp2_add",526); (strlit "fp2_conj",192); (strlit "fp2_copy",3825909825645); (strlit "fp2_dbl",530); (strlit "fp2_eq",107); (strlit "fp2_is_zero",41); (strlit "fp2_mul",22752); (strlit "fp2_mul_xi",518); (strlit "fp2_neg",364); (strlit "fp2_scale",14338); (strlit "fp2_set_one",24); (strlit "fp2_set_zero",2590459777792); (strlit "fp2_sgn0",14393); (strlit "fp2_sqr",15086); (strlit "fp2_sub",526); (strlit "fp6_add",1607); (strlit "fp6_copy",3825909825645); (strlit "fp6_mul",209208); (strlit "fp6_mul_v",11477729477576); (strlit "fp6_neg",1114); (strlit "fp6_set_one",5180919555623); (strlit "fp6_set_zero",2590459777792); (strlit "fp6_sub",1607); (strlit "fp_add",317); (strlit "fp_mul",2204); (strlit "fp_neg",110); (strlit "fp_reduce",159); (strlit "fp_sqr",1906); (strlit "fp_sub",215); (strlit "fq12_cast",2590459777817); (strlit "fq2_mul",13000); (strlit "fq_add",219); (strlit "fq_from_mont",3137); (strlit "fq_mul",3130); (strlit "fq_neg",110); (strlit "fq_sub",215); (strlit "fq_to_mont",3137); (strlit "frame_exception",93); (strlit "frame_halt",28); (strlit "frame_mem_alloc",84); (strlit "frame_mem_mark",2); (strlit "frame_mem_release",5); (strlit "frame_state_gas_used",20); (strlit "g1_add",7651819836058); (strlit "g1_copy",3825909825645); (strlit "g1_decode",664082786653543895359); (strlit "g1_double",82536); (strlit "g1_is_inf",28); (strlit "g1_neg",207); (strlit "g1_on_curve",21779); (strlit "g1_set_inf",36); (strlit "g2_add",33197738918321); (strlit "g2_copy",3825909825645); (strlit "g2_decode",1328165575897547578675); (strlit "g2_double",11477729704716); (strlit "g2_is_inf",45); (strlit "g2_neg",7651819651680); (strlit "g2_on_curve",53765); (strlit "g2_set_inf",2590459777855); (strlit "get_account",4971464577897956904384986909197130561459315621981125553036501); (strlit "get_account_optional",4971464577897956904384986909197130561459315621981125553036369); (strlit "get_code",19906518464874900119773974687738707515058); (strlit "get_delegated_code_address",50); (strlit "get_pre_state_account",4971464577897956904365080390732255661341128067311782539016489); (strlit "get_pre_state_account_optional",4971464577897956904365080390732255661341128067311782539016357); (strlit "get_pre_tx_account",4971464577897956904345173872267380761223733722642710248817083); (strlit "get_transaction_hash",1087449530872216744024464040893); (strlit "get_transient_storage",793210007922543472034); (strlit "hdr_bytes_field",161745781229433); (strlit "hdr_raw_field",161745781229428); (strlit "hdr_u256_field",1199038526536902084655); (strlit "hdr_uint_field",161745781229454); (strlit "hdr_word_field",368935043219972261778); (strlit "header_hash",10883579068025934106863); (strlit "header_init",2590459777886); (strlit "heap_mark",2); (strlit "heap_release",5); (strlit "htab_cap",5); (strlit "htab_copy",15303639302979); (strlit "htab_copy_scratch",15303639302975); (strlit "htab_count",5); (strlit "htab_del",793210000270723820875); (strlit "htab_get",1255862677210); (strlit "htab_grow",11477729477271); (strlit "htab_has",1255862677188); (strlit "htab_item",53); (strlit "htab_keys",70575579403151429273263678750711); (strlit "htab_new",441); (strlit "htab_new_scratch",437); (strlit "htab_set",51638118288547); (strlit "htab_union_into",367210451520120824752790437879189262495054911062657788037344); (strlit "htr_u64_at",6416369603435); (strlit "idx_start_account",4971464577897956904365080390732255661341921277329947361917732); (strlit "incorporate_child_on_error",44); (strlit "incorporate_child_on_success",367210451520120824752790437949764841900899564970683061323884); (strlit "increment_nonce",5338675029418077729177590384147220782998745601419486497071970); (strlit "is_account_alive",4971464577897956904384986909197130561459315621986226766137544); (strlit "is_valid_delegation",36); (strlit "is_valid_jumpdest",46); (strlit "is_valid_versioned_hashes",5673888892280805012788176023022370549502854220973952073968383237117184865072781927788442022819554737632675205808606138); (strlit "is_warm_address",793210000270723820705); (strlit "is_warm_storage_key",793210007922543471998); (strlit "is_zero_bytes",332041393326771929079); (strlit "iso_horner_fp",269285569988012034475790); (strlit "iso_horner_fp2",849786159251229733899703); (strlit "iso_map_g1",1077142279952048138053928); (strlit "iso_map_g2",3399144637012570755402011); (strlit "jdel",1586420004367357467412); (strlit "jset",19906518464874900118187554673168923845797); (strlit "keccak256",3322741437784); (strlit "keccak_absorb_block",4754648284998636942762); (strlit "keccak_f1600",4667026250648516571276); (strlit "keccak_init",407); (strlit "key_to_nibbles",4665743689456); (strlit "kzg_neg_scalar",1199038364791120855306); (strlit "ld_be32",22); (strlit "ld_be64",95); (strlit "ld_le32",22); (strlit "ld_le64",50); (strlit "log_append",3825909825795); (strlit "logs_bloom",1827362411293792765980514460719772); (strlit "logs_encoded_bound",553402322211286548471); (strlit "lst_new",194); (strlit "lst_new_scratch",192); (strlit "lst_push",3825909825783); (strlit "lst_upsert_idx",442721861594939064569); (strlit "mark_account_created",19906518464874900117394344669072290199276); (strlit "max",9); (strlit "mem_init",11); (strlit "memcpy",3825909825638); (strlit "memeq",1088673528180); (strlit "memory_gas_cost",140); (strlit "memzero",2590459777786); (strlit "merge_tx_into_block",6773837220382997435376652345478208597461006057695486526214165273378887374388769); (strlit "min",9); (strlit "mix_in_length",2590459791455); (strlit "mod_sub",211); (strlit "modexp_gas",527); (strlit "modify_state_commit",367210451520120824792603474950090221539429979434535034209716); (strlit "move_ether",10677350058836155458355180768294441565997491202838972994144149); (strlit "mpt_fail",5); (strlit "mpt_get",3471705736465394105520270843140585139572844625726304); (strlit "mpt_init",2174899061744433488048928082211); (strlit "mpt_new",100); (strlit "mpt_nibble_key",12654228816903); (strlit "msg_new",2590459777878); (strlit "msg_new_scratch",2590459777877); (strlit "mul64x64",67); (strlit "nibble_list_to_compact",1014182691185); (strlit "nibbles_concat",7651819651378); (strlit "nlz32",79); (strlit "node_hash_cached",3322741437916); (strlit "node_invalidate",20); (strlit "node_new_branch",2590459777884); (strlit "node_new_ext",130); (strlit "node_new_hashed",112); (strlit "node_new_leaf",136); (strlit "node_ref_len",46); (strlit "node_write_ref",14800470914917); (strlit "nodedb_lookup",1255862677235); (strlit "op_add",3825909825992); (strlit "op_addmod",87112285931760246742288714272616306643684); (strlit "op_address",1199038368617030681059); (strlit "op_and",3825909825952); (strlit "op_balance",4971464577897956904404893427662005461577503176654294476882714); (strlit "op_basefee",3825909825876); (strlit "op_blobbasefee",803469022129495138740445509528334983873955396634265171994881); (strlit "op_blobhash",1199038368617030681125); (strlit "op_blockhash",1199038372442940507013); (strlit "op_byte",3825909826022); (strlit "op_calldatacopy",11597289159973); (strlit "op_calldataload",1199038375033400284675); (strlit "op_calldatasize",3825909825879); (strlit "op_caller",1199038368617030681059); (strlit "op_callvalue",3825909825870); (strlit "op_chainid",3825909825885); (strlit "op_clz",3825909826361); (strlit "op_codecopy",11597289159968); (strlit "op_codesize",3825909825876); (strlit "op_coinbase",1199038368617030681065); (strlit "op_div",43556142965880123371144357138221108235996); (strlit "op_dup",3825909825890); (strlit "op_dupn",3825909825942); (strlit "op_eq",3825909825977); (strlit "op_exchange",200); (strlit "op_exp",27577882394021689491293); (strlit "op_extcodecopy",4971464577897956904424799946126880361697277151349804563731873); (strlit "op_extcodehash",4971464577897956904404893427662005461578702215024186810839060); (strlit "op_extcodesize",4971464577897956904424799946126880361697277151342033184397791); (strlit "op_gas",3825909825876); (strlit "op_gaslimit",3825909825885); (strlit "op_gasprice",3825909825875); (strlit "op_gt",3825909826016); (strlit "op_iszero",3825909825930); (strlit "op_jump",134); (strlit "op_jumpdest",54); (strlit "op_jumpi",210); (strlit "op_keccak",1087449532071255117822414278410); (strlit "op_log",13871951560088231848472); (strlit "op_lt",3825909826013); (strlit "op_mcopy",12832739208403); (strlit "op_mload",1199038373797950237344); (strlit "op_mod",43556142965880123371144357138221108235996); (strlit "op_msize",3825909825876); (strlit "op_mstore",5180919557089); (strlit "op_mstore8",5180919556390); (strlit "op_mul",3825909826642); (strlit "op_mulmod",130668428897640370113433071407011505053028); (strlit "op_not",3825909825914); (strlit "op_number",3825909825885); (strlit "op_or",3825909825952); (strlit "op_origin",1199038368617030681064); (strlit "op_pc",3825909825876); (strlit "op_pop",88); (strlit "op_prevrandao",1199038368617030681061); (strlit "op_push",1199038375033400284629); (strlit "op_return",5180919556376); (strlit "op_returndatacopy",9006829382163); (strlit "op_returndatasize",3825909825876); (strlit "op_revert",5180919556373); (strlit "op_sar",3825909826298); (strlit "op_sdiv",43556142965880123371144357138221108236268); (strlit "op_selfbalance",4971464577897956904384986909197130561459315621984951462862376); (strlit "op_selfdestruct",25591743792530026171549954532815583050611813178151722666355723); (strlit "op_sgt",3825909826016); (strlit "op_shl",3825909826080); (strlit "op_shr",3825909826080); (strlit "op_signextend",3825909826250); (strlit "op_slotnum",3825909825885); (strlit "op_slt",3825909826013); (strlit "op_smod",43556142965880123371144357138221108236265); (strlit "op_stop",24); (strlit "op_sub",3825909826008); (strlit "op_swap",114); (strlit "op_swapn",167); (strlit "op_timestamp",3825909825885); (strlit "op_tload",793210011748453298651); (strlit "op_tstore",19906518464874900119773974685188100965495); (strlit "op_xor",3825909825952); (strlit "output_write",313594649253062377464); (strlit "p256_fp_add",317); (strlit "p256_fp_reduce",159); (strlit "p256_fp_sub",215); (strlit "p256_set_affine",22); (strlit "p256_set_infinity",30); (strlit "pack_bytes",6416369603537); (strlit "pair_addition_step",3825910118941); (strlit "pair_doubling_step",3825910027901); (strlit "pair_ell",17894099745645); (strlit "pc_add",13); (strlit "pre_blake2f",24617179974017216285627); (strlit "pre_identity",106); (strlit "precompile_index",332041393326771929137); (strlit "record_pre_state_read",19906518464874900117394344669072290199276); (strlit "refill_frame_state_gas",36); (strlit "remove_storage_write",70575579405918440899623750796885); (strlit "requests_append",3825909825777); (strlit "require_not_static",15); (strlit "ripemd160_block",4104400556400375267149); (strlit "ripemd160_init",477); (strlit "rlp_be_len",113); (strlit "rlp_bytes_encoded_len",147); (strlit "rlp_bytes_to_word",332041393326771929114); (strlit "rlp_check_uint_bytes",43); (strlit "rlp_decode_fully",161745781229418); (strlit "rlp_encode_bytes",622099159360); (strlit "rlp_encode_list_header",390); (strlit "rlp_encode_word",380); (strlit "rlp_fail",5); (strlit "rlp_finish_list",3825909826181); (strlit "rlp_header_len",126); (strlit "rlp_item",161745781229400); (strlit "rlp_item_header",1000); (strlit "rlp_item_total",41947896023615520374715); (strlit "rlp_item_total_unchecked",1000); (strlit "rlp_list_count",161745781228400); (strlit "rlp_list_header_len",128); (strlit "rlp_list_to_slices",195961234950200); (strlit "rlp_put_be",350488137400481480694); (strlit "rlp_put_u256",1586419994164931265291); (strlit "rlp_read_length",332041393326771929102); (strlit "rlp_validate_items",41947896023615520373693); (strlit "rlp_value_encoded_len",160); (strlit "rlp_word_encoded_len",126); (strlit "rlp_write_header",380); (strlit "rmd_f",61); (strlit "rmd_k",30); (strlit "rmd_kp",30); (strlit "sat_word",16); (strlit "scratch_alloc",83); (strlit "scratch_mark",2); (strlit "scratch_release",5); (strlit "secp256k1_address_of_point",1087449530872216747850373866629); (strlit "secp256k1_init",2); (strlit "sender_address_from_public_key",1087449530872216747850373866631); (strlit "serialize_result",3825909825747); (strlit "set_account",19906518464874900118187554673168923845807); (strlit "set_account_balance",5338675029418077729177590384147220782998745601419486497071965); (strlit "set_code",5338675029418077729197496902613183132647805372841781098059952); (strlit "set_retdata",3825909825791); (strlit "set_storage",4971464577897956904424799946126880361696483941327734124549253); (strlit "set_transient_storage",19906518464874900119773974685188100964635); (strlit "sha256_block",8068); (strlit "sha256_finish",470391973879593566625); (strlit "sha256_init",176); (strlit "sha256_pair",13580); (strlit "sha256_state_init",50); (strlit "sk_make",7651819651290); (strlit "ssz_check_offsets",1033017668127734890469); (strlit "ssz_fail",5); (strlit "ssz_fixed_list_count",2329); (strlit "ssz_init",1808); (strlit "ssz_split_var_list",1733993942928697852006); (strlit "st_be32",30); (strlit "st_be64",123); (strlit "st_le64",74); (strlit "stack_pop",33); (strlit "stack_push",3825909825807); (strlit "stack_push_bool",3825909825820); (strlit "stack_push_word",3825909825816); (strlit "stack_swap_positions",46); (strlit "state_fresh_tx",3705); (strlit "state_snapshot",2); (strlit "stor_lookup",1586420000541447641457); (strlit "taylor_exponential",80812733192315593074064617128659); (strlit "te_new",2590459777878); (strlit "to_address_masked",301); (strlit "track_ancestor_access",22); (strlit "trie_lookup",812889194257692); (strlit "trie_walk",3471705736465394105519183393609712922819488674306279); (strlit "tx_blob_count",5); (strlit "tx_bytes_item",161745781229428); (strlit "tx_chain_id",306); (strlit "tx_data",10); (strlit "tx_encode_bound",40084774872170855659456); (strlit "tx_fixed_bytes",161745781229433); (strlit "tx_gas",5); (strlit "tx_has_access_list",12); (strlit "tx_is_blob",12); (strlit "tx_is_setcode",12); (strlit "tx_list_item",161745781229428); (strlit "tx_nonce",5); (strlit "tx_put_authorizations",113654310833895764518522220659404714534476); (strlit "tx_put_blob_hashes",6465365042073410211962366098481931681659); (strlit "tx_put_to",350488141226391306526); (strlit "tx_put_u256",1586419994164931265291); (strlit "tx_r",5); (strlit "tx_s",5); (strlit "tx_scalar_item",161745781229454); (strlit "tx_scalar_u256",1199038526536902084653); (strlit "tx_scalar_word",368935043219972261778); (strlit "tx_to",5); (strlit "tx_to_item",161745781229441); (strlit "tx_u256_encoded_len",483); (strlit "tx_value",5); (strlit "u256_add",57); (strlit "u256_add_carry",59); (strlit "u256_addmod",87112285931760246742288714268790396817714); (strlit "u256_and",22); (strlit "u256_bit_length",450); (strlit "u256_byte",60); (strlit "u256_byte_length",458); (strlit "u256_cmp",116); (strlit "u256_div",4380867042020); (strlit "u256_divmod",43556142965880123371144357134395198410048); (strlit "u256_eq",29); (strlit "u256_exp",27577882390195779664894); (strlit "u256_fits_word",15); (strlit "u256_from_be",1199038364791120855182); (strlit "u256_from_word",6); (strlit "u256_gt",68); (strlit "u256_is_zero",17); (strlit "u256_limb",34); (strlit "u256_low",3); (strlit "u256_lt",65); (strlit "u256_mod",43556142965880123371144357134395198410061); (strlit "u256_mul",707); (strlit "u256_mul_full",1694); (strlit "u256_mulmod",130668428897640370113433071403185595227058); (strlit "u256_neg",69); (strlit "u256_not",26); (strlit "u256_or",22); (strlit "u256_sar",345); (strlit "u256_sdiv",43556142965880123371144357134395198410333); (strlit "u256_sgt",68); (strlit "u256_shl",127); (strlit "u256_shr",127); (strlit "u256_signextend",297); (strlit "u256_slt",65); (strlit "u256_smod",43556142965880123371144357134395198410330); (strlit "u256_sub",73); (strlit "u256_to_be32",702); (strlit "u256_to_be_min",10000); (strlit "u256_to_digits",72); (strlit "u256_ws_init",93); (strlit "u256_xor",22); (strlit "udiv",2303); (strlit "udiv_small5",2308); (strlit "udivmod",2297); (strlit "umod",2303); (strlit "validate_authorization_checks",4971464577897956904404893427662005461579089596668864260551635); (strlit "validate_block_access_list_gas_limit",269915376357480141091077151262696876916815713354365458625949); (strlit "validate_header",80812733203199172166202781434119); (strlit "validate_headers",475210734229945666269017657380077716702085261804458703172150421580861244874885051); (strlit "validate_transaction",1033017673228947991826); (strlit "warm_address",19906518464874900117394344669072290199276); (strlit "warm_after_charge",19906518464874900117394344669072290199285); (strlit "warm_storage_key",19906518464874900117394344676724109850569); (strlit "withdrawal_rlp_len",686); (strlit "words_of",37); (strlit "ws_account_has_storage",4971464577897956904325267353802505861105546167978468447898202); (strlit "ws_account_leaf",816211935695586); (strlit "ws_get_account_optional",1143699956062528771063); (strlit "ws_get_code",793210005371936921884); (strlit "ws_storage_root_of",1143699956062528771077)].
Fixpoint sharp_listed(l:list(mlstring*N))f:=match l with[]=>None|(g,n)::r=>if bool_decide(f=g)then Some n else sharp_listed r f end.
Definition YkaW:=sharp_listed sharp_rows.
Lemma YkaX:List.forallb(fun a=>match YaN sharp_table(fst a)with Some n=>n=?snd a|None=>false end)sharp_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkaY l f n:sharp_listed l f=Some n ->List.In(f,n)l.
Proof. induction l as[|[g m]r IH];intro H;[discriminate H|];cbn[sharp_listed]in H;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst g;injection H as<-;left;reflexivity|right;exact(IH H)]. Qed.
Local Opaque sharp_table sharp_rows.
Theorem sharp_sound F:@Yds F YkaW.
Proof.
intros f args p sh n D Q;apply YkaY in Q;pose proof(proj1(List.forallb_forall _ _)YkaX _ Q)as C;cbn[fst snd]in C.
destruct(YaN sharp_table f)as[m|]eqn:L;[|discriminate C];apply N.eqb_eq in C;subst m;exact(YkaV F _ _ _ _ _ D L).
Qed.
End QxM.
Module QdK0.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
  Lemma pigeon {A} (nodes:list A) (x:nat->A)a: (forall i,i<=length nodes ->In(x(a+i))nodes) ->exists i j,i<j<=length nodes/\x(a+i)=x(a+j).
Proof.
intro All;apply NNPP;intro No.
assert(D:NoDup(map(fun i=>x(a+i))(seq 0(S(length nodes))))).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(I:incl(map(fun i=>x(a+i))(seq 0(S(length nodes))))nodes).
{ intros y Hy;apply in_map_iff in Hy as(i& <- &Hi);apply in_seq in Hi;apply All;lia. }
pose proof(NoDup_incl_length D I)as L;rewrite length_map,length_seq in L;lia.
Qed.
Section Walk.
Context {W V:Type} (zero:V) (word:W->V) (child:W->W) (cell:W->W->Prop).
Variables(x sl:nat->W) (mem:nat->W->V) (nodes:list W).
Variables(a n:nat).
Hypothesis word_inj:forall u v,word u=word v ->u=v.
  Hypothesis in_nodes:forall i,i<=n ->In(x(a+i))nodes.
Hypothesis nonzero:forall i,i<=n ->word(x(a+i))<>zero.
Hypothesis next_cell:forall i,i<n ->sl(a+S i)=child(x(a+i)).
Hypothesis next_node:forall i,i<n ->mem(a+S i)(sl(a+S i))=word(x(a+S i)).
Hypothesis cleared:forall i c,i<n ->cell(x(a+i))c ->c<>sl(a+i) ->mem(a+S i)c=zero.
Hypothesis kept:forall i c,i<n ->~(cell(x(a+i))c/\c<>sl(a+i)) ->mem(a+S i)c=mem(a+i)c.
Lemma falls i d c:i+d<=n ->mem(a+(i+d))c=mem(a+i)c \/mem(a+(i+d))c=zero.
Proof.
induction d as[|d IH];intro Le;[left;now rewrite Nat.add_0_r|].
replace(i+S d)with(S(i+d))by lia.
destruct(classic(cell(x(a+(i+d)))c/\c<>sl(a+(i+d))))as[[C D]|Out].
- right;exact(cleared(i+d)c ltac:(lia)C D).
- rewrite(kept(i+d)c ltac:(lia)Out);exact(IH ltac:(lia)).
Qed.
Lemma second_lap i p t:x(a+i)=x(a+(i+p)) ->i+p+t<=n ->x(a+(i+t))=x(a+(i+p+t)).
Proof.
intros Same;induction t as[|t IH];intro Le;[now rewrite !Nat.add_0_r|].
specialize(IH ltac:(lia)).
replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
pose proof(next_node(i+t)ltac:(lia))as First;pose proof(next_node(i+p+t)ltac:(lia))as Second.
rewrite(next_cell(i+t)ltac:(lia))in First;rewrite(next_cell(i+p+t)ltac:(lia)),<-IH in Second.
destruct(falls(S(i+t))p(child(x(a+(i+t))))ltac:(lia))as[Keep|Zero];replace(S(i+t)+p)with(S(i+p+t))in*by lia.
- apply word_inj;congruence.
- exfalso;apply(nonzero(S(i+p+t))ltac:(lia));congruence.
Qed.
Theorem YkaZ:2*length nodes+2<=n ->exists i p,0<p/\i+p<=n/\x(a+i)=x(a+(i+p)) /\sl(a+i)=sl(a+(i+p)) /\(forall c,mem(a+i)c=mem(a+(i+p))c) /\1<=i.
Proof.
intro Long;destruct(pigeon nodes x a)as(i&j&Ord&Same);[intros i Hi;apply in_nodes;lia|].
set(p:=j-i);replace j with(i+p)in*by lia.
assert(P:0<p)by lia.
  assert(Cells:forall t,i+p+S t<=n ->sl(a+(i+S t))=sl(a+(i+p+S t))).
{ intros t Le;replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
rewrite !next_cell by lia;f_equal;exact(second_lap i p t Same ltac:(lia)). }
  assert(Quiet:forall t c,t<=p ->mem(a+(i+p+1+t))c=mem(a+(i+p+1))c).
{ induction t as[|t IH];intros c Le;[now rewrite Nat.add_0_r|].
rewrite<-(IH c ltac:(lia));replace(i+p+1+S t)with(S(i+p+1+t))by lia.
destruct(classic(cell(x(a+(i+p+1+t)))c/\c<>sl(a+(i+p+1+t))))as[[C D]|Out];[|exact(kept(i+p+1+t)c ltac:(lia)Out)].
rewrite(cleared(i+p+1+t)c ltac:(lia)C D).
pose proof(second_lap i p(S t)Same ltac:(lia))as Node;pose proof(Cells t ltac:(lia))as Cell.
replace(i+p+1+t)with(i+p+S t)in*by lia.
rewrite<-Node in C;rewrite<-Cell in D.
pose proof(cleared(i+S t)c ltac:(lia)C D)as Z.
destruct(falls(S(i+S t))(p-1)c ltac:(lia))as[K|K];replace(S(i+S t)+(p-1))with(i+p+S t)in K by lia;congruence. }
exists(i+p+1),p.
assert(Later:x(a+(i+p+1))=x(a+(i+p+1+p))).
{ pose proof(second_lap i p 1 Same ltac:(lia))as One.
pose proof(second_lap i p(1+p)Same ltac:(lia))as Two.
replace(i+(1+p))with(i+p+1)in Two by lia;replace(i+p+(1+p))with(i+p+1+p)in Two by lia;exact Two. }
split;[exact P|split;[lia|split;[exact Later|split;[|split;[|lia]]]]].
- pose proof(Cells p ltac:(lia))as K;replace(i+S p)with(i+p+1)in K by lia;replace(i+p+S p)with(i+p+1+p)in K by lia;exact K.
- intro c;symmetry;exact(Quiet p c(Nat.le_refl p)).
Qed.
End Walk.
  Lemma Ykaa(level:nat->nat)w:forall top a m, (forall i,i<m ->level(a+S i)<=level(a+i)) ->level a<=top -> (forall b,a<=b ->b+w<=a+m ->level(b+w)<level b) ->m<=(top+1)*w.
Proof.
induction top as[|top IH];intros a m Mono Top Short; (destruct(Nat.le_gt_cases w m)as[In|Out];[|nia]);pose proof(Short a(Nat.le_refl a)ltac:(lia))as Fall;[lia|].
assert(m-w<=(top+1)*w);[|nia].
apply(IH(a+w)).
- intros i Hi;pose proof(Mono(w+i)ltac:(lia))as M;replace(a+S(w+i))with(a+w+S i)in M by lia;replace(a+(w+i))with(a+w+i)in M by lia;exact M.
- lia.
- intros b Lo Hi;apply Short;lia.
Qed.
End QdK0.
Module QdK1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QaO QaB QJ QgB QXv QU QnL QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qa6I Qa6G QgE Qa6J Qlg QaR Qbe Qa6K Qtj Qa6L Qa6M Qa6O.
Import finite_map.
Import QN QT QmT Qa6K QU QJ QgB Qa6G Qa6F QaO QgE Qa6J QaFe QaFf QXv QaB QnL QGo Q1e QaFn Qab QaR.
Import FunctionalExtensionality.
Import QG QbB QaK1.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition empty_step {F}(s t:state 64 F):=exists node level,Ya s(strlit "node")node/\Ya s(strlit "level")level/\ Ya t(strlit "next_level")level/\Ya t(strlit "next_slot")(node+n2w 48)%w.
Definition Ykab {F}(s t:state 64 F):=Y8B t \/empty_step s t.
Lemma Ykac {F}(s t:state 64 F)node level:Ya s(strlit "node")node ->Ya s(strlit "level")level ->Ya s(strlit "pl")(n2w 0) ->evaluate(Yb1S,s)=(None,t) ->Ya t(strlit "next_level")level/\Ya t(strlit "next_slot")(node+n2w 48)%w.
Proof.
intros N L P E;rewrite(proj1 checked_child_setups)in E.
destruct(Yqq _ _ _ _ E)as(u&Save&Body).
destruct(Yqq _ _ _ _ Body)as(v&Fetch&Tail).
destruct(Yqq _ _ _ _ Tail)as(z&Slot&Advance).
destruct(Yqq _ _ _ _ Advance)as(y&Level&Go).
destruct(YcZ _ _ _ _ Go)as(gv&_& ->);destruct(YcZ _ _ _ _ Level)as(lv&Lv& ->).
destruct(YcZ _ _ _ _ Slot)as(sv&Address& ->).
destruct(YcZ _ _ _ _ Fetch)as(cv&_& ->).
destruct(YcZ _ _ _ _ Save)as(rv&_& ->).
unfold Ya in*;cbn[child_address eval extra.OPT_MMAP set_var set_locals locals]in Address,Lv.
rewrite !FLOOKUP_UPDATE in Address,Lv;cbn in Address,Lv.
rewrite N in Address;rewrite L,P in Lv.
cbn in Address,Lv;injection Address as<-;injection Lv as<-.
rewrite !(proj1 WORD_ADD_0).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem Ykad {F}(s t:state 64 F)level:code s=Yi ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yb1Q,s)=(None,t) ->Ykab s t.
Proof.
intros Code Level Off E.
destruct(classical_dec(Yb1r s))as[Pos|Zero];[left;exact(Yb1u s t Code Pos E(or_introl Off))|].
destruct(YdW _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1s s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdW _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;rewrite(Yxc a node 40 sl y Na Len Read2)in Call.
assert(Z:sl=n2w 0).
{ destruct(classical_dec(sl=n2w 0))as[Yes|No];[exact Yes|exfalso;apply Zero;intros node' len N' M'].
unfold Ya in N',Node;rewrite Node in N';injection N' as<-;rewrite Len in M';injection M' as<-.
destruct(N.eq_dec(w2n sl)0)as[W|W];[|lia];exfalso;apply No;rewrite<-(n2w_w2n sl),W;reflexivity. }
subst sl;set(b:=set_var(strlit "sl")(ValWord(n2w 0))a)in*.
pose proof(YH1 _ _ _ _ _ b v Call)as Clock.
destruct(Yhp _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")(n2w 0))by apply YaT.
destruct(Yb1t b vs seg _ S L Args)as(key&lv&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb1N pc ls rt).
{ exists vs;auto. }
destruct(Yb1O b z pc ls rt val seg _ key lv klen Code S L K Lv Kl Site Run)as(w& -> &Small&_).
assert(W:w=n2w 0).
{ change(w2n(n2w 0:word 64))with 0 in Small;rewrite<-(n2w_w2n w);f_equal;lia. }
subst w;set(after:=set_var(strlit "pl")(ValWord(n2w 0))(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")(n2w 0) /\Ya after(strlit "sl")(n2w 0) /\Ya after(strlit "level")level/\Ya after(strlit "node")node).
{ unfold after,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current&Nd).
pose proof(Yb1W after _ _ _ _ Pl Sl)as Guard.
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Guard.
rewrite(Yri _ _ _ _ Guard)in Tail.
destruct(Ykac after done0 node level Nd Current Pl Tail)as[Nl Ns].
right;exists node,level;split;[exact Node|split;[exact Level|]].
split;repeat(eapply Ycy;[discriminate|]);assumption.
Qed.
Theorem Ykae {F}(s t:state 64 F)level:code s=Yi ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yrb,s)=(None,t) ->Ykab s t.
Proof.
intros Code Level Off E.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybf(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yrb in change(evaluate(p,s)=(None,t))in E.
destruct(YcCW s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yri _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Ym8 _ _ _ _ Guard)in E;destruct(YdW _ _ _ _ _ _ E)as(val&fin&_&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Yqq _ _ _ _ Run)as(u&Check&Tail).
pose proof(YID _ _ entry u Code Check)as ->;destruct(Yqq _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YbiY entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Step:Ykab z fin).
{ pose proof Choose as Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]in Split1;try discriminate Split1;destruct(negb _)in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]in Split2;try discriminate Split2;destruct(negb _)in Split2.
+exact(Ykad z fin level Cz Lz Oz Split2).
+left;exact(Yb1g z fin Split2(or_introl Oz)). }
destruct Step as[P|(n&l&Nz&Lv&Nl&Ns)].
+left;exact(Yb1c(strlit "k")s fin eq_refl P).
+right;exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply Ycy;[discriminate|assumption])]].
Qed.
  Theorem Ykaf {F}(s t:state 64 F)level:code s=Yi ->Ya s(strlit "level")level ->evaluate(Ydy,s)=(None,t) ->~inactive(strlit "go")t -> (Yre t "level"<Yre s "level" \/exists node,Ya s(strlit "node")node/\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w) /\ (forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros Code Level Run On.
destruct(YdW _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdW _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdW _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdW _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yqq _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Yqq _ _ _ _ Rest)as(z&Choose&Last).
destruct(YcZ _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcU s(YcU(set_var(strlit "r")x1 s)(YcU(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcU(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb16 by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaT).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(Ykae mid z level Code Lm Om Choose)as Step.
change(evaluate(YUg,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Yqq _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|(node&lv&Nm&Lv&Nl&Ns)].
+destruct(Yb1l z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yre z "level"=Yre s "level").
{ apply remaining_frame;[rewrite(Ybf(strlit "klen")Yrb eq_refl mid z None Choose I)|rewrite(Ybf(strlit "level")Yrb eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybf(strlit "next_level")Y4Z eq_refl z w None Parent I),(Ybf(strlit "next_slot")Y4Z eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Yqq _ _ _ _ Rotate)as(a&A&Ra);destruct(Yqq _ _ _ _ Ra)as(b&B&C).
destruct(YcZ _ _ _ _ A)as(va&Va& ->);destruct(YcZ _ _ _ _ B)as(vb&Vb& ->);destruct(YcZ _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybf(strlit "result")Y6B eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yrb eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybf(strlit "result")Yrb eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y4Z in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ym8 _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybf(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdK1.
Module QdK2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QaR Qap Qaz.
Import finite_map.
Import QN QT QJ Qap Q1e QaFn Qab Qaz QaR.
Import FunctionalExtensionality.
Import QbZ QaFs QaR Qaz Qap.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Unroll.
Context {F:Type} (g:exp 64) (b:prog 64) (Inv:state 64 F->Prop) (last cheap:N).
Let loop:=While g b.
Let guard:=YE loop.
Hypothesis step:forall s res u,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->Yku res=true ->Inv u \/Yan g u=false.
Hypothesis price_last:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YE b(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->Yku res=true ->Inv u ->source_work YE b(dec_clock s)=Some k ->k<=cheap.
Definition rounds(f:nat->state 64 F) (m:nat)r t:= (forall i,(i<=m)%nat ->Inv(f i) /\evaluate(loop,f i)=(r,t)) /\ (forall i,(i<m)%nat ->0<clock(f i) /\exists res,evaluate(b,dec_clock(f i))=(res,f(S i)) /\Yku res=true).
Theorem unroll:forall s r t k,Inv s ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YE loop s=Some k ->exists m f,f 0%nat=s/\rounds f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap).
Proof.
intro s;remember(clock s)as fuel eqn:C;revert s C.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->r t k V E NT W.
assert(Stop:k<=guard+(guard+last) ->exists m f,f 0%nat=s/\rounds f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)).
{ intro B;exists 0%nat,(fun _=>s);split;[reflexivity|split;[split;[intros i _;auto|intros i Bad;lia]|change(N.of_nat 0)with 0;rewrite N.mul_0_l,N.add_0_r;exact B]]. }
pose proof E as Whole;pose proof W as Total.
rewrite YaS in W;cbn[loop work_layer]in W;unfold Yan in W.
unfold loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[apply Stop;injection W as<-;unfold guard,loop;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[apply Stop;injection W as<-;unfold guard,loop;lia|].
destruct(clock s=?0)eqn:Z;[apply Stop;injection W as<-;unfold guard,loop;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE b(dec_clock s))as[j J].
pose proof(price_last s res u j V ltac:(lia)B nt J)as Cap.
rewrite<-YaS,J in W.
destruct(Yku res)eqn:R;[|apply Stop;injection W as<-;unfold guard,loop;lia].
assert(tail:evaluate(loop,u)=(r,t))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaC YE loop u)as[a A];unfold loop in A;rewrite A in W;injection W as<-.
destruct(step s res u V ltac:(lia)B R)as[U|Off].
- pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less.
destruct(IH(clock u)ltac:(lia)u eq_refl r t a U tail NT A)as(m&f&Zero& (All&Next) &Cost).
pose proof(price_next s res u j V ltac:(lia)B R U J)as Small.
exists(S m),(fun i=>match i with O=>s|S i=>f i end);split;[reflexivity|split;[split|]].
+intros[|i]Hi;[auto|apply All;lia].
+intros[|i]Hi;[split;[lia|exists res;rewrite Zero;auto]|apply Next;lia].
+rewrite Nat2N.inj_succ;unfold guard,loop in*;nia.
- rewrite YaS in A;cbn[work_layer]in A;rewrite Off in A;injection A as<-.
apply Stop;unfold guard,loop;lia.
Qed.
  Lemma Ykag f m r t i p:rounds f m r t ->r<>Some TimeOut ->(0<p)%nat ->(i+p<=m)%nat ->set_clock(clock(f i))(f(i+p)%nat)<>f i.
Proof.
intros(All&Next)NT P Le.
assert(Falls:forall q,(i+S q<=m)%nat ->clock(f(i+S q)%nat)<clock(f i)).
{ induction q as[|q IH];intro H.
- destruct(Next i ltac:(lia))as(Pos&res&Run&_);pose proof(evaluate_clock _ _ _ _ Run)as C;cbn[clock dec_clock set_clock]in C.
replace(i+1)%nat with(S i)by lia;lia.
- specialize(IH ltac:(lia));destruct(Next(i+S q)%nat ltac:(lia))as(Pos&res&Run&_);pose proof(evaluate_clock _ _ _ _ Run)as C;cbn[clock dec_clock set_clock]in C.
replace(i+S(S q))%nat with(S(i+S q))by lia;lia. }
destruct p as[|q];[lia|].
exact(YbvY loop(f i)(f(i+S q)%nat)t r(Falls q Le)(proj2(All i ltac:(lia)))(proj2(All _ Le))NT).
Qed.
End Unroll.
End QdK2.
Module QdK3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QaM QaO QaB QJ QgB QcW QU QnL QiN QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qa6G QgE QaR Qbe Qa6K QQ Qap Qaz.
Import finite_map.
Import QN QT QmT QiN Qa6K QcW QU QQ QJ Qap QgB Qa6G Qa6F QaO QgE QaB QnL QaFi Q1e QaFk QaFn QaFp QaFo QaFr QaFq QaFl Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaK2 QaK4 QaFv QaK5 QaFl QdK0 QdK1 QdK2.
Import SourceSemantics.
Import QbB QfC QaFi.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition node_cells:N:=3888119741.
Definition Ykah(i:nat):word 64:=(n2w 2701131776+n2w(N.of_nat i)*n2w 8)%w.
Definition Ykai:list(word 64):=List.map Ykah(List.seq 0(N.to_nat node_cells)).
Lemma Ykaj:List.length Ykai=N.to_nat node_cells.
Proof. unfold Ykai;rewrite List.length_map,List.length_seq;reflexivity. Qed.
Lemma Ykak w:ordinaryDomain w ->List.In w Ykai.
Proof.
unfold ordinaryDomain;intro H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
unfold Ykai;apply List.in_map_iff;exists(N.to_nat i);split;[unfold Ykah;rewrite N2Nat.id;symmetry;exact E|].
apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;exact B].
Qed.
Global Opaque Ykai node_cells.
Lemma Ykal w:ordinaryDomain w ->w<>n2w 0/\(w+n2w 48)%w<>n2w 0/\~YbuX w(n2w 0).
Proof.
intro D;destruct(YCC w D)as[Lo Hi].
change(2701131776<=w2n w)in Lo;change(w2n w+8<=33806089704)in Hi.
assert(Sum:forall k,k<1000 ->(w+n2w k)%w<>n2w 0).
{ intros k K Bad;apply(f_equal w2n)in Bad;rewrite<-(n2w_w2n w),word_add_n2w,!w2n_n2w in Bad.
change(dimword 64)with 18446744073709551616 in Bad;rewrite !N.mod_small in Bad by lia;lia. }
split;[intros ->;vm_compute in Lo;congruence|split;[apply Sum;lia|]].
intros[B|[B|B]];symmetry in B;revert B;apply Sum;lia.
Qed.
Lemma Ykam {F}(s:state 64 F)a w v:memaddrs s=ordinaryDomain ->eval s a=Some(ValWord w) ->eval s(panLang.Load One a)=Some v ->ordinaryDomain w.
Proof.
intros M A;cbn[eval is_wf_shape];rewrite A;unfold mem_load;cbn[mem_load_f ValWord].
destruct(classical_dec _)as[D|];[intros _;rewrite<-M;exact D|discriminate].
Qed.
Lemma Ykan {F}(s t:state 64 F)node:mapped s ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(Yrb,s)=(None,t) ->~inactive(strlit "go")t ->ordinaryDomain node.
Proof.
intros Map N Off E On;let p:=eval hnf in Yrb in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- exfalso;apply On;rewrite(Yri _ _ _ _ Guard)in E;unfold inactive,Ya in*;lazymatch type of E with evaluate(?cmd,s)=_=>rewrite(Ybf(strlit "go")cmd eq_refl s t None E I)end;exact Off.
- rewrite(Ym8 _ _ _ _ Guard)in E;destruct(YdW _ _ _ _ _ _ E)as(val&fin&Read&_).
assert(A:eval s(increment(strlit "node")(n2w 0))=Some(ValWord node))by(rewrite(Ybg _ _ _ _ N),(proj1 WORD_ADD_0);reflexivity).
exact(Ykam s _ node val(proj2 Map)A Read).
Qed.
Theorem Ykao {F}(s t:state 64 F)node:mapped s ->Ya s(strlit "node")node ->evaluate(Ydy,s)=(None,t) ->~inactive(strlit "go")t ->ordinaryDomain node.
Proof.
intros Map N Run On.
destruct(YdW _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdW _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdW _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdW _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
destruct(Yqq _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Yqq _ _ _ _ Rest)as(z&Choose&Last).
destruct(YcZ _ _ _ _ Reset)as(zero& [= <-] & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>apply(Ykan st z node)end; [exact Map| |unfold inactive;apply YaT|exact Choose|].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
- intro O;apply On;do 4(apply YaEr;[discriminate|]).
change(evaluate(YUg,z)=(None,u4))in Last;unfold inactive,Ya in*;rewrite(Ybf(strlit "go")YUg eq_refl z u4 None Last I);exact O.
Qed.
Lemma Ykap {F} names(s u:state 64 F):(forall k,List.In k names ->FLOOKUP(locals s)k=FLOOKUP(locals u)k) ->encode_slots names s=encode_slots names u.
Proof.
induction names as[|a xs IH];intro H;[reflexivity|cbn[encode_slots]].
rewrite IH by(intros k K;apply H;right;exact K);unfold Yva;rewrite(H a(or_introl eq_refl));reflexivity.
Qed.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While YeD Ydy.
Definition walking(s:state 64 F):=Y2B entry s/\extra s.
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Ydy,dec_clock s)=(None,u) ->Y2B entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Ydy,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YE Ydy(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Ydy,dec_clock s)=(None,u) ->walking u ->source_work YE Ydy(dec_clock s)=Some k ->k<=cheap.
Lemma Ykaq(s u:state 64 F)res:evaluate(Ydy,s)=(res,u) ->Yku res=true ->res=None.
Proof. intros E R;destruct res as[o|];[destruct o;try discriminate R;exfalso;exact(Ybvj _ _ E)|reflexivity]. Qed.
Lemma Ykar s u:Y2B entry s ->evaluate(Ydy,dec_clock s)=(None,u) ->Y2B entry u \/Yan YeD u=false.
Proof.
intros[(Map&Link&Slots&Frame)Flag]E.
destruct(classical_dec(inactive(strlit "go")u))as[Off|Live].
- right;unfold Yan;cbn[YeD YvE eval];unfold inactive,Ya in Off;rewrite Off;reflexivity.
- left;destruct(Ybux s u(proj1 Map)Link E Live)as[Next Clear].
split;[|destruct(YcCb(dec_clock s)u(or_intror Flag)E)as[Z|One];[contradiction|exact One]].
split;[exact(YI _ _ _ _ E Map)|split;[exact Next|split;[exact(Ybv3 Ybuy(dec_clock s)u Slots E)|]]].
intros key Out;rewrite(Ybv8 _ _ E key Out);exact(Frame key Out).
Qed.
  Lemma round_facts s u:Y2B entry s ->evaluate(Ydy,dec_clock s)=(None,u) ->Y2B entry u ->exists node slot level node' slot',Ya s(strlit "node")node/\Ya s(strlit "slot")slot/\Ya s(strlit "level")level/\ Ya u(strlit "node")node' /\Ya u(strlit "slot")slot' /\ordinaryDomain node/\ (forall a,memory u a=if bool_decide(Ybud slot node a)then panSem.Word(n2w 0)else memory s a) /\ (slot'<>n2w 0 ->node'<>n2w 0 ->memory u slot'=panSem.Word node') /\ YbvA u=YbvA s/\ (slot<>n2w 0 ->FLOOKUP(locals u)(strlit "result")=FLOOKUP(locals s)(strlit "result")) /\ (Yre u "level"<Yre s "level" \/(Ya u(strlit "level")level/\slot'=(node+n2w 48)%w)).
Proof.
intros[(Map&Link&Slots&Frame)Flag]E[(MapU&LinkU&SlotsU&FrameU)FlagU].
assert(On:~inactive(strlit "go")u).
{ unfold inactive,Ya in*;rewrite FlagU;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(Slots(strlit "node")ltac:(cbn;tauto))as(node&N);destruct(Slots(strlit "slot")ltac:(cbn;tauto))as(slot&S).
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&L).
destruct(SlotsU(strlit "node")ltac:(cbn;tauto))as(node' &N');destruct(SlotsU(strlit "slot")ltac:(cbn;tauto))as(slot' &S').
exists node,slot,level,node',slot';do 5(split;[assumption|]).
split;[exact(Ykao(dec_clock s)u node Map N E On)|].
split.
{ destruct(Ybun(dec_clock s)u(proj1 Map)Link E)as[Off|(_&n&l&Hn&Hl&Data)];[contradiction|].
unfold Ya in*;cbn[dec_clock set_clock locals]in Hn,Hl;rewrite N in Hn;rewrite S in Hl;injection Hn as<-;injection Hl as<-;exact Data. }
split.
{ intros A B;destruct LinkU as[(p&n&P&Q&Mem)|Z];unfold Ya in*.
- rewrite S' in P;rewrite N' in Q;injection P as<-;injection Q as<-;exact(Mem A).
- rewrite N' in Z;injection Z as ->;contradiction. }
split.
{ destruct(YbvX(dec_clock s)u(proj1 Map)E)as[Off|Same];[contradiction|exact Same]. }
destruct(Ykaf(dec_clock s)u level(proj1 Map)L E On)as[Step Res].
split;[intro Nz;exact(Res slot S Nz)|].
destruct Step as[Fall|(n&Hn&Lv&Sl)];[left;exact Fall|right;split;[exact Lv|]].
unfold Ya in*;cbn[dec_clock set_clock locals]in Hn;rewrite N in Hn;injection Hn as<-;rewrite S' in Sl;injection Sl as ->;reflexivity.
Qed.
Theorem count_rounds f m r t:rounds YeD Ydy walking f m r t ->r<>Some TimeOut ->Yre(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(2*node_cells+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y2B entry(f i) /\evaluate(Ydy,dec_clock(f i))=(None,f(S i)) /\Y2B entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(Ykaq _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(cells:=List.length Ykai).
set(level:=fun i=>N.to_nat(Yre(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yre(f(S i))"level"<Yre(f i)"level" \/ (Yre(f(S i))"level"=Yre(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\ exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybf(strlit "klen")Ydy eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(2*cells+3))%nat).
{ apply(Ykaa level(2*cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(2*cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<2*cells+3)%nat ->Yre(f(Datatypes.S(b+i)))"level"=Yre(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(2*cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(2*cells+3-Datatypes.S i))%nat with(b+(2*cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<2*cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCj(f i)"node");set(sl:=fun i=>YcCj(f i)"slot").
assert(Dom:forall i,(i<2*cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YKM _ _ _ N);exact D. }
assert(Cell:forall i,(i<2*cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YKM _ _ _ N),(YKM _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<2*cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(Ybud(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YKM _ _ _ N),(YKM _ _ _ S);exact(Data c). }
destruct(YkaZ(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 48)%w)YbuX x sl(fun i=>memory(f i))Ykai b(2*cells+2))as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply Ykak,Dom;lia.
+intros i Hi Nil;exact(proj1(Ykal _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(Ykal _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(Ykal _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YKM _ _ _ N')in*;rewrite(YKM _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(Ykal _(Dom i ltac:(lia))))C).
+fold cells;lia.
+assert(Later:forall q,(i+q<=2*cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\ YbvA(f(b+(i+q))%nat)=YbvA(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YKM _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(Ykal _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(Ykag YeD Ydy walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCu entry _ _ R1 R2).
*apply Ykap;intros k K;cbn[YcCs List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YKM _ _ _ U),(YKM _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YKM _ _ _ U),(YKM _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold Ybvf;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells in Bound;rewrite Ykaj in Bound;lia.
Qed.
Theorem Ykas s r t k:walking s ->Yre s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YE loop s=Some k ->k<=4+(4+last)+(top+1)*(2*node_cells+3)*(4+cheap).
Proof.
intros V Top E NT W.
destruct(unroll YeD Ydy walking last cheap)with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(Ykaq _ _ _ Run Rep);subst res.
destruct(Ykar a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(Ykaq _ _ _ Run Rep);subst res;exact(price_next a u j A Pos Run U J).
- rewrite<-Zero in Top;pose proof(count_rounds f m r t Rounds NT Top)as M.
change(YE(While YeD Ydy))with 4 in Cost;nia.
Qed.
End Count.
End QdK3.
Module QdK4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmT QnQ QaM QJ QcW QU QnL QiN QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QgE QaR QQ Qap Qaz.
Import finite_map.
Import QN QT QmT QiN QnQ QcW QU Qb4 QO8 QQ QJ Qap QgE QnL Q1e QaFk QaFn QaFo Qab Qaz QaR.
Import FunctionalExtensionality.
Import QaFv QaK1 QaK5 Qa7m QG Qbt QdK3 QdIr QdIp QaQv Qh0 QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydy.
  Definition capped_loop:=4+(4+last_row)+(64+1)*(2*node_cells+3)*(4+next_row).
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y2B s u ->exists w,eval u YeD=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[YeD YvE eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Theorem capped_loop_work s:reached root start(While YeD Ydy)s ->mapped s ->Y2B s s ->Qb4.Ybr s(While YeD Ydy)capped_loop.
Proof.
intros At M Run r t k E NT W.
set(extra:=fun u=>reached root start(While YeD Ydy)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydy(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run YeD Ydy u w G Nz ltac:(lia))). }
refine(Ykas s extra 64 last_row next_row _ _ _ s r t k _ _ E NT W).
- intros a u(R&A&Ma)Pos Rn U;destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run YeD Ydy a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact At|exact M]].
- destruct(YcaC start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOr start s(proj1 M0)At)as(len&L&Small).
unfold YNL at 1 in Rest;unfold Yva in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qb4.Ybr(set_var key v s)q n) ->Qb4.Ybr s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPe;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While YeD Ydy)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->Qb4.Ybr s(While YeD Ydy) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YE(While YeD Ydy)+(YE(While YeD Ydy)+last_row)*1).
{ eapply(Yn7 YE YeD Ydy(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run YeD Ydy s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(Ybvj _ _ Rn)|exact(Bad(YcCY(dec_clock s)u Rn))]. }
change(YE(While YeD Ydy))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While YeD Ydy) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget:YbY root start(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros s r t k At M;revert r t k;change(Qb4.Ybr s(Yh guestFn__mpt_insert_node)capped_insertion).
destruct(YbH0 start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While YeD Ydy)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIW(While YeD Ydy) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Loop M _).
assert(Scalars:Ybuz Ybuy entry).
{ intros key In;cbn[Ybuy List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybuc entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
End QdK4.
Module QdK5.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ Qgb QmT Qnj QbZ QbQ Qa6Q QrG Qbr QoB QG QcL QjG Qgf.
    Definition Ykat ins del:=List.fold_left YRi Yb0z(Yb0u|+ (strlit "_mpt_insert_node",ins) |+ (strlit "_mpt_delete_node_body",del)).
Theorem Ykau ins del n:YaN(Ykat ins del)(strlit "mpt_set")=Some n ->Yjy(Yh guestFn__mpt_insert_node)ins ->Yjy(Yh guestFn__mpt_delete_node_body)del ->Yjy YkKk n.
Proof.
intros Q A B;refine(Ybk _ _ _(Yad _ _ A B));intros input ctxt s0 k(I&R).
set(start:=set_clock k s0)in*;set(root:=QG.entry_call)in*.
pose proof(Y4s root start _ _ _ _ _ _(Yb10 root start)Yb22 I)as Ins.
pose proof(Y4s root start _ _ _ _ _ _ Ins Yb23 R)as Both.
pose proof(Ypm YRi(fun m=>Yh1 root start(YaN m)) (Yas3 root start)Yb0z _ Both)as Env.
exact(Env _ _ _ _ _ Yb25 Q).
Qed.
End QdK5.
Module QdK6.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Open Scope N_scope.
Import QaMt Qaw Qa4 QaKk QH9 QIx QaKa.
Import QaH Qex Qa3 QG QT QN QJ QgV Q5p QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque YcAA baselineSubmission YWt.
Import QahB.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qao QaH QJ Qa4 QaR Qcu.
Open Scope N_scope.
Open Scope N_scope.
Import Qa4 QaR Qcu Qao Qbq QaX QJ QcK Qy8 QcL Qqm Qdk QjG Qgf QdK4 QdK5 QbQ QmT QaK0 QH9 QaKk QahB Qahi QaKa QafW QIx.
Local Opaque Yb0u.
    Theorem Ykav:covered_starts(fun _ _ s0 k=>YcDg QG.entry_call(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YkLM))).
intros input ctxt s0 k(D& (M&Sites&Setters&_) & (_&_&_&_&_&Arrays&Withdrawals&_));unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7N start).
{ apply(YdWH input ctxt s0 k D Sites(Arrays Sites));exact(Withdrawals Sites). }
pose proof(YdY9 input ctxt s0 k D Sites Entries Setters)as Trees.
exact(YcGk start M B Sites(YcHK start M B(YcHq start M B Sites Trees))).
Qed.
Theorem insert_covered:Yjy(Yh guestFn__mpt_insert_node)insertion_literal.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw));intros input ctxt s0 k(D&M&_);unfold start_setup in D.
pose proof(Yac _ _ _ D)as B;change(base_addr(set_clock k s0)=n2w 2701131776)in B.
exact(capped_insert_budget(set_clock k s0)M B).
Qed.
Theorem Ykaw:Yjy(Yh guestFn__mpt_delete_node_body)YcCU.
Proof. refine(Ybk _ _ _ Ykav);intros input ctxt s0 k L;exact(YcDh _ _ L). Qed.
Local Transparent Yb0u.
Definition Ykax:=Eval vm_compute in match YaN(Ykat insertion_literal YcCU)(strlit "mpt_set")with Some n=>n|None=>0 end.
Lemma Ykay:YaN(Ykat insertion_literal YcCU)(strlit "mpt_set")=Some Ykax.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykaz:Yjy YkKk Ykax.
Proof. exact(Ykau _ _ _ Ykay insert_covered Ykaw). Qed.
End QdK6.
Module QdK7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QU QnL QiN QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QaZ QgE QaR QQ QmP Qap Qaz.
Import finite_map.
Import QN QT QiN QU Qb4 QQ QJ Qap QaZ QgE QnL Q1e QaFn Qab QkH QmP Qaz QaR.
Import FunctionalExtensionality.
Import QG QdIr Qs5 Qll QdK2 QdIp Qbf QbB QbZ Qaz QrG QbQ Qpw QmX Qnj QaJE QaJC.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition Ykb0:=Yh guestFn__collapse_branch.
Definition Ykb1:=match Ykb0 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition child_step:=Eval vm_compute in match YkPQ Yb9X with Some n=>n|None=>0 end.
Definition Ykb2:=Eval vm_compute in match YkPQ Ykb1 with Some n=>n|None=>0 end.
Lemma Ykb3:YkPQ Yb9X=Some child_step/\YkPQ Ykb1=Some Ykb2/\framed_stride(strlit "i")Yb9X=Some 1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykb4:Ykb0=Dec(strlit "count")One(panLang.Const(n2w 0)) (Dec(strlit "idx")One(panLang.Const(n2w 0)) (Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While(below(strlit "i") (panLang.Const(n2w 16)))Yb9X)Ykb1))).
Proof. reflexivity. Qed.
Definition Ykb5:=Eval vm_compute in 2+(2+(2+(1+(scan_cost(below(strlit "i") (panLang.Const(n2w 16)))Yb9X child_step 16+Ykb2)))).
Section Rows.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Theorem Ykb6:YbY root start Ykb0 Ykb5.
Proof.
intros s r t k At M;revert r t k;change(Qb4.Ybr s Ykb0 Ykb5).
destruct Ykb3 as(Q1&Q2&Stride).
rewrite Ykb4 in At|-*.
change Ykb5 with((1+1)+((1+1)+((1+1)+(1+(scan_cost(below(strlit "i") (panLang.Const(n2w 16)))Yb9X child_step 16+Ykb2))))).
apply(YSx root start _ _ _ _ _ _ At);intros x X R1;injection X as<-.
apply(YSx root start _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(YSx root start _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
refine(counted_seq root start _(strlit "i") (panLang.Const(n2w 16))Yb9X Ykb1(n2w 16)child_step Ykb2 16 Stride ltac:(vm_compute;reflexivity)_ _ _ R3 M _ eq_refl ltac:(vm_compute;discriminate)_).
- intros;reflexivity.
- intros;reflexivity.
- exact(YkPT start M0 B0 _ _ Q1).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros u _ Ru Mu;intros r t k;exact(YkPT start M0 B0 _ _ Q2 u r t k Ru Mu).
Qed.
End Rows.
Definition Ykb7:=YkPO|+ (strlit "_collapse_branch",Ykb5).
Definition Ykb8:=YaN Ykb7.
Definition delete_all:=normal_quote_using(fun _ _=>None)Ykb8.
Definition Ykb9(all:prog 64->option N)callee(p:prog 64):option N:=match p with|Seq(Assign Local k(panLang.Const w))q=>if bool_decide(k=go_key) &&bool_decide(w=n2w 0)then match live all callee q with Some n=>Some(1+(2+n))|None=>None end else None|_=>None end.
Definition YkbA:=Eval vm_compute in match delete_all YjH with Some n=>n|None=>0 end.
Definition YkbB:=Eval vm_compute in match Ykb9 delete_all Ykb8 YjH with Some n=>n|None=>0 end.
Definition YkbC:=Eval vm_compute in match delete_all YqZ with Some n=>n|None=>0 end.
Lemma YkbD:delete_all YjH=Some YkbA/\Ykb9 delete_all Ykb8 YjH=Some YkbB/\delete_all YqZ=Some YkbC.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YkPO YkPP YkPQ.
Section Prices.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma YkbE:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent YkPP.
Theorem YkbF:Yh1 root start Ykb8.
Proof. unfold Ykb8,Ykb7;pose proof(YkPS start M0 B0)as Env;unfold YkPP in Env.
exact(Y4s root start _ _ _ _ _ _ Env YkbE(Ykb6 start M0 B0)). Qed.
Local Opaque YkPP Ykb7 Ykb8 delete_all YaN.
Lemma YkbG p n:delete_all p=Some n ->YbY root start p n.
Proof.
refine(YVZ root start(fun _ _=>None)Ykb8 YkbF p n _).
revert p;fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Lemma YkbH p n s:Ykb9 delete_all Ykb8 p=Some n ->reached root start p s ->mapped s ->YkPI s p n.
Proof.
intros Q At M;destruct p;try discriminate Q;cbn[Ykb9]in Q.
destruct p1;try discriminate Q;match type of Q with context[match ?l with Local=>_|Global=>_ end]=>destruct l;try discriminate Q end;match type of Q with context[match ?x with panLang.Const _=>_|_=>_ end]=>destruct x;try discriminate Q end.
lazymatch type of Q with(if bool_decide(?k=_) &&bool_decide(?w=_)then _ else _)=_=>set(key:=k)in*;set(word:=w)in*end.
destruct(bool_decide(key=go_key) &&bool_decide(word=n2w 0))%bool eqn:Off;[|discriminate Q].
apply Bool.andb_true_iff in Off as[O1 O2];apply bool_decide_spec in O1,O2;clearbody key word;subst key word.
destruct(live delete_all Ykb8 p2)as[y|]eqn:L;[|discriminate Q];injection Q as<-.
intros t k E On W;destruct(Ya2 _ _ _ _ E)as(u&A&B).
rewrite YaS in W;cbn[work_layer]in W;rewrite A in W;rewrite<-?YaS in W.
destruct(YaC YE p2 u)as[j J];rewrite J in W;injection W as<-.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ p2 s u A))as At2.
pose proof(YI _ _ _ _ A M)as Mu.
assert(Off:inactive go_key u).
{ destruct(YcZ _ _ _ _ A)as(v&V& ->);injection V as<-;unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(YkPM delete_all Ykb8 root start YkbG YkbF p2 y u L At2 Mu Off t j B On J)as Sub.
change(1+(2+j)<=1+(2+y));lia.
Qed.
Theorem YkbI:YbY root start YjH YkbA.
Proof. exact(YkbG _ _(proj1 YkbD)). Qed.
Theorem YkbJ s:reached root start YjH s ->mapped s ->YkPI s YjH YkbB.
Proof. exact(YkbH _ _ s(proj1(proj2 YkbD))). Qed.
Theorem YkbK:YbY root start YqZ YkbC.
Proof. exact(YkbG _ _(proj2(proj2 YkbD))). Qed.
  Definition YkbL:=8+YkbA+YcAD*(4+YkbB).
Let loop:=While YeD YjH.
Theorem YkbM s:reached root start loop s ->mapped s ->Qb4.Ybr s loop YkbL.
Proof.
intros At M r t k E NT W.
destruct(Yan YeD s)eqn:Live.
2:{ rewrite YaS in W;cbn[loop work_layer]in W;rewrite Live in W;injection W as<-;change(4<=YkbL);unfold YkbL;lia. }
set(Inv:=fun u:state 64 F=>reached root start loop u/\mapped u/\Yan YeD u=true).
assert(Guard:forall u:state 64 F,Yan YeD u=true ->exists w,eval u YeD=Some(ValWord w) /\w<>n2w 0).
{ intros u L;unfold Yan in L;destruct(eval u YeD)as[[[w]|?|? ?]|];try discriminate L;exists w;split;[reflexivity|].
intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in L;discriminate L. }
assert(In:forall u,Inv u ->0<clock u ->reached root start YjH(dec_clock u) /\mapped(dec_clock u)).
{ intros u(A&Mu&L)Pos;destruct(Guard u L)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run YeD YjH u w G Nz ltac:(lia))). }
assert(Next:forall u res z,Inv u ->0<clock u ->evaluate(YjH,dec_clock u)=(res,z) ->Yku res=true ->res=None/\reached root start loop z/\mapped z).
{ intros u res z(A&Mu&L)Pos Run Rep;assert(res=None)as ->.
{ destruct res as[o|];[destruct o;try discriminate Rep;exfalso;exact(YE4 YjH eq_refl _ _ Run)|reflexivity]. }
destruct(Guard u L)as(w&G&Nz);split;[reflexivity|split;[|exact(YI _ _ _ _ Run(Mu:mapped(dec_clock u)))]].
exact(reached_child _ _ _ _ _ _ A(while_next_run YeD YjH u w None z G Nz ltac:(lia)Run(or_introl eq_refl))). }
destruct(unroll YeD YjH Inv YkbA YkbB)with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros u res z V Pos Run Rep;destruct(Next u res z V Pos Run Rep)as(_&A&Mz);destruct(Yan YeD z)eqn:L;[left;split;[exact A|split;[exact Mz|exact L]]|right;reflexivity].
- intros u res z j V Pos Run Ok J;destruct(In u V Pos)as(A&Mu);exact(YkbI _ _ _ _ A Mu Run Ok J).
- intros u res z j V Pos Run Rep(_&_&L)J;destruct(In u V Pos)as(A&Mu);destruct(Next u res z V Pos Run Rep)as(-> &_).
refine(YkbJ _ A Mu z j Run _ J);intro Off.
destruct(Guard z L)as(w&G&Nz);unfold inactive,Ya,go_key in Off;cbn[YeD YvE eval]in G;rewrite Off in G;injection G as<-;contradiction.
- split;[exact At|split;[exact M|exact Live]].
- assert(Rows:forall i,(i<=m)%nat ->N.of_nat i+YcAH(f i)<=YcAD).
{ induction i as[|i IH];intro Hi;[apply N.le_min_l|].
specialize(IH ltac:(lia));destruct Rounds as[All Step];destruct(Step i ltac:(lia))as(Pos&res&Run&Rep).
destruct(proj1(All i ltac:(lia)))as(A&Mi&L);destruct(Guard _ L)as(w&G&Nz).
destruct(Next _ _ _(proj1(All i ltac:(lia)))Pos Run Rep)as(-> &_).
pose proof(YcAI(f i) (f(S i))w None Mi G Nz Pos Run ltac:(discriminate))as Drop;cbn in Drop.
unfold YcAH in*;lia. }
specialize(Rows m(Nat.le_refl m));change(YE(While YeD YjH))with 4 in Cost.
assert(Le:N.of_nat m<=YcAD)by lia.
pose proof(N.mul_le_mono_r _ _(4+YkbB)Le);unfold YkbL;lia.
Qed.
End Prices.
End QdK7.
Module QdK8.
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
Import QT QU QN Qbb QcW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgE.
Import alist.
Import Qmc QJ QU QcW Qgb QiN QmP Qbt Qp3 QQ Qap QnQ QaDX QaJz QaP.
Import extra.
Import QaKD QaDW Qb4 Qap QPk QdK7 QdIr QG QxN Qh0 QH9 Qnj QkH QbZ Qaz QaR.
  Definition YkbN:=4+(4+YkbC)*YcCS.
Section Up.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Price:YbY root start YqZ YkbC.
Theorem YkbO(s t:state 64 F)fs limit r k:reached root start(While Yix YqZ)s ->mapped s ->YcDe s fs limit ->evaluate(While Yix YqZ,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While Yix YqZ)s=Some k ->k<=YkbN.
Proof.
intros At M Start E NT W.
assert(Cap:possible_pops fs<=YcCS).
{ destruct Start as(hp&fp&sp&low&rv&P&O&Low&Ceiling&T&R&Stack&Layout).
pose proof(Ybil _ _ _ Stack)as Count;change(possible_pops fs<=1+(33806089704+39-low)/40)in Count.
change(possible_pops fs<=1+(33806089704+39-YcCQ)/40).
destruct O as(_&_&B&_).
assert(YcCQ<=low)by(change(2952790016<=w2n fp)in B;change(2701131768<=low);lia).
assert(D:(33806089704+39-low)/40<=(33806089704+39-YcCQ)/40)by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>reached root start(While Yix YqZ)st/\mapped st/\exists frames,YcDe st frames limit/\n=possible_pops frames).
set(price:=YkbC).
assert(B:k<=YE(While Yix YqZ)+(YE(While Yix YqZ)+price)*possible_pops fs).
{ eapply(Yn7 YE Yix YqZ inv price); [|exact(conj At(conj M(ex_intro _ fs(conj Start eq_refl))))|exact E|exact NT|exact W].
intros st n v out u(As&Ms&frames&Ready& ->)G Nz Clock Run Good.
destruct Ready as(hp&fp&sp&low&rv&P&O&Low&Ceiling&Top&Result&Stack&Layout).
destruct frames as[|q tail].
- unfold Yix,YvE in G;cbn[eval]in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction.
- split;[intros h H;exact(Price(dec_clock st)out u h(reached_child _ _ _ _ _ _ As(while_body_run Yix YqZ st v G Nz ltac:(lia)))Ms Run Good H)|].
assert(Pos:0<possible_pops(q::tail))by(cbn[possible_pops];destruct(_<? _);lia).
destruct out as[exit|];[destruct exit|];try exact Pos;try solve[exfalso;exact(Yb1j YqZ eq_refl F _ _ Run)].
pose proof(Ybig(dec_clock st)u Ms Run)as Dom.
change(Ya st Ybw q)in Top;change(YNL st "top"<33806089704)in Dom;unfold YNL in Dom;fold Ybw in Dom;rewrite(Yxd w2n _ _ _ Top)in Dom.
destruct(YcDd(dec_clock st)u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)as(next&val&Ptr&Ord&Next&Res&Rest&Layout').
exists(possible_pops tail);split;[cbn[possible_pops];apply N.ltb_lt in Dom;match goal with|-context[N.ltb ?a ?b]=>change(N.ltb a b)with(N.ltb a 33806089704)end;rewrite Dom;lia|].
split;[exact(reached_child _ _ _ _ _ _ As(while_next_run Yix YqZ st v None u G Nz ltac:(lia)Run(or_introl eq_refl)))|].
split;[exact(YI _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q&_);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(YE(While Yix YqZ))with 4 in B;unfold price in B;unfold YkbN;pose proof(N.mul_le_mono_l _ _(4+YkbC)Cap);lia.
Qed.
End Up.
Definition YkbP:=2+(2+(2+(1+(YkbL+(1+(YkbN+2)))))).
Theorem YkbQ {F}(start:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YcDg QG.entry_call start ->YbY QG.entry_call start(Yh guestFn__mpt_delete_node_body)YkbP.
Proof.
intros M0 B0 Descent s r t k At M;set(root:=QG.entry_call)in*.
assert(B:Qb4.Ybr s(Yh guestFn__mpt_delete_node_body)YkbP).
{ pose proof At as Enter;enter_delete_prefix Enter.
unfold YkbP;do 3(apply YaPe;intros ? [= <-]_).
change(Qb4.Ybr(delete_start s) (Seq(While YeD YjH) (Seq(While Yix YqZ)(panLang.Return(named "res")))) (1+(YkbL+(1+(YkbN+2))))).
change(reached root start(Seq(While YeD YjH)(Seq(While Yix YqZ)(panLang.Return(named "res"))))(delete_start s))in Enter.
apply YxV.
- exact(YkbM start M0 B0(delete_start s) (reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))M).
- intros mid Down.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_right_run _ _ _ _ Down))as After.
apply YxV.
+intros o u h;destruct(Yan Yix mid)eqn:Guard.
*destruct(Descent s mid At M Down Guard)as(fs&Ready).
exact(YkbO root start(YkbK start M0 B0)mid u fs _ o h(reached_child _ _ _ _ _ _ After(seq_left_run _ _ _)) (YI _ _ _ _ Down M)Ready).
*intros Run NT Work;rewrite YaS in Work;cbn[work_layer]in Work;rewrite Guard in Work;injection Work as<-.
unfold YkbN;apply N.le_add_r.
+intros u _ o z h _ _ W;rewrite YaS in W;cbn[work_layer]in W;injection W as<-;reflexivity. }
exact(B r t k).
Qed.
Definition deletion_literal:=Eval vm_compute in YkbP.
Eval vm_compute in(deletion_literal,YkbL).
End QdK8.
Module QdK9.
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
Import QaR Qe9 QU Qaz QbZ Qap QbR QT QN QQ Qbt QfC QdY Qs5 QBG QB4 QDY QES QdJ8 QdIm QbQ QJ Qi2 QrO Qbf QhE Qdx Qfb QHI.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Cells.
Context {F:Type}.
Variable x base key:mlstring.
Variable c w:N.
Variable vk:varkind.
Variable g:exp 64.
Variable q:prog 64.
Let address:exp 64:=Op Add[Var Local base;panLang.Const(n2w c);Panop Mul[Var Local key;panLang.Const(n2w w)]].
Let body:prog 64:=Seq(Assign vk x(panLang.Load One address))q.
Hypothesis Base:nested_stride base body=Some 0.
Hypothesis Step:nested_stride key body=Some 1.
Hypothesis Small:0<w<=32.
Variable price:N.
Hypothesis Pay:@Yb9 F YE body price.
Definition cell_word(p i:word 64):=(p+(n2w c+i*n2w w))%w.
Lemma YkbR(s:state 64 F)p i:Ya s base p ->Ya s key i ->eval s address=Some(ValWord(cell_word p i)).
Proof.
intros P I;unfold address,cell_word;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(p+(n2w c+(i*n2w w+n2w 0)))%w)=Some(ValWord(p+(n2w c+i*n2w w))%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YkbS(s:state 64 F)v:eval s address=Some v ->exists p i,Ya s base p/\Ya s key i/\v=ValWord(cell_word p i).
Proof.
unfold address;cbn[eval extra.OPT_MMAP];destruct(FLOOKUP(locals s)base)as[[[p]|fs|nm fs]|]eqn:P,(FLOOKUP(locals s)key)as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
intro H;change(Some(ValWord(p+(n2w c+(i*n2w w+n2w 0)))%w)=Some v)in H;injection H as<-.
exists p,i;split;[exact P|split;[exact I|unfold cell_word;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Lemma YkbT p i:cell_word p(i+n2w 1)%w=(cell_word p i+n2w w)%w.
Proof. unfold cell_word;rewrite<-(n2w_w2n p),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. Qed.
Lemma cell_read(s t:state 64 F)r:evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7J false address)=Some v.
Proof.
intros E Active;unfold body in E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;cbn[Ya7J].
destruct(eval s(panLang.Load One address))as[v|];[eauto|destruct Active as[->| ->];discriminate E].
Qed.
Definition YkbU(s:state 64 F):=match eval s address with Some(panSem.Val(Word a))=>Yxq a w|_=>0 end.
Theorem cell_loop:let cost:=YE(While g body)in @Yb9 F YE(While g body) (cost+(cost+price)*Yj3 w).
Proof.
intros cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+YkbU st).
assert(bound:h<=cost+(cost+price)*rank s).
{ eapply(Yn7 YE g body(fun st k=>mapped st/\k=rank st)price); [|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt.
split;[intros j;exact(Pay(dec_clock st)res u j Map B nt)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all:assert(Rd:exists val,eval(dec_clock st)(Ya7J false address)=Some val)by(refine(cell_read(dec_clock st)u _ B _);auto).
all:destruct Rd as(val&V);destruct(Ya7K _ _(dec_clock st)_(proj2 Map)V)as(a&A&inside).
all:destruct(YkbS _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(Yhy _ _ _ Step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(Yhy _ _ _ Base(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(Yhy _ _ _ Step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
unfold rank,YkbU;rewrite(YkbR _ _ _ p' i'),YkbT.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya25;assumption.
}
unfold rank,YkbU in bound;eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold Yj3;destruct(eval s _)as[[[a]|fs|nm fs]|];try lia.
unfold Yxq;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End Cells.
  Definition YkbV(p:prog 64):option(mlstring*mlstring*N*N):=match p with|Seq(Assign _ _(panLang.Load One(Op Add[Var Local base;panLang.Const c;Panop Mul[Var Local key;panLang.Const w]])))_=>if andb(0<?w2n w)(w2n w<=?32)then match nested_stride base p,nested_stride key p with Some 0,Some 1=>Some(base,key,w2n c,w2n w)|_,_=>None end else None|_=>None end.
Definition YkbW(price:prog 64->option N)e p:option N:=match YkbV p with None=>None|Some(_,_,_,w)=>match price p with None=>None|Some n=>Some(YE(While e p)+(YE(While e p)+n)*Yj3 w)end end.
Lemma YkbX {F} price e p n:(forall q k,price q=Some k ->@Yb9 F YE q k) ->YkbW price e p=Some n -> @Yb9 F YE(While e p)n.
Proof.
intros Pay Q;unfold YkbW in Q;destruct(YkbV p)as[[[[base key]c]w]|]eqn:Sh;[|discriminate Q].
destruct(price p)as[k|]eqn:Pk;[|discriminate Q];injection Q as<-;pose proof(Pay _ _ Pk)as Py;clear Pay Pk.
unfold YkbV in Sh.
repeat match type of Sh with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sh end.
match type of Sh with(if ?b then _ else _)=_=>destruct b eqn:Ok;[|discriminate Sh]end.
match type of Sh with match ?a with _=>_ end=_=>destruct a as[[|?]|]eqn:Bs;try discriminate Sh end.
match type of Sh with match ?a with _=>_ end=_=>destruct a as[[|[]]|]eqn:St;try discriminate Sh end.
injection Sh as -> -> <- <-;apply andb_true_iff in Ok as[Ok1 Ok2];apply N.ltb_lt in Ok1;apply N.leb_le in Ok2.
match type of Py with Yb9 _(Seq(Assign ?vk ?x(panLang.Load One(Op Add[_;panLang.Const ?c0;Panop Mul[_;panLang.Const ?w0]]))) ?q)_=>pose proof(@cell_loop F x base key(w2n c0) (w2n w0)vk e q)as L;rewrite !n2w_w2n in L end.
exact(L Bs St(conj Ok1 Ok2)k Py).
Qed.
Definition YkbY(m:YoJ)e q:=match YkbW(fun b=>option_map rc(body_price m[]400 b[]))e q with Some k=>Some k|None=>loop_price m e q end.
Definition cell_body m p:=match price(known m[]) (YkbY m)400 p[]with Some o=>Some(rc o)|None=>None end.
Lemma YkbZ F m:@Yds F(YaN m) ->loops_ok(YkbY m)F.
Proof.
intros Env e q k Q;unfold YkbY in Q;destruct(YkbW _ e q)as[k0|]eqn:R;[injection Q as ->|exact(loop_ok F m Env e q k Q)].
refine(YkbX _ e q k _ R);intros p k1 P s r t j M E Nt W.
destruct(body_price m[]400 p[])as[o|]eqn:B;[injection P as<-|discriminate P].
exact(proj1(price_sound _ _ 400 F(known_ok F m[]Env(List.Forall_nil _)) (loop_ok F m Env)p s[]o M(knows_none F s)B r t j E Nt W)).
Qed.
Theorem Ykba F m p n:@Yds F(YaN m) ->cell_body m p=Some n ->@Yb9 F YE p n.
Proof.
intros Env Q s r t k M E Nt W;unfold cell_body in Q;destruct(price _ _ _ _ _)as[o|]eqn:B;[injection Q as<-|discriminate Q].
exact(proj1(price_sound _ _ 400 F(known_ok F m[]Env(List.Forall_nil _)) (YkbZ F m Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
End QdK9.
Module QdKA.
Import QEl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Open Scope N_scope.
Import QaMt Qaw Qa4.
Import QfF QaH Qex Qa3 QQ QG QT QN QJ Qah QgV QafE Q5p QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaql.
Local Opaque YcAA baselineSubmission YWt.
Import QDa QahB.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qao QaH QJ Qa4 QaR Qcu Qf2.
Open Scope N_scope.
Open Scope N_scope.
Import QaR Qcu Qao Qbq QaX QcK Qy8 QcL.
Import Qqm.
Import SiteTracker Qab.
Import QafX Qafb.
Import QaMt Qaw Qa4.
Import QfF QaH Qex Qa3 QQ QG QT QN QJ Qah QgV QafE Q5p QmJ Qaql.
Import QDa QahB QafW QnU Qaet Qaeu QafD.
  Theorem Ykbb:covered_starts(fun _ _ s0 k=>YbGG QG.entry_call(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd YkLM)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs1 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydx5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQ8(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7N start).
{ apply(YdWH input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdQs input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
exact(YdOj start M(YdQ5 start M B Sites) (YdOl QG.entry_call start M Measured)).
Qed.
End QdKA.
Module Qx0.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import QJ Qgb Qaf QiN Qbt Qp3 QQ Qap QbR QnQ Qnj QbZ QbQ Qbf Qa6Q QfP QlK QG QcK QcL QjG Qgf QdK6 QdK4 QdK8 QxM QdK9 QdKA QnU Qxf Qfb Qpn Qaw Qdk.
Open Scope N_scope.
    Definition over(l:list(mlstring*N))f:=match sharp_listed l f with Some n=>Some n|None=>YkaW f end.
Definition Y3k l:=covered_starts(fun _ _ s0 k=>Yh1 QG.entry_call(set_clock k s0) (over l)).
Lemma Ykbc:Y3k[].
Proof. refine(Ybk _ _ _ Ygd);intros input ctxt s0 k _ f args p sh n D Q;apply Ydz;exact(sharp_sound _ _ _ _ _ _ D Q). Qed.
Lemma YRp l f args p sh n:Y3k l ->FLOOKUP Yi f=Some(args,(p,sh)) ->Yjy p n ->Y3k((f,n)::l).
Proof.
intros E D B;refine(Ybk _ _ _(Yad _ _ E B));intros input ctxt s0 k(Env&Bu)g args' q sh' m D' Q.
unfold over in Q;cbn[sharp_listed]in Q;destruct(bool_decide(g=f))eqn:G.
- apply bool_decide_spec in G;subst g;rewrite D in D';injection D' as<- <- <-;injection Q as<-;exact Bu.
- exact(Env _ _ _ _ _ D' Q).
Qed.
Lemma Ykbd l p n:Y3k l ->YmK(over l)2 p=Some n ->Yjy p n.
Proof. intros E Q;refine(Ybk _ _ _ E);intros input ctxt s0 k Env;exact(YUB _ _ _ 2 Env p n Q). Qed.
Lemma covered_step l f args p sh n:Y3k l ->FLOOKUP Yi f=Some(args,(p,sh)) ->YmK(over l)2 p=Some n ->Y3k((f,n)::l).
Proof. intros E D Q;exact(YRp l f args p sh n E D(Ykbd l p n E Q)). Qed.
  Definition finish_price:N:=237429633800409.
Definition walk_row:N:=237651256625762.
Definition walk_table:=List.fold_left(fun(m:YoJ)(a:mlstring*N)=>m|+a)sharp_rows FEMPTY.
Lemma Ykbe F:forall l(m:YoJ),(forall f n,List.In(f,n)l ->forall args p sh,FLOOKUP Yi f=Some(args,(p,sh)) ->@Yb9 F YE p n) -> @Yds F(YaN m) ->@Yds F(YaN(List.fold_left(fun(m:YoJ)(a:mlstring*N)=>m|+a)l m)).
Proof.
induction l as[|[g n]r IH];intros m H E;[exact E|];cbn[List.fold_left];apply IH;[intros f k I;exact(H f k(or_intror I))|].
intros f args p sh k D Q;unfold YaN in Q;rewrite FLOOKUP_UPDATE in Q;destruct(decide(g=f))as[<-|_].
- injection Q as<-;exact(H g n(or_introl eq_refl)_ _ _ D).
- exact(E _ _ _ _ _ D Q).
Qed.
Lemma Ykbf F f n:List.In(f,n)sharp_rows ->forall args p sh,FLOOKUP Yi f=Some(args,(p,sh)) ->@Yb9 F YE p n.
Proof.
intros Q args p sh D;pose proof(proj1(List.forallb_forall _ _)YkaX _ Q)as C;cbn[fst snd]in C.
destruct(YaN sharp_table f)as[m|]eqn:L;[|discriminate C];apply N.eqb_eq in C;subst m;exact(YkaV F _ _ _ _ _ D L).
Qed.
Lemma Ykbg F:@Yds F(YaN walk_table).
Proof.
apply Ykbe;[|intros f args p sh n D Q;exact(YaK0 _ _ _ _ _ D Q)].
intros f n I args p sh D;exact(Ykbf F f n I args p sh D).
Qed.
Lemma walk_checked:cell_body walk_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(walk_table|+ (strlit "_node_rlp_finish",finish_price))YhA=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque walk_table sharp_rows.
Lemma finish_decl:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem walk_row_work F:@Yb9 F YE YhA walk_row.
Proof.
destruct walk_checked as(A&B);refine(Ykba F _ _ _ _ B).
exact(YlM _ _ _ _ _ _(Ykbg F)finish_decl(Ykba F _ _ _(Ykbg F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbGC.
Theorem sharp_walk_work {F} root(start:state 64 F):YbGG root start ->YbY root start(While Yix YhA)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yix YhA)st/\mapped st/\ ((~Yb0q Yix st/\j=0) \/exists ptr chain,Ykl st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames); [|unfold fill_loop_price;pose proof(YbGD _ _ _ Layout);nia].
eapply(Yn7 YE Yix YhA inv walk_row); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0q Yix st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbGD _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1j YhA eq_refl F _ _ Body).
- assert(Next:reached root start(While Yix YhA)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0q Yix u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGF;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=123867876038894569015.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbGC))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbGC.
Theorem fill_covered:Yjy(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ykbc Ykbb));intros input ctxt s0 k(Env&Size).
refine(YVZ _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
Theorem deletion_covered:Yjy(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw Ykav)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with YkbP;exact(YkbQ start M B Descent).
Qed.
Local Transparent over walk_row YbGC.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",fill_price)].
Definition set_price:N:=5950238250006360387404.
Definition root_price:N:=123867887013455658261.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",123867887013455658261);(strlit "mpt_set",5950238250006360387404);(strlit "node_hash",123867879361636006959);(strlit "node_rlp",123867876038894569060);(strlit "_mpt_delete_node",5950238237352131570466)].
Fixpoint layered(l m:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>andb(match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>match YmK(over(r++m))2 p with Some k=>k=?n|None=>false end end)(layered r m)end.
Lemma Ykbh m:Y3k m ->forall l,layered l m=true ->Y3k(l++m).
Proof.
intro E;induction l as[|[f n]r IH];intro Q;[exact E|];cbn[layered]in Q;apply andb_true_iff in Q as[H Q].
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate H].
destruct(YmK _ _ _)as[k|]eqn:C;[|discriminate H];apply N.eqb_eq in H;subst k.
exact(covered_step _ f args p sh n(IH Q)D C).
Qed.
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y3k trie_layers.
Proof.
refine(YRp _ _ _ _ _ _ _ Yb22 insert_covered).
refine(YRp _ _ _ _ _ _ _ Yb23 deletion_covered).
exact(YRp _ _ _ _ _ _ Ykbc Yb24 fill_covered).
Qed.
Theorem trie_env_covered:Y3k(trie_tops++trie_layers).
Proof. exact(Ykbh _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:Yjy YkKk set_price.
Proof. refine(Ybk _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb25(proj1 tops_named)). Qed.
Theorem sharp_root:Yjy YkKl root_price.
Proof. refine(Ybk _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb26(proj2 tops_named)). Qed.
End Qx0.
Module QdKB.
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
Import QaR Qe9 Qaz QbZ Qap QT QN QdY QhR Qs5 QrJ QsA Qbt QcJH Qpp QcJP QcJJ QcJK QcJO QcJQ QcJR QcJS QcJT Qanx QJ QxM.
Import Qgf.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
    Definition quiet(n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v k,k<=n ->kr v w k.
Lemma Ykbi(ps:list(mlstring*shape)) (vs:list(panSem.v 64)):List.map snd ps=List.map(shape_of(a:=64))vs ->LIST_REL(fun p v=>snd p=shape_of v)ps vs.
Proof. revert vs;induction ps as[|p ps IH];intros[|v vs]E;try discriminate E;[constructor|injection E as E1 E2;constructor;[exact E1|exact(IH vs E2)]]. Qed.
Lemma quiet_ok F d f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->ALL_DISTINCT(MAP fst ps)=true ->@Yb9 F YE body n ->returning_frame_reader d f=true ->spec_ok F f(quiet n).
Proof.
intros D Nd B R ps' body' sh' D' s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K;rewrite D in D';injection D' as<- <- <-.
pose proof(B s r t k M E Nt K)as Le;destruct r as[[]|];try exact(Hx k Le).
exists w;split;[|exact(Hr _ _ Le)].
assert(Lk:lookup_code Yi f vs=Some(body,(FEMPTY|++ZIP(map fst ps,vs),sh))).
{ unfold lookup_code;rewrite D,Nd;cbn[andb];match goal with|- context[bool_decide ?P]=>rewrite(proj2(bool_decide_spec P) (Ykbi ps vs Sh))end;reflexivity. }
pose proof(Ydrz body s(fun u=>memory u=memory s/\globals u=globals s)d(proj1 M)f vs body _ sh R Lk)as Q.
destruct(Q s t _(reached_root body s)E(conj eq_refl eq_refl))as[Qm Qg].
destruct W as[Wm Wg];split;[exact(eq_trans Qm Wm)|intro x;etransitivity;[exact(f_equal(fun g=>FLOOKUP g x)Qg)|exact(Wg x)]].
Qed.
Definition Ykbj:N:=1255862677188.
Definition Ykbk:N:=2303.
Definition check_table:specs:=[(strlit "htab_item",YhxU);(strlit "htab_has",quiet Ykbj);(strlit "udiv",Yfl Ykbk)].
Lemma price_in f n:sharp_listed sharp_rows f=Some n ->List.In(f,n)sharp_rows.
Proof. exact(YkaY sharp_rows f n). Qed.
Lemma check_table_ok F:@QdY.specs_ok F check_table.
Proof.
unfold check_table;tables.
- exact(item_ok F).
- assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_has")=Some(ps,(Yh guestFn_htab_has,sh)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&sh&D);refine(quiet_ok F 8 _ _ _ _ _ D _ _ _);[pose proof D as D2;vm_compute in D2;injection D2 as<- _;reflexivity| |vm_compute;reflexivity].
exact(Qx0.Ykbf F _ _(price_in(strlit "htab_has")Ykbj ltac:(vm_compute;reflexivity))_ _ _ D).
- assert(D:exists ps sh,FLOOKUP Yi(strlit "udiv")=Some(ps,(Yh guestFn_udiv,sh)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&sh&D);refine(Yu8 F _ _ _ _ _ D _).
exact(Qx0.Ykbf F _ _(price_in(strlit "udiv")Ykbk ltac:(vm_compute;reflexivity))_ _ _ D).
Qed.
  Definition rowed(d:word 64) (k:N):Prop:=k=0 \/YOp<=w2n d/\w2n d+8*(k-1)+8<=Ycp.
Lemma rowed_step(d c:word 64):rowed d(w2n c) ->w2n c<1000000000000 ->ordinaryDomain(d+c*n2w 8)%w ->rowed d(w2n c+1).
Proof.
intros L Small A;apply Yhvs in A.
assert(Ec:w2n(c*n2w 8)%w=w2n c*8)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;apply N.mod_small;change(dimword 64)with wrap;unfold wrap;lia).
right;destruct L as[Z|[Lo Hi]].
- assert(E0:(c*n2w 8)%w=n2w 0)by(apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0)in A;rewrite Z;lia.
- assert(Es:w2n(d+c*n2w 8)%w=w2n d+w2n c*8)by(rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,Ycp in*;lia]).
rewrite Es in A;lia.
Qed.
Lemma rowed_cap d k:rowed d k ->k<=rows_cap.
Proof. unfold rowed,YOp,Ycp,rows_cap;lia. Qed.
  Definition short(lim:N) (n:word 64):Prop:=lim=rows_cap \/w2n n<=lim.
Lemma round_step w t(i:word 64)lim:lim<=rows_cap ->rowed(Ygw w(t+n2w 48)%w) (w2n i) ->w2n i<=lim ->short lim(Ygw w(t+n2w 24)%w) ->w2n i<w2n(Ygw w(t+n2w 24)%w) ->YhxT t i w ->rowed(Ygw w(t+n2w 48)%w) (w2n(i+n2w 1)%w) /\w2n(i+n2w 1)%w<=lim/\w2n(i+n2w 1)%w=w2n i+1.
Proof.
intros Cap L Le Sh G[Bad|A];[lia|].
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YTv;unfold rows_cap,half in*;lia).
pose proof(rowed_step _ i L ltac:(unfold rows_cap in*;lia)A)as N1;rewrite Ei;split;[exact N1|split;[|reflexivity]].
destruct Sh as[->|Sh];[exact(rowed_cap _ _ N1)|lia].
Qed.
Ltac cwalk:=repeat first[match goal with|- quiet _ _ _ _ _=>unfold quiet;cbv beta iota end|progress lwalk].
Definition check_round:N:=1255862680000.
Definition check_loop k:=loop_at k(Yh guestFn_validate_block_access_list_gas_limit).
Ltac show_check:=cbv beta iota zeta delta[check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit Yh panLang.body].
Definition slot_env(j rcap sr sc ad s i cap items g:panSem.v 64):env:=[(strlit "j",j);(strlit "rcap",rcap);(strlit "sr",sr);(strlit "sc",sc);(strlit "ad",ad);(strlit "s",s);(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Theorem slots_check n lim(sr:word 64)sc ad s i cap(it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->short lim(Ygw w(sr+n2w 24)%w) ->a<=h -> (forall k,k<=h+10+check_round*(lim+1) ->kx k) -> (forall(j it':word 64)k,k<=h+10+check_round*(lim+1) ->kn(slot_env(ValWord j) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it')g)w k) ->goes check_table(Nat.add 20 n) (inner 0(check_loop 0)) (slot_env(ValWord(n2w 0)) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap Sh Ha Hx Hn;show_check;cbn[Nat.add].
apply(Ye1(fun l0 w0 a0=>w0=w/\exists j it':word 64,l0=slot_env(ValWord j) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it')g/\ rowed(Ygw w(sr+n2w 48)%w) (w2n j) /\w2n j<=lim/\a0<=h+check_round*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> &j&it' & -> &Ro&Lj&Co);unfold slot_env,check_table;reduce.
split;[apply Hx;unfold after,check_round in*;lia|split;intro G].
+destruct(QcJJ.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
cwalk;try solve[apply Hx;unfold after,check_round,Ykbj in*;lia].
all:try reflexivity.
all:match goal with R:YhxT _ _ _|- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R)as(N1&N2&N3)end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,check_round,Ykbj in*;lia]]].
+apply Hn;unfold after,check_round in*;lia.
Qed.
  Definition account_check(sub:N):N:=200+check_round*(sub+1).
Definition accounts_env(i cap items g:panSem.v 64):env:=[(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Definition reads_short(w:world) (sub:N):Prop:=forall sr,short sub(Ygw w(sr+n2w 24)%w).
Theorem accounts_check n lim sub(t:word 64) (it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w(strlit "bal_accounts")=Some(ValWord t) ->short lim(Ygw w(t+n2w 24)%w) ->reads_short w sub ->a<=h -> (forall k,k<=h+10+account_check sub*(lim+1) ->kx k) -> (forall(i it':word 64)k,k<=h+10+account_check sub*(lim+1) ->kn(accounts_env(ValWord i) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it')g)w k) ->goes check_table(Nat.add 60 n) (check_loop 0) (accounts_env(ValWord(n2w 0)) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;show_check;cbn[Nat.add].
apply(Ye1(fun l0 w0 a0=>w0=w/\exists i it':word 64,l0=accounts_env(ValWord i) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it')g/\ rowed(Ygw w(t+n2w 48)%w) (w2n i) /\w2n i<=lim/\a0<=h+account_check sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> &i&it' & -> &Ro&Li&Co);unfold accounts_env,check_table;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:account_check sub*(lim+1)=account_check sub*lim+account_check sub)by lia.
assert(Mono:account_check sub*w2n i<=account_check sub*lim)by(apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in*;lia|split;intro G].
+destruct(QcJJ.signed_true i _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Mono1:account_check sub*(w2n i+1)<=account_check sub*lim+account_check sub)by lia.
cwalk.
all:try solve[apply Hx;unfold after,account_check in*;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v|- _=>is_var v;injection E as<-;unfold panSem.ValWord in*;cbv beta iota in*end.
all:match goal with R:YhxT _ _ _|- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R)as(N1&N2&N3)end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in*;unfold account_check in*;lia]]].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slots_check with(lim:=sub) (h:=a1);[exact CapS|apply ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,account_check in*;lia|]end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
cwalk.
all:try solve[apply Hx;unfold after,account_check in*;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in*;unfold account_check in*;lia]]].
+apply Hn;unfold after in*;lia.
Qed.
  Definition check_cap(lim sub:N):N:=5000+account_check sub*(lim+1).
Definition count_short(w:world) (lim:N):Prop:=forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->short lim(Ygw w(t+n2w 24)%w).
Theorem check_goes lim sub g w(kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->reads_short w sub ->(forall k,k<=check_cap lim sub ->kx k) ->goes check_table 100(Yh guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
cwalk.
all:try solve[apply Hx;unfold after,check_cap in*;lia].
match goal with E:wg w _=Some(panSem.Val(Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply accounts_check with(lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,check_cap in*;lia|]end.
intros i it2 k2 Hk2;unfold accounts_env,check_table;reduce.
cwalk.
all:solve[apply Hx;unfold after,check_cap,Ykbk in*;lia].
Qed.
Definition Ykbl:N:=18985472829246869253435455473400.
Lemma YkQG:check_cap rows_cap rows_cap=Ykbl.
Proof. vm_compute;reflexivity. Qed.
End QdKB.
Module QdKC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QT Qcc QJ QY QN QG.
Import words.
Import QG QQ QJ QN QT Qbs QaH QY QaX Qae Qaq Qac Qah Qbl QaT Qaw QZ Qhf QaJ QbY Qab Qcc Qbh Qau Qfw QaE Qa8 QbL Qfv QfG QhN Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP QavS Qcc Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhQ Qa3 Qa6 Qbb Qhl.
Import Qa1 QfR Qgn Qgb QBa QvO.
Import QTP QaYG Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe Qas QZ QQw Qcc QaE Qau Qbs QcA QN QT QJ QG QQ QY QaX Qae Qac Qah QaT Qaw Qab QbL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QaX.
Import QaJ QNp QY2 Qb0x QZ QQ QaH QfG Qac QJ Qab Qfv QY QN Qae Qbs.
Import Base.
Import Qaw Qas QZ QaM QfG Qfv Qau Qaz QhN Qbs QhQ QcYL QcYM QT Qah QQ QaH Qac QJ Qab QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qrr QoV Qq8 QoQ QcA QOc QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Q8M Qas Qcc Qou Q0Q Qlr Qha QiW QcO QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhP Qig QcZC QcY0.
Import QhN Qw4 QwY QhQ.
Import QmG.
Import QaE.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QoB QvO Qzk QaR QfR Qa3 Qb4.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah Qaw QkC Qaq QBV Qtb QzD QaJ Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QN QQ Qaz Qa1 QZ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qem QRI.
Import Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw4.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4L.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 QRn QbRR Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qah Qaw Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpM QRU QaE Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QZ QfG QaH QJ Qa4 Qaz QaR Qab.
Import Qao FrameIterationWork.
Import QY Qex Qa1 Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF Qac Qaq.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ Qgv QhQ QIy QK9 QKL QsC QDT Qw4 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBV QzD QBy QBW QCD QNF QNT QOa QNo QNU QOi QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 Qbl QDD QL7 QaE QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDM Qbh.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qa1 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRn Qh8.
Import Qeg.
Import Qaw.
Import Q7S Qae QbRZ Qac Qah.
Import QPa QPO Qoz Qaq Qtb QbL QBF.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV Qbz Qui Qao Qub.
Import QZ Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb QY QN QG QkT.
Import QiS Qje Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QaJ QaE QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qkj QZ Qab Qac Qgk Qfs Ql8 Qae Qa3 Qpe Qbq Qaz QaR QjW Qah Qaw QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QgV QmJ QSN.
Import FrameIterationWork Qa4 QaR QhP QoF Qrb.
Import Qqn QoQ Qha Qaz Qbz Qa3 QBD Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu.
Import BBCopy.
Import QoV Qou Qhn Qbq Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6f QUT.
Import Qcpi Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qaq Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah Qaw.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 Qac QaJ QdB Qab QaP QT Qcc QQ QJ QN QEK Qau Qbl Qbh Qit QaE QZ Qas QG QY Qae QaT QDz Qt8 QPS QcA QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qa8 Qq7 QQG QchV QaH.
Import Q9k Q6P Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QaE QG QJ QN QT QQ Qac QY Qaw Qah QaJ QbY Qcc QZ Qae Qiz.
Import Q0S Qcq2 QaX.
Import QaZQ QaY3.
Import QQG.
Import QZ Qa8.
Import QcF QaP Qah QEK Qaq QY Qc7 QkC QdB Qq7 QJ QaJ Qab QQ QG QN QT Qac Qbh Qbl QaT QcvB QcvD QctM QF0 Q6P Q2P Qcc Qau Qae QdDs Qc3V QqP QaE QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qfy ProtectedGlobal.
Import SiteTracker Q9z QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QdDz Qaw QaM Qsw Qanp Qann Qano QdDr QdDv QdDw QdE0 QdE1 QdDu QdEO QdEk QdFg.
Import QdFk QdIL Q8W QTU QdBi Qau.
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
Import Qb4 QaR Qe9 QT QN QQ QdY QhR QcL Qgf Qdk QeT QzV QzZ Q8W QdIN Qaz QJ QbZ QaT QTU Qbh Qau QaE QZ QcIv QcIz QdEk QcJZ QdIO Qcc QcIw QdEB QcA QRq Qae Qaw Qbl.
Import SiteTracker QJ QQ QY QdDY Qsw QdFk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybr:=(Qb4.Ybr).
Import QdIQ QcJJ QhR QcJT QdIP QdJx QdJy QdKB.
  Local Abbreviation checkbody:=(Yh guestFn_validate_block_access_list_gas_limit).
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation check_name:=(strlit "validate_block_access_list_gas_limit").
Theorem Ykbm(start caller z:St)v ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbT caller bo arr pl rows n bs cell ->Yk7S caller bs low arr ->evaluate(listbody,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->exists tab,FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord tab) /\YSf z tab(YCv 24).
Proof.
intros Ms Bs At Mc Cat Ready Run;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkMQ caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaJ]) ->exists r,YaV caller bs row r/\YaD caller hq r/\forall b m,YV r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk4f caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaJ]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaJ]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qau.Yq r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qau.Yq r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(YkaI X Y start en z v hq acc grows R out Q parts records zones bs r8 r24 Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24 Run).
- exact(YKF X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yhsf X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
Qed.
Definition check_call:prog 64:=match list_site with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition Ykbn:prog 64:=match list_site with DecCall _ _ _ _(Seq _ r)=>r|_=>panLang.Skip end.
Lemma check_shapes:(exists k sh,list_site=DecCall k sh(strlit "build_block_access_list_rlp")[](Seq check_call Ykbn)) /\ (exists args,check_call=StandAloneCall None check_name args) /\QdDY.mentions check_name Ykbn=false/\ first_mark_before_call list_mark check_name block=Some list_site.
Proof. split;[do 2 eexists;reflexivity|split;[eexists;reflexivity|split;vm_compute;reflexivity]]. Qed.
  Lemma Ykbo {F}(y caller:state 64 F)site args:lreach list_site y site caller ->YN site check_name args ->exists ll lt body v z,QJ.entry_call y(strlit "build_block_access_list_rlp")[]body ll lt/\ evaluate(body,set_locals ll(dec_clock y))=(Some(panSem.Return v),z) /\globals caller=globals z/\memory caller=memory z/\memaddrs caller=memaddrs z.
Proof.
intros L Here;destruct check_shapes as((k&sh&E) & (xs&C) &No&_);rewrite E in L.
destruct(QdDY.lreach_first _ _ _ _ L)as[(-> &_)|(r&u&Step&Rest)].
{ destruct Here as(Bad&_);discriminate Bad. }
inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 Run1 S1 S2];subst.
assert(caller=set_var k v1(set_locals(locals y)u1))as ->.
{ destruct(QdDY.lreach_seq _ _ _ _ _ _ _ Rest Here)as[A|(t&_&A)].
- rewrite C in A;destruct(QdDY.lreach_first _ _ _ _ A)as[(_& ->)|(r2&u2&Bad&_)];[reflexivity|inversion Bad].
- pose proof(QdDY.Yk3h _ _ _ _ _ _ A Here)as Yes;rewrite No in Yes;discriminate Yes. }
eexists ll,_,bd,v1,u1;split;[exact Enter1|split;[exact Run1|split;[reflexivity|split;reflexivity]]].
Qed.
Lemma Ykbp {F}(s z:state 64 F)v:evaluate(listbody,s)=(Some(panSem.Return v),z) ->exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs).
Proof.
intro Run;rewrite QcJa.Yhxr in Run;unfold QcJa.first_part in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(sr&u1&V&_);cbn[eval extra.OPT_MMAP]in V.
destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exists b;reflexivity.
Qed.
Definition few_check_price:N:=Eval vm_compute in check_cap Yyz rows_cap.
Lemma Ykbq:check_cap Yyz rows_cap=few_check_price/\dead_cost checkbody<=few_check_price/\Yyz<=rows_cap.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma Ykbr {F}(s:state 64 F):mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YSf s tab(YCv 24)) ->Ybr s checkbody few_check_price.
Proof.
intros M(tab&Name&pos&Slot&Le);rewrite YkMW in Le.
destruct(YhsS F s[strlit "block_gas_limit"])as(vs&L&En).
destruct vs as[|g[|? ?]];try discriminate L.
refine(goes_work F check_table 100 checkbody s _ few_check_price(check_table_ok F)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
destruct Ykbq as(Val&_&Cap).
refine(check_goes Yyz rows_cap g w _ Cap(N.le_refl _)_ _ _).
- intros t G;right;rewrite<-Wg,Name in G;injection G as<-.
unfold Ygw;rewrite<-Wm;unfold Yl in Slot;rewrite Slot;exact Le.
- intro sr;left;reflexivity.
- intros k K;rewrite<-Val;exact K.
Qed.
Theorem Ykbs:phase_ok AccessCheck few_check_price.
Proof.
destruct Ykbq as(Val&Dead&_).
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YkMK YeF)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaS in Work;exact(N.le_trans _ _ _(YkMJ _ _ en j Z Work)Dead). }
destruct(YkaJ start en(proj1 M)At)as(e&site&caller&args&ls&rt&Block&Path0&Here&Enter&En);subst en.
change(clock caller-1<>0)in Live.
destruct check_shapes as(_&_&_&Mark).
destruct(YtP list_mark check_name block list_site e caller site args Mark Path0 Here)as(y&PathY&Ly).
pose proof(reached_trans _ _ _ _ _ _ Block(Yaa _ _ _ _(YAH _ _ _ _ _ PathY)))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Ly))as Ty.
destruct(Ykbo y caller site args Ly Here)as(ll&lt&body&v&z&Eq0&Run&Gl&Mem&Dom).
pose proof(QdEk.YXb y _[]body ll lt listbody My Eq0 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry YkBA Eq0)as Rl.
destruct(Ykbp _ _ _ Run)as(bs&Gb);change(FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs))in Gb.
pose proof(QdFw.YkBy input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch y[]ll lt bs Rl Eq0 ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists y[]ll lt bs bo arr lg low Rl Eq0 ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
destruct(Ykbm start y z v ll bs bo arr pl rows n cell low M(Yac _ _ _ D)Rl My Cat Ready Run)as(dir&Name&pos& (Sd&Sc) &Le).
refine(Ykbr _ Me _ r t j E Good Work).
exists dir;split;[change(FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord dir));rewrite Gl;exact Name|].
exists pos;split;[|exact Le];split;[change(memaddrs caller(dir+n2w 24)%w);rewrite Dom;exact Sd|].
unfold Yl in*;change(memory caller(dir+n2w 24)%w=panSem.Word pos);rewrite Mem;exact Sc.
Qed.
End QdKC.
Module QdKD.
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
Import Qb4 QaR Qe9 Qaz QbZ QT QN QQ QdY.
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
Import QN QT Qbb QfR QaZ QZ QaP Qat QZ0.
Import alignment.
Import Qau QcN Qfk Qa8 Qe2 Qbe Qhr QjC Qor Qp0 QgQ QaL.
Import Qj1 QN QT QZ QQ Qab Qgb Qi7 QJ QaP Qat QZ0.
Import SourceSemantics.
Import extra.
Import Qj1 Qi7.
Import Qaz Qh5 Qa6 Qao Qgn QeM QdL Qb4 Qrl Q6L Q8y QXJ Qg7 QaBb QaT Qeg QmM Qhl Qgv Qj7 Qh7 QC1.
Import Base.
Import Qmk QaX QC1.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbL QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Import QCh QdB Qau QBR Qel QAN QQ QcIz QcIv Qw5 Qx9 QC1 Qj1 QZ0 Qat QcJ2 QcJ3 QcJ4 QcJ7 Qab Qhr.
Import QcJ9 Q2f Qi7 QcJA QcJB QcJC QcJD QT.
Import QcJE QJ.
Import Qs5 QsA QcJH QcJJ Qpp QcJP QcJO QcJQ QcJS QcJZ QTU Qaz QbZ.
Import QCh Qhr QdIN QdIO QdIP QdIQ QcJa Qx9 QdJx QcJ4 QcJ2 Qp0 QgQ QcN Qfk Qj1 Qbe QeM QTU QdB Qel QjC.
Local Opaque evaluate Yi.
Local Opaque source_work.
Local Abbreviation Ybr:=(Qb4.Ybr).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Definition sourceBase:N:=2701131776.
  Lemma cell_place(a w:word 64)c k:w2n a+(k+1)*c<=18446744073709551616 ->w2n w<=k ->0<c ->c<=4096 ->w2n(a+w*n2w c)%w=w2n a+w2n w*c.
Proof.
intros B L Z C.
assert(M:w2n w*c<=k*c)by(apply N.mul_le_mono_r;exact L).
assert(E:w2n(w*n2w c)%w=w2n w*c).
{ unfold word_mul;rewrite w2n_n2w,(w2n_n2w c);change(dimword 64)with 18446744073709551616;rewrite(N.mod_small c)by lia;apply N.mod_small;pose proof(w2n_lt a);lia. }
unfold word_add;rewrite w2n_n2w,E;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma Ykbt {F}(s:state 64 F)tab ks ns ord size stride cap pos next owns(o:word 64):YwF s tab ks ns ord size stride cap pos next ->w2n next<=cap ->YuH s ns(n2w size*n2w 8)%w next owns ->w2n o<w2n pos ->exists i v,memory s(YfR ord o)=panSem.Word i/\w2n i<=cap/\memory s(Yb1 ns i(n2w 8))=panSem.Word v/\(w2n v<=cap \/owns v).
Proof.
intros(_&root&live&tag& (Index&_) &Bound)Nx Rows Lt.
destruct Index as(_&_&_&_&_&_&_& (Tree&_&Le&_) &Order).
destruct(Order o Lt)as(i&Oi&Li);exists i.
destruct(memory s(Yb1 ns i(n2w 8)))as[v]eqn:Vi;exists v.
split;[exact Oi|split;[exact(Le i Li)|split;[reflexivity|]]].
pose proof(Tree i Li)as((Tag&_) &_&Kids).
destruct(classic(tag i=(n2w size*n2w 8)%w))as[Leaf|Inner].
- right;apply(Rows i v(Bound i Li));[rewrite<-Leaf;exact Tag|exact Vi].
- left;destruct(Kids Inner)as(l&h& (Fl&_) &_&Ll&_).
assert(l=v)as<- by(unfold YfQ in Fl;rewrite Vi in Fl;injection Fl as Fl;exact(eq_sym Fl));exact(Le l Ll).
Qed.
Lemma YbKn {F}(s:state 64 F)tab off a b:Yao s tab off a ->Yao s tab off b ->a=b.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as B;exact B. Qed.
  Lemma account_names {F}(s:state 64 F)hp acc owns vals parts records:mapped s ->YZf s hp acc owns vals ->Yov s hp acc 20 24 parts(fun _ ad=>records ad) ->exists ns ord cap pos,Yao s acc 24 pos/\Yao s acc 40 ns/\Yao s acc 48 ord/\w2n pos<=cap/\cap<100000000/\ w2n acc+88<=w2n ns/\w2n ns+(cap+1)*32<=w2n ord/\w2n ord+(cap+1)*8<=w2n hp/\ YVl s hp acc 20 24 parts ns((cap+1)*32) /\YVl s hp acc 20 24 parts ord((cap+1)*8) /\ forall o,w2n o<w2n pos ->exists i v,memory s(YfR ord o)=panSem.Word i/\w2n i<=cap/\memory s(Yb1 ns i(n2w 8))=panSem.Word v/\(w2n v<100000000 \/(vals v/\records v)).
Proof.
intros M Accs Index.
destruct(YkaF s hp acc parts _ Index)as(ks&ns&ord&pos&cap&Lay&End&Min&Cap&Sep).
pose proof(YauG _ _ _ _ _ _ _ _ _ M Lay)as(Small&_).
assert(Small2:cap<100000000)by(refine(N.le_lt_trans _ _ _ Small _);vm_compute;reflexivity);clear Small.
pose proof Lay as((TN&NO&_) &_&_&Ps&_&_&_&_&Sn&Sp&So).
exists ns,ord,cap,pos.
assert(Piece:forall b n,Ytf acc ks ns ord cap 24 b n ->YVl s hp acc 20 24 parts b n).
{ intros b n Seg;exists ks,ns,ord,pos,cap;exact(conj Lay(conj End(conj Min(conj Cap(conj Sep Seg))))). }
split;[exact Sp|split;[exact Sn|split;[exact So|split;[exact Ps|split;[exact Small2|split;[exact TN|split;[exact NO|split;[exact End|]]]]]]]].
split;[apply Piece;right;right;left;split;reflexivity|split;[apply Piece;right;right;right;split;reflexivity|]].
intros o Lt.
assert(Get:forall owns' vals',YH3 s hp acc 20 24 owns' ->YhN s acc(n2w 20*n2w 8)%w vals' ->exists i v,memory s(YfR ord o)=panSem.Word i/\w2n i<=cap/\memory s(Yb1 ns i(n2w 8))=panSem.Word v/\(w2n v<100000000 \/vals' v)).
{ intros owns' vals'(ks' &ns' &ord' &half&pos' &next&_&Ready&Nx&_&_&_&_&_&End')(nodes&nx&S40&S64&Rows).
pose proof Ready as((Lay' &Head) &_).
pose proof Lay' as(_&_&_&_&_&_&_&_&Sn' &Sp' &So').
pose proof(Head 64 next ltac:(auto))as Hn.
pose proof(YbKn s acc 40 _ _ Sn' S40)as E1;pose proof(YbKn s acc 64 _ _ Hn S64)as E2;subst nodes nx.
pose proof(YbKn s acc 40 _ _ Sn' Sn)as E3;pose proof(YbKn s acc 48 _ _ So' So)as E4;pose proof(YbKn s acc 24 _ _ Sp' Sp)as E5;subst ns' ord' pos'.
pose proof(YauG _ _ _ _ _ _ _ _ _ M Lay')as(Small&_).
assert(Small3:2*half<100000000)by(refine(N.le_lt_trans _ _ _ Small _);vm_compute;reflexivity);clear Small.
assert(Same:2*half=cap).
{ pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Q;rewrite Cap in Q.
assert(W:w2n(n2w cap:word 64)=w2n(n2w(2*half):word 64))by(exact(f_equal(fun x=>match x with panSem.Word a=>w2n a end)Q)).
rewrite !w2n_n2w in W;change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;lia. }
destruct(Ykbt s acc ks' ns ord 20 24(2*half)pos next vals' o Ready(proj2 Nx)Rows Lt)as(i&v&Oi&Ii&Vi&Alt).
exists i,v;split;[exact Oi|split;[lia|split;[exact Vi|]]];destruct Alt as[A|A];[left;lia|right;exact A]. }
destruct Accs as[Empty|(H1&T1)].
{ destruct Empty as(ks' &ns' &ord' &half&Lay' &_);pose proof Lay' as(_&_&_&_&_&_&_&_&_&Sp' &_).
pose proof(YbKn s acc 24 _ _ Sp' Sp)as E;subst pos;change(w2n o<0)in Lt;lia. }
destruct Index as[Empty|(H2&T2)].
{ destruct Empty as(ks' &ns' &ord' &half&Lay' &_);pose proof Lay' as(_&_&_&_&_&_&_&_&_&Sp' &_).
pose proof(YbKn s acc 24 _ _ Sp' Sp)as E;subst pos;change(w2n o<0)in Lt;lia. }
destruct(Get _ _ H1 T1)as(i&v&Oi&Ii&Vi&A1);destruct(Get _ _ H2 T2)as(i2&v2&Oi2&_&Vi2&A2).
rewrite Oi in Oi2;injection Oi2 as<-;rewrite Vi in Vi2;injection Vi2 as<-.
exists i,v;split;[exact Oi|split;[exact Ii|split;[exact Vi|]]].
destruct A1 as[A1|A1];[left;exact A1|destruct A2 as[A2|A2];[left;exact A2|right;split;[exact A1|exact(A2 s ltac:(intros b n a _ _;reflexivity))]]].
Qed.
  Definition Ykbu {F}(z:state 64 F)hp(ad:word 64):Prop:=exists r q,Yl z ad 0=panSem.Word(Qau.Yq r) /\Yl z ad 8=panSem.Word(Qau.Yq q) /\ YaR z hp r/\Yau r=32/\YaR z hp q/\Yau q=32.
Definition Ykbv {F}(z:state 64 F)hp(tab:word 64):Prop:=exists ns ord pos,Yao z tab 24 pos/\Yao z tab 40 ns/\Yao z tab 48 ord/\ forall o,w2n o<w2n pos ->exists i v,memory z(YfR ord o)=panSem.Word i/\memory z(Yb1 ns i(n2w 8))=panSem.Word v/\(w2n v<100000000 \/Ykbu z hp v).
Section Exit.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzV).
Hypothesis Rd:Ypx X s1 hp acc rows R out Q.
Hypothesis Wc:Yz6 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Lemma Ykbw z ad r:encoding s1 hp R out records zones z ->rows ad r ->records ad ->Ykbu z hp ad.
Proof.
intros E Hr Rec.
pose proof(proj1(proj1(proj1(proj1 Rd)))ad r Hr)as(Cell&_& (B32&Row&_&_) &_).
pose proof(proj2(proj2 Rd))as Reads.
destruct(read_total _ _ _ _ _ Reads ad r Hr)as(q&Hq).
pose proof(read_ready _ _ _ _ _ Reads ad q Hq)as(Q32&Rq&_&_).
pose proof(proj1(read_named _ _ _ _ _ Reads ad q Hq))as Cq.
assert(Keep:forall r0,YaR s1 hp r0 ->(forall c k,YV r0 c k ->away s1 R out records zones c k) ->YaR z hp r0).
{ intros r0 Row0 Aw;refine(YeU s1 z hp r0 Row0(YhtX s1 hp R out records zones M1 z E)(proj1(proj2 E))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones z c k a E(Aw c k Seg)(Yjm s1 hp r0 c k Row0 Seg)C). }
assert(Fit:forall off,off+8<=40 ->Yl z ad off=Yl s1 ad off).
{ intros off Off.
assert(P:YeK s1 hp acc parts records zones ad 40)by(right;left;split;[exact Rec|reflexivity]).
refine(Yhtb s1 hp R out records zones z ad 40 off E(Yhsy X Y s1 hp acc rows R out Q parts records zones Rd Wc ad 40 P)_ Off).
pose proof(proj1 Wc)as(_&_&_&Bd&_&Al);destruct(catalog_records _ _ _ _ _ Al ad Rec)as(b&n&Pb&L1&L2);destruct(Bd b n Pb)as(_&_&B3);lia. }
exists r,q;rewrite(Fit 0)by lia;rewrite(Fit 8)by lia.
split;[unfold Yl;change(memory s1(ad+n2w 0)%w=panSem.Word(Qau.Yq r));rewrite(proj1 WORD_ADD_0);exact Cell|split;[exact Cq|]].
split;[exact(Keep r Row(fun c k=>Yht1 X Y s1 hp acc rows R out Q parts records zones Rd Wc ad r c k Hr))|split;[exact B32|]].
split;[exact(Keep q Rq(fun c k=>Yht0 X Y s1 hp acc rows R out Q parts records zones Rd Wc ad q c k Hq))|exact Q32].
Qed.
Theorem Ykbx z:encoding s1 hp R out records zones z ->Ykbv z hp acc.
Proof.
intros E.
pose proof(proj1(proj2 Rd))as(_&_&Accs);pose proof(proj1 Wc)as(_&_&_&_&Index&_).
destruct(account_names s1 hp acc _ _ parts records M1 Accs Index)as(ns&ord&cap&pos& (Dp&Sp) & (Dn&Sn) & (Do&So) &Ps&Small&TN&NO&End&Pn&Po&Each).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
pose proof(YhtX s1 hp R out records zones M1 z E)as Dom.
assert(Kept:forall c k a,YVl s1 hp acc 20 24 parts c k ->w2n c+k<=w2n hp ->YC c k a ->memory z a=memory s1 a).
{ intros c k a P Le C;exact(kept_region s1 hp R out records zones z c k a E(Yhsy X Y s1 hp acc rows R out Q parts records zones Rd Wc c k(or_introl P))Le C). }
assert(Hd:forall off,off+8<=88 ->Yl z acc off=Yl s1 acc off).
{ intros off Off;refine(Yhtb s1 hp R out records zones z acc 88 off E(Yhsy X Y s1 hp acc rows R out Q parts records zones Rd Wc acc 88(or_introl(YkaG s1 hp acc parts _ Index)))_ Off);lia. }
exists ns,ord,pos;unfold Yao;rewrite Dom,!Hd by lia.
split;[exact(conj Dp Sp)|split;[exact(conj Dn Sn)|split;[exact(conj Do So)|]]].
intros o Lt;destruct(Each o Lt)as(i&v&Oi&Ii&Vi&Alt);exists i,v.
rewrite(Kept ord((cap+1)*8)(YfR ord o)Po End).
2:{ unfold YC,YfR;rewrite(cell_place ord o 8 cap)by lia;lia. }
rewrite(Kept ns((cap+1)*32)(Yb1 ns i(n2w 8))Pn ltac:(lia)).
2:{ unfold YC,Yb1.
assert(Ei:w2n(i*n2w 32+n2w 8)%w=w2n i*32+8).
{ rewrite<-(N.add_comm 8);transitivity(w2n(n2w 8+i*n2w 32)%w);[f_equal;apply WORD_ADD_COMM|exact(cell_place(n2w 8)i 32 cap ltac:(change(w2n(n2w 8:word 64))with 8;lia)Ii eq_refl ltac:(lia))]. }
unfold word_add at 1 3;rewrite !w2n_n2w,Ei;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
split;[exact Oi|split;[exact Vi|]].
destruct Alt as[A|((r&Hr) &Rec)];[left;exact A|right;exact(Ykbw z v r E Hr Rec)].
Qed.
End Exit.
End QdKD.
Module QdKE.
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
Import Qb4 QaR Qe9 QU Qaz QbZ QT QN QQ QdY.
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
Import QN QT QU Qaa Qa1 Qbb QfR QZ Qag QaP Qat QZ0.
Import alignment.
Import Qau QcN Qa8 QaL QG.
Import QN QT QU QZ Qaa QQ Qab Qa1 Qgb Qi7 QJ QaP Qat QZ0.
Import SourceSemantics.
Import extra.
Import Qi7.
Import Qaz Qh5 Qa6 Qao Qgn QdL Qb4 Qrl Q6L Q8y QXJ Qg7 QaBb QaT Qeg QmM Qhl Qgv Qj7 Qh7.
Import Base.
Import Qmk QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbL QaM QaH Qfv Qo3 QsC Qfy.
Import list.
Open Scope N_scope.
Import QdB QG Qau QBR QAN QQ QcIz QcIv Qey Qw5 QcJ0 QZ0 Qat QcJ2 QcJ3 QcJ4 QcJ7 Qab.
Import QcJ9 Q2f Qi7 QcJA QcJB QcJC QcJD QT.
Import QcJE QcJ0 QcJF QHG Qag QJ.
Import Qs5 QsA QcJH QcJJ Qpp QcJP QcJO QcJQ QcJS QcJZ QTU Qaz QbZ.
Import QdB Q8W QdIN QdIO QdIP QdIQ QcJa QcJ2 QcJ4 QdJx QdKD QcN.
Local Opaque evaluate Yi.
Local Opaque source_work.
Local Abbreviation Ybr:=(Qb4.Ybr).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Definition sourceBase:N:=2701131776.
  Lemma Ykby {F}(s t:state 64 F)h tab:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ykbv s h tab ->Ykbv t h tab.
Proof.
intros M D B(ns&ord&pos&A1&A2&A3&Each);exists ns,ord,pos;unfold Yao,Yl in*;rewrite D,M.
split;[exact A1|split;[exact A2|split;[exact A3|]]];intros o L;destruct(Each o L)as(i&v&Oi&Vi&Alt);exists i,v.
split;[exact Oi|split;[exact Vi|]];destruct Alt as[Al|(r&q&C0&C8&Rr&Br&Rq&Bq)];[left;exact Al|right].
exists r,q;unfold Yl in*;rewrite M;split;[exact C0|split;[exact C8|]].
split;[exact(Yij s t h r M D B Rr)|split;[exact Br|split;[exact(Yij s t h q M D B Rq)|exact Bq]]].
Qed.
Theorem Ykbz {F}(X Y:word 64->N->Prop)(start en z:state 64 F)v hp acc rows R out Q parts records zones bs r8 r24:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Ypx X en hp acc rows R out Q ->Yz6 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yq r8) ->Yl en bs 24=Word(Yq r24) ->YaD en hp r8 ->YaD en hp r24 ->Yau r8=20 ->Yau r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->evaluate(listbody,en)=(Some(panSem.Return v),z) ->exists tab,FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord tab) /\YSf z tab(YCv 24) /\exists h,Ykbv z h tab.
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 Run.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QcJa.Yhxr in At,Run;unfold QcJa.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(sr&u1&E1&Run1&Z1);clear Run.
pose proof(QcJa.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yq r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QcJa.one_shape _ _ _ E1)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(cp&u2&E2&Run2&Z2);clear Run1.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QcJa.one_shape _ _ _ E2)))as At2.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(iv&u3&E3&Run3&Z3);clear Run2.
assert(Siv:One=shape_of iv)by(cbn[eval]in E3;injection E3 as<-;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 Siv))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")iv _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YNs X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yq r24))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3 Siv.
destruct(seq_split _ _ s3 u3 _ Run3 ltac:(vm_compute;reflexivity)(or_intror(ex_intro _ v eq_refl)))as(s4&Lp1&Run4);clear Run3.
pose proof(Yhvo X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yap _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QcJa.Yhxq in*;destruct(returned_decl _ _ _ _ _ _ _ Run4)as(ar&u5&E5&Run5&Z5);clear Run4.
pose proof(QcJa.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YC.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yq r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QcJa.one_shape _ _ _ E5)))as At5;clear At4.
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YNs X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yq r8))by(unfold s5,Ya;looks;reflexivity).
clearbody s5;assert(Ok:Some(panSem.Return v)=None \/exists w,Some(panSem.Return v)=Some(panSem.Return w))by(right;exists v;reflexivity).
destruct(seq_split _ _ s5 u5 _ Run5 eq_refl Ok)as(s6&A6&Run6);destruct(seq_split _ _ s6 u5 _ Run6 eq_refl Ok)as(s7&A7&Run7).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))(seq_right_run _ _ _ _ A7))as At7.
destruct(YEQ _ _ _ _ A6)as(c6&_& ->);destruct(YEQ _ _ _ _ A7)as(c7&_& ->).
set(s7:=set_var(strlit "i")c7 _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YNs X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yq r8))by(unfold s7,Ya;looks;exact L5).
clearbody s7;destruct(seq_split _ _ s7 u5 _ Run7 ltac:(vm_compute;reflexivity)Ok)as(s8&Lp2&Run8).
pose proof(Yhvp X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
pose proof Cat8 as(M8&_& (hp' &rows' &Q' &parts' &records' &zones' &_&Rd' &Wc') &Keep8).
destruct(Yhvi X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8(n2w 0))as(E' &T).
assert(S0:sem s8 hp' rows' R out Q' records' zones'(n2w 0)[]s8).
{ pose proof(YhtZ X s8 hp' acc rows' R out Q' records' zones' Rd' M8)as E0;pose proof E0 as(_&_&_& (h&H&_) &_);split;[exact E0|exists h;split;[exact H|intros x c[]]]. }
destruct(proj2(T s8 u5 _ S0 Run8)v eq_refl)as(Enc&_).
pose proof Wc' as(Dir&_);pose proof Dir as(_&Name&_&_&Index&_).
pose proof(YkaG s8 hp' acc parts' _ Index)as Piece.
pose proof(Yhsy X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' _ _(or_introl Piece))as Away.
assert(Room:w2n acc+88<=w2n hp')by exact(YkaH s8 hp' acc parts' _ Index).
pose proof(Yhtb s8 hp' R out records' zones' u5 acc 88 24 Enc Away Room ltac:(vm_compute;discriminate))as Cell.
destruct(YkMa s8 hp' acc parts' records' zones' M8 Dir)as(_&pos& (Dom&Slot) &Le).
pose proof Enc as(Mu&_&Gl&_).
exists acc;split;[rewrite Z1,Z2,Z3,Z5;change(FLOOKUP(globals u5)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gl by discriminate;exact Name|].
split;[|exists hp';rewrite Z1,Z2,Z3,Z5;apply(Ykby u5);[reflexivity|reflexivity|reflexivity|];exact(Ykbx X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8 u5 Enc)].
exists pos;split;[|exact Le].
rewrite Z1,Z2,Z3,Z5;split;[change(memaddrs u5(acc+n2w 24)%w);rewrite(proj2 Mu),<-(proj2 M8);exact Dom|change(Yl u5 acc 24=panSem.Word pos);rewrite Cell;exact Slot].
Qed.
End QdKE.
Module QdKF.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QrJ QsA QcJH Qpp QcJP QcJJ QcJK QcJO QcJQ QcJR QcJS QcJT QJ QxM.
Import Qgf.
Open Scope N_scope.
Import QdKB.
Local Opaque evaluate Yi source_work.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
  Definition Ykc0(w:world) (t o:word 64):word 64:=Ygw w(Ygw w(t+n2w 40)+(Ygw w(Ygw w(t+n2w 48)+o*n2w 8)*n2w 32+n2w 8))%w.
Definition names(w:world) (vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with| [panSem.Val(Word t);panSem.Val(Word o)],panSem.RStruct[panSem.Val(Word a);_;panSem.Val(Word c)]=>a<>n2w 0 ->w2n o<w2n(Ygw w(t+n2w 24)%w) /\c=Ykc0 w t o|_,_=>True end.
Definition Ykc1:spec:=fun vs w kx kr=>(forall k,k<=100 ->kx k) /\forall v k,k<=100 ->item_result v ->(match vs with[panSem.Val(Word t);panSem.Val(Word o)]=>YhxT t o w|_=>True end) ->names w vs v ->kr v w k.
Theorem Ykc2 F:@spec_ok F(strlit "htab_item")Ykc1.
Proof.
eapply(body_ok F[]20 _ _ _(Yh guestFn_htab_item));[exact specs_nil|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|[[o]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_htab_item;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|eexists _,_,_;reflexivity| |].
- left;match goal with H:_<>_|- _=>apply YsW in H;cbn[word_cmp]in H;rewrite YpC in H end.
destruct(N.ltb_spec(w2n o) (w2n(Ygw w(t+n2w 24)%w)));[discriminate|assumption].
- intro Bad;contradiction(Bad eq_refl).
- right;assumption.
- intros _;split;[|reflexivity].
destruct(N.ltb_spec(w2n o) (w2n(Ygw w(t+n2w 24)%w)))as[L|G];[exact L|exfalso].
assert(T:word_cmp NotLower o(Ygw w(t+n2w 24)%w)=true)by(cbn[word_cmp];rewrite YpC;destruct(N.ltb_spec(w2n o) (w2n(Ygw w(t+n2w 24)%w)));[lia|reflexivity]).
match goal with H:(if word_cmp NotLower _ _ then _ else _)=_|-_=>rewrite T in H;discriminate H end.
Qed.
Definition check_table:specs:=[(strlit "htab_item",Ykc1);(strlit "htab_has",quiet Ykbj);(strlit "udiv",Yfl Ykbk)].
Lemma price_in f n:sharp_listed sharp_rows f=Some n ->List.In(f,n)sharp_rows.
Proof. exact(YkaY sharp_rows f n). Qed.
Lemma check_table_ok F:@QdY.specs_ok F check_table.
Proof.
unfold check_table;tables.
- exact(Ykc2 F).
- assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_has")=Some(ps,(Yh guestFn_htab_has,sh)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&sh&D);refine(quiet_ok F 8 _ _ _ _ _ D _ _ _);[pose proof D as D2;vm_compute in D2;injection D2 as<- _;reflexivity| |vm_compute;reflexivity].
exact(Qx0.Ykbf F _ _(price_in(strlit "htab_has")Ykbj ltac:(vm_compute;reflexivity))_ _ _ D).
- assert(D:exists ps sh,FLOOKUP Yi(strlit "udiv")=Some(ps,(Yh guestFn_udiv,sh)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&sh&D);refine(Yu8 F _ _ _ _ _ D _).
exact(Qx0.Ykbf F _ _(price_in(strlit "udiv")Ykbk ltac:(vm_compute;reflexivity))_ _ _ D).
Qed.
  Definition rowed(d:word 64) (k:N):Prop:=k=0 \/YOp<=w2n d/\w2n d+8*(k-1)+8<=Ycp.
Lemma rowed_step(d c:word 64):rowed d(w2n c) ->w2n c<1000000000000 ->ordinaryDomain(d+c*n2w 8)%w ->rowed d(w2n c+1).
Proof.
intros L Small A;apply Yhvs in A.
assert(Ec:w2n(c*n2w 8)%w=w2n c*8)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;apply N.mod_small;change(dimword 64)with wrap;unfold wrap;lia).
right;destruct L as[Z|[Lo Hi]].
- assert(E0:(c*n2w 8)%w=n2w 0)by(apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0)in A;rewrite Z;lia.
- assert(Es:w2n(d+c*n2w 8)%w=w2n d+w2n c*8)by(rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,Ycp in*;lia]).
rewrite Es in A;lia.
Qed.
Lemma rowed_cap d k:rowed d k ->k<=rows_cap.
Proof. unfold rowed,YOp,Ycp,rows_cap;lia. Qed.
  Definition short(lim:N) (n:word 64):Prop:=lim=rows_cap \/w2n n<=lim.
Lemma round_step w t(i:word 64)lim:lim<=rows_cap ->rowed(Ygw w(t+n2w 48)%w) (w2n i) ->w2n i<=lim ->short lim(Ygw w(t+n2w 24)%w) ->w2n i<w2n(Ygw w(t+n2w 24)%w) ->YhxT t i w ->rowed(Ygw w(t+n2w 48)%w) (w2n(i+n2w 1)%w) /\w2n(i+n2w 1)%w<=lim/\w2n(i+n2w 1)%w=w2n i+1.
Proof.
intros Cap L Le Sh G[Bad|A];[lia|].
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YTv;unfold rows_cap,half in*;lia).
pose proof(rowed_step _ i L ltac:(unfold rows_cap in*;lia)A)as N1;rewrite Ei;split;[exact N1|split;[|reflexivity]].
destruct Sh as[->|Sh];[exact(rowed_cap _ _ N1)|lia].
Qed.
Ltac cwalk:=repeat first[match goal with|- quiet _ _ _ _ _=>unfold quiet;cbv beta iota| |- Ykc1 _ _ _ _=>unfold Ykc1;cbv beta iota end|progress lwalk].
Definition check_round:N:=1255862680000.
Definition check_loop k:=loop_at k(Yh guestFn_validate_block_access_list_gas_limit).
Ltac show_check:=cbv beta iota zeta delta[check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit Yh panLang.body].
Definition slot_env(j rcap sr sc ad s i cap items g:panSem.v 64):env:=[(strlit "j",j);(strlit "rcap",rcap);(strlit "sr",sr);(strlit "sc",sc);(strlit "ad",ad);(strlit "s",s);(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Theorem slots_check n lim(sr:word 64)sc ad s i cap(it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->short lim(Ygw w(sr+n2w 24)%w) ->a<=h -> (forall k,k<=h+10+check_round*(lim+1) ->kx k) -> (forall(j it':word 64)k,k<=h+10+check_round*(lim+1) ->kn(slot_env(ValWord j) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it')g)w k) ->goes check_table(Nat.add 20 n) (inner 0(check_loop 0)) (slot_env(ValWord(n2w 0)) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap Sh Ha Hx Hn;show_check;cbn[Nat.add].
apply(Ye1(fun l0 w0 a0=>w0=w/\exists j it':word 64,l0=slot_env(ValWord j) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it')g/\ rowed(Ygw w(sr+n2w 48)%w) (w2n j) /\w2n j<=lim/\a0<=h+check_round*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> &j&it' & -> &Ro&Lj&Co);unfold slot_env,check_table;reduce.
split;[apply Hx;unfold after,check_round in*;lia|split;intro G].
+destruct(QcJJ.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
cwalk;try solve[apply Hx;unfold after,check_round,Ykbj in*;lia].
all:try reflexivity.
all:match goal with R:YhxT _ _ _|- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R)as(N1&N2&N3)end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,check_round,Ykbj in*;lia]]].
+apply Hn;unfold after,check_round in*;lia.
Qed.
  Definition account_check(sub:N):N:=200+check_round*(sub+1).
Definition accounts_env(i cap items g:panSem.v 64):env:=[(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
  Definition reads_short(w:world) (t:word 64) (sub:N):Prop:=forall o,w2n o<w2n(Ygw w(t+n2w 24)%w) ->ordinaryDomain(Ykc0 w t o+n2w 0)%w ->ordinaryDomain(Ykc0 w t o+n2w 8)%w ->short sub(Ygw w(Ygw w(Ykc0 w t o+n2w 8)+n2w 24)%w).
Theorem accounts_check n lim sub(t:word 64) (it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w(strlit "bal_accounts")=Some(ValWord t) ->short lim(Ygw w(t+n2w 24)%w) ->reads_short w t sub ->a<=h -> (forall k,k<=h+10+account_check sub*(lim+1) ->kx k) -> (forall(i it':word 64)k,k<=h+10+account_check sub*(lim+1) ->kn(accounts_env(ValWord i) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it')g)w k) ->goes check_table(Nat.add 60 n) (check_loop 0) (accounts_env(ValWord(n2w 0)) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;show_check;cbn[Nat.add].
apply(Ye1(fun l0 w0 a0=>w0=w/\exists i it':word 64,l0=accounts_env(ValWord i) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it')g/\ rowed(Ygw w(t+n2w 48)%w) (w2n i) /\w2n i<=lim/\a0<=h+account_check sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> &i&it' & -> &Ro&Li&Co);unfold accounts_env,check_table;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:account_check sub*(lim+1)=account_check sub*lim+account_check sub)by lia.
assert(Mono:account_check sub*w2n i<=account_check sub*lim)by(apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in*;lia|split;intro G].
+destruct(QcJJ.signed_true i _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Mono1:account_check sub*(w2n i+1)<=account_check sub*lim+account_check sub)by lia.
cwalk.
all:try solve[apply Hx;unfold after,account_check in*;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v|- _=>is_var v;injection E as<-;unfold panSem.ValWord in*;cbv beta iota in*end.
all:match goal with R:YhxT _ _ _|- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R)as(N1&N2&N3)end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in*;unfold account_check in*;lia]]].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slots_check with(lim:=sub) (h:=a1);[exact CapS|(match goal with N:names w[panSem.Val(Word t);panSem.Val(Word i)] (panSem.RStruct[panSem.Val(Word ?x);_;_]),Z:(if word_cmp NotEqual ?x(n2w 0)then _ else _)<>_|- _=>let Nz:=fresh "Nz" in assert(Nz:x<>n2w 0)by(let Q:=fresh in intro Q;rewrite Q in Z;apply Z;reflexivity);destruct(N Nz)as[Lt ->];apply(ShS i Lt);assumption end)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,account_check in*;lia|]end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
cwalk.
all:try solve[apply Hx;unfold after,account_check in*;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in*;unfold account_check in*;lia]]].
+apply Hn;unfold after in*;lia.
Qed.
  Definition check_cap(lim sub:N):N:=5000+account_check sub*(lim+1).
Definition count_short(w:world) (lim:N):Prop:=forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->short lim(Ygw w(t+n2w 24)%w).
Theorem check_goes lim sub g w(kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->reads_short w t sub) ->(forall k,k<=check_cap lim sub ->kx k) ->goes check_table 100(Yh guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
cwalk.
all:try solve[apply Hx;unfold after,check_cap in*;lia].
match goal with E:wg w _=Some(panSem.Val(Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply accounts_check with(lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact(ShS t E)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,check_cap in*;lia|]end.
intros i it2 k2 Hk2;unfold accounts_env,check_table;reduce.
cwalk.
all:solve[apply Hx;unfold after,check_cap,Ykbk in*;lia].
Qed.
End QdKF.
Module QdKG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QT Qcc QJ QN QG.
Import words.
Import QG QQ QJ QN QT Qbs QaH QaX Qae Qaq Qbl QaT Qhf QbY Qab Qcc Qbh Qau Qfw Qa8 QbL Qfv QfG QhN Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP QavS Qcc Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF QcN Q5N.
Import QhQ Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP QaYG Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe Qas QQw Qcc Qau Qbs QcA QN QT QJ QG QQ QaX Qae QaT Qab QbL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QaX.
Import QNp QY2 Qb0x QQ QaH QfG QJ Qab Qfv QN Qae Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qaz QhN Qbs QhQ QcYL QcYM QT QQ QaH QJ Qab QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qrr QoV Qq8 QoQ QcA QOc QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Q8M Qas Qcc Qou Q0Q Qlr Qha QiW QcO QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhP Qig QcZC QcY0.
Import QhN Qw4 QwY QhQ.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8 QcN.
Import QLu QIL QCI.
Import Qbq.
Import QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3 Qb4.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC Qaq QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QN QQ Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw4.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4L.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 QRn QbRR Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 QcN Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpM QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 Qaz QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF Qaq.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhQ QIy QK9 QKL QsC QDT Qw4 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBV QzD QBy QBW QCD QNF QNT QOa QNo QNU QOi QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 Qbl QDD QL7 QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QcN QDM Qbh.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRn Qh8.
Import Qeg.
Import Q7S Qae QbRZ.
Import QPa QPO Qoz Qaq Qtb QbL QBF.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb QN QG QkT.
Import QiS Qje Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qgk Qfs Ql8 Qae Qa3 Qpe Qbq Qaz QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QgV QmJ QSN.
Import FrameIterationWork Qa4 QaR QhP QoF Qrb.
Import Qqn QoQ Qha Qaz Qbz Qa3 QBD Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu.
Import BBCopy.
Import QoV Qou Qhn Qbq Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6f QUT.
Import Qcpi Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qaq Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 QdB Qab QaP QT Qcc QQ QJ QN QEK Qau Qbl Qbh Qit Qas QG Qae QaT QDz Qt8 QPS QcA QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qa8 Qq7 QQG QchV QaH.
Import Q9k Q6P Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QG QJ QN QT QQ QbY Qcc Qae Qiz.
Import Q0S Qcq2 QaX.
Import QaZQ QaY3.
Import QQG.
Import QcN Qa8.
Import QcF QaP QEK Qaq Qc7 QkC QdB Qq7 QJ Qab QQ QG QN QT Qbh Qbl QaT QcvB QcvD QctM QF0 Q6P Q2P Qcc Qau Qae QdDs Qc3V QqP QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qfy ProtectedGlobal.
Import SiteTracker Q9z QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QdDz QaM Qanp Qann Qano QdDr QdDv QdDw QdE0 QdE1 QdDu QdEO QdEk QdFg.
Import QdFk QdIL Q8W QTU QdBi Qau.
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
Import Qb4 QaR Qe9 QT QN QQ QdY Qgf QzV Q8W QdIN Qaz QJ QbZ QaT QTU Qbh Qau QcIv QcIz QdEk QcJZ QdIO Qcc QcIw QdEB QcA QRq Qae Qbl.
Import SiteTracker QJ QQ QdDY QdFk.
Open Scope N_scope.
Import QdIQ QcJJ QcJT QdIP QdJx QdJy QdKB QdKC QdKD QdKE QcN Qs5 Q8W QTU QdKF.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybr:=(Qb4.Ybr).
Local Abbreviation checkbody:=(Yh guestFn_validate_block_access_list_gas_limit).
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation check_name:=(strlit "validate_block_access_list_gas_limit").
  Theorem Ykc3(start caller z:St)v ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbT caller bo arr pl rows n bs cell ->Yk7S caller bs low arr ->evaluate(listbody,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->exists tab,FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord tab) /\YSf z tab(YCv 24) /\exists h,Ykbv z h tab.
Proof.
intros Ms Bs At Mc Cat Ready Run;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkMQ caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaJ]) ->exists r,YaV caller bs row r/\YaD caller hq r/\forall b m,YV r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk4f caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaJ]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaJ]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qau.Yq r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qau.Yq r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(Ykbz X Y start en z v hq acc grows R out Q parts records zones bs r8 r24 Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24 Run).
- exact(YKF X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yhsf X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
Qed.
  Definition key_rows:N:=Eval vm_compute in YCv 32.
Lemma Ykc4 {F}(s:state 64 F)h r:mapped s ->YaR s h r ->Yau r=32 ->YSf s(Qau.Yq r)key_rows.
Proof.
intros M(Ready&_)B;pose proof(Yhxt s h r M Ready)as Cnt;refine(Yhxv _ _ _ _ _ Cnt).
destruct Ready as(_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&_)).
pose proof Lay as(_&_&_&_&Wide&_);rewrite B in Wide.
change key_rows with((2952790016-2701131776-88)/(32+40)-1);unfold YCv;apply N.sub_le_mono_r;apply N.div_le_compat_l;lia.
Qed.
Lemma Ykc5 {F}(y caller:state 64 F)site args:lreach list_site y site caller ->YN site check_name args ->exists ll lt body v z,QJ.entry_call y(strlit "build_block_access_list_rlp")[]body ll lt/\ evaluate(body,set_locals ll(dec_clock y))=(Some(panSem.Return v),z) /\globals caller=globals z/\memory caller=memory z/\memaddrs caller=memaddrs z/\be caller=be z.
Proof.
intros L Here;destruct check_shapes as((k&sh&E) & (xs&C) &No&_);rewrite E in L.
destruct(QdDY.lreach_first _ _ _ _ L)as[(-> &_)|(r&u&Step&Rest)].
{ destruct Here as(Bad&_);discriminate Bad. }
inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 Run1 S1 S2];subst.
assert(caller=set_var k v1(set_locals(locals y)u1))as ->.
{ destruct(QdDY.lreach_seq _ _ _ _ _ _ _ Rest Here)as[A|(t&_&A)].
- rewrite C in A;destruct(QdDY.lreach_first _ _ _ _ A)as[(_& ->)|(r2&u2&Bad&_)];[reflexivity|inversion Bad].
- pose proof(QdDY.Yk3h _ _ _ _ _ _ A Here)as Yes;rewrite No in Yes;discriminate Yes. }
eexists ll,_,bd,v1,u1;split;[exact Enter1|split;[exact Run1|split;[reflexivity|split;[reflexivity|split;reflexivity]]]].
Qed.
End QdKG.
Module QdKH.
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
Import QaR Qe9 QU Qaz QbZ QT QN QQ QdY QhR Qs5 QrJ QsA QcJH Qpp QcJP QcJJ QcJK QcJO QcJQ QcJR QcJS QcJT QJ.
Import Qgf.
Open Scope N_scope.
Import QdKB QdKF QdIV Qh3 QaL.
Local Opaque evaluate Yi source_work.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
  Definition quick_table(w:world) (t:word 64):Prop:=forall F(s:state 64 F),mapped s ->YN8 s w ->exists nodes root live tag,Yao s t 0(n2w 32) /\Yao s t 40 nodes/\Yao s t 56 root/\(root<>n2w 0 ->YqH s nodes(n2w 32*n2w 8)%w live tag/\live root).
Definition Ykc6:spec:=fun vs w kx kr=>(forall k,k<=Ykbj ->kx k) /\forall v k,k<=Ykbj ->(match vs with[panSem.Val(Word t);_]=>quick_table w t ->k<=YkMi|_=>True end) ->kr v w k.
Lemma Ykc7 F:@spec_ok F(strlit "htab_has")Ykc6.
Proof.
assert(D:FLOOKUP Yi(strlit "htab_has")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_has,One)))by(vm_compute;reflexivity).
pose proof(check_table_ok F(strlit "htab_has") (quiet Ykbj)ltac:(reflexivity))as Q.
intros ps body sh D' s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
pose proof D' as D2;rewrite D in D2;injection D2 as<- <- <-.
destruct vs as[|v0[|v1[|? ?]]];try discriminate Sh.
pose proof(Q _ _ _ D' s w[v0;v1] (fun k0=>k0<=Ykbj) (fun v2 w2 k0=>w2=w/\k0<=Ykbj)M W L Sh(conj(fun k0 H=>H) (fun v2 k0 H=>conj eq_refl H))r t k E Nt K)as G.
destruct r as[[]|];try exact(Hx k G).
destruct G as(w' &Wt& -> &Le);exists w;split;[exact Wt|apply Hr;[exact Le|]].
destruct v0 as[[t0]|?|? ?];try exact I.
intro Qt;destruct(Qt F s M W)as(nodes&root&live&tag&S0&S40&S56&Tree).
destruct(YkMj root)as(p&Price&Lp);refine(N.le_trans _ _ _ _ Lp).
refine(YkMh s t t0 nodes root live tag 32 _ k p M _ S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price E K).
unfold Ya;rewrite L;vm_compute;reflexivity.
Qed.
Definition Ykc8:specs:=[(strlit "htab_item",Ykc1);(strlit "htab_has",Ykc6);(strlit "udiv",Yfl Ykbk)].
Lemma Ykc9 F:@QdY.specs_ok F Ykc8.
Proof.
pose proof(check_table_ok F)as T;unfold Ykc8;tables.
- exact(Ykc2 F).
- exact(Ykc7 F).
- exact(T(strlit "udiv") (Yfl Ykbk)ltac:(reflexivity)).
Qed.
Definition YkcA:N:=Eval vm_compute in YkMi+2812.
Ltac row_fact R:=match goal with N:names _[panSem.Val(Word _);panSem.Val(Word ?i)] (panSem.RStruct[panSem.Val(Word ?x);_;_]),Z:(if word_cmp NotEqual ?x(n2w 0)then _ else _)<>_|- _=>let Nz:=fresh "Nz" in assert(Nz:x<>n2w 0)by(let Q:=fresh in intro Q;rewrite Q in Z;apply Z;reflexivity);let Lt:=fresh "Lt" in let Eq:=fresh "Eq" in destruct(N Nz)as[Lt Eq];try rewrite Eq in*;apply(R i Lt);assumption end.
Ltac quick_cwalk:=repeat first[match goal with|- quiet _ _ _ _ _=>unfold quiet;cbv beta iota| |- Ykc1 _ _ _ _=>unfold Ykc1;cbv beta iota| |- Ykc6 _ _ _ _=>unfold Ykc6;cbv beta iota end|progress lwalk].
Ltac quick_show_check:=cbv beta iota zeta delta[check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit Yh panLang.body].
Theorem YkcB n lim(sr sc:word 64)ad s i cap(it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->quick_table w sc ->short lim(Ygw w(sr+n2w 24)%w) ->a<=h -> (forall k,k<=h+10+Ykbj+YkcA*(lim+1) ->kx k) -> (forall(j it':word 64)k,k<=h+10+YkcA*(lim+1) ->kn(slot_env(ValWord j) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr) (ValWord sc)ad s i cap(ValWord it')g)w k) ->goes Ykc8(Nat.add 20 n) (inner 0(check_loop 0)) (slot_env(ValWord(n2w 0)) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr) (ValWord sc)ad s i cap(ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap Qt Sh Ha Hx Hn;quick_show_check;cbn[Nat.add].
apply(Ye1(fun l0 w0 a0=>w0=w/\exists j it':word 64,l0=slot_env(ValWord j) (ValWord(Ygw w(sr+n2w 24)%w)) (ValWord sr) (ValWord sc)ad s i cap(ValWord it')g/\ rowed(Ygw w(sr+n2w 48)%w) (w2n j) /\w2n j<=lim/\a0<=h+YkcA*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> &j&it' & -> &Ro&Lj&Co);unfold slot_env,Ykc8;reduce.
split;[apply Hx;unfold after,YkcA in*;lia|split;intro G].
+destruct(QcJJ.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
quick_cwalk;repeat match goal with H:quick_table _ _ ->_|- _=>specialize(H Qt)end;try solve[apply Hx;unfold after,YkcA,YkMi,Ykbj in*;lia].
all:try reflexivity.
all:match goal with R:YhxT _ _ _|- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R)as(N1&N2&N3)end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,YkcA,YkMi in*;lia]]].
+apply Hn;unfold after,YkcA in*;lia.
Qed.
  Definition YkcC(sub:N):N:=200+YkcA*(sub+1).
  Definition rows_ready(w:world) (t:word 64) (sub:N):Prop:=forall o,w2n o<w2n(Ygw w(t+n2w 24)%w) ->ordinaryDomain(Ykc0 w t o+n2w 0)%w ->ordinaryDomain(Ykc0 w t o+n2w 8)%w ->quick_table w(Ygw w(Ykc0 w t o+n2w 0)%w) /\short sub(Ygw w(Ygw w(Ykc0 w t o+n2w 8)+n2w 24)%w).
Theorem YkcD n lim sub(t:word 64) (it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w(strlit "bal_accounts")=Some(ValWord t) ->short lim(Ygw w(t+n2w 24)%w) ->rows_ready w t sub ->a<=h -> (forall k,k<=h+10+Ykbj+YkcC sub*(lim+1) ->kx k) -> (forall(i it':word 64)k,k<=h+10+YkcC sub*(lim+1) ->kn(accounts_env(ValWord i) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it')g)w k) ->goes Ykc8(Nat.add 60 n) (check_loop 0) (accounts_env(ValWord(n2w 0)) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;quick_show_check;cbn[Nat.add].
apply(Ye1(fun l0 w0 a0=>w0=w/\exists i it':word 64,l0=accounts_env(ValWord i) (ValWord(Ygw w(t+n2w 24)%w)) (ValWord it')g/\ rowed(Ygw w(t+n2w 48)%w) (w2n i) /\w2n i<=lim/\a0<=h+YkcC sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> &i&it' & -> &Ro&Li&Co);unfold accounts_env,Ykc8;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:YkcC sub*(lim+1)=YkcC sub*lim+YkcC sub)by lia.
assert(Mono:YkcC sub*w2n i<=YkcC sub*lim)by(apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in*;lia|split;intro G].
+destruct(QcJJ.signed_true i _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Mono1:YkcC sub*(w2n i+1)<=YkcC sub*lim+YkcC sub)by lia.
quick_cwalk.
all:try solve[apply Hx;unfold after,YkcC in*;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v|- _=>is_var v;injection E as<-;unfold panSem.ValWord in*;cbv beta iota in*end.
all:match goal with R:YhxT _ _ _|- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R)as(N1&N2&N3)end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in*;unfold YkcC in*;lia]]].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply YkcB with(lim:=sub) (h:=a1);[exact CapS|match goal with|- quick_table _ _=>row_fact ShS end|row_fact ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,YkcC in*;lia|]end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
quick_cwalk.
all:try solve[apply Hx;unfold after,YkcC in*;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in*;unfold YkcC in*;lia]]].
+apply Hn;unfold after in*;lia.
Qed.
  Definition YkcE(lim sub:N):N:=5000+Ykbj+YkcC sub*(lim+1).
Theorem YkcF lim sub g w(kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->rows_ready w t sub) ->(forall k,k<=YkcE lim sub ->kx k) ->goes Ykc8 100(Yh guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
quick_cwalk.
all:try solve[apply Hx;unfold after,YkcE in*;lia].
match goal with E:wg w _=Some(panSem.Val(Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply YkcD with(lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact(ShS t E)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,YkcE in*;lia|]end.
intros i it2 k2 Hk2;unfold accounts_env,Ykc8;reduce.
quick_cwalk.
all:solve[apply Hx;unfold after,YkcE,Ykbk in*;lia].
Qed.
End QdKH.
Module QdKI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QT QJ QY QN.
Import words.
Import QQ QJ QN QT Qbs Qbe QaH QY QaX Qac Qah QaT QaL Qaw QZ Qhf QaJ QbY Qab Qau Qfw QaE Qa8 QbL Qfv QfG QhN Qao.
Import Qem.
Import option.
Import Qaz QbZ QaP QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF QcN Q5N.
Import QhQ Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP QaZ Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7 QeM Qh3.
Import QaJ QNp QLe Qas QZ QQw QaE Qau Qbs QN QT QJ QQ QY QaX Qac Qah QaT Qaw Qab QbL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbL QaX.
Import QaJ QNp QY2 Qb0x QZ QaL QQ QaH QfG Qac QJ Qab Qfv QY QN Qbs.
Import Base.
Import Qaw Qas QZ QaM QfG Qfv Qau Qaz QhN Qbs QhQ QcYL QcYM QT Qah QQ QaH Qac QJ Qab QY QN.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qrr QoV Qq8 QoQ QOc QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Q8M Qas Qou Q0Q Qlr Qha QiW QcO QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhP Qig QcZC QcY0.
Import QhN Qw4 QwY QhQ.
Import QmG.
Import QaE.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8 QcN.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3 Qb4.
Import Qgb.
Import ProtectedGlobal.
Import QaM Qah Qaw QkC QBV Qtb QzD QaJ Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QaH QT Qao QN QQ Qaz QaL QZ QuX QbZ QiP Qab QaZ.
Import FrameIterationWork.
Import QJ QY Qbe Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw4.
Import QkC Qh8 QaX QaJ Qgv.
Import QG5.
Import Q4L.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 Q8K QRn Q4E QbRR Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qah Qaw Qfv QTP Qgb QbL Qrl Qg7 Qa8 QcN Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpM QRU QaE Qas QaL Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QT QN QQ QZ QfG QaH QJ Qa4 Qaz QaR Qab.
Import Qao FrameIterationWork.
Import QY QaZ Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qbe QaJ Qgv QhQ QIy QK9 QKL QsC QDT Qw4 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBV QzD QBy QBW QCD QNF QNT QOa QNo QNU QOi QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7 Qh3.
Import QAT QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0 QeM.
Import Qkm.
Import Qv8 QDD QL7 QaE QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QcN QDM QaL.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRn Qh8.
Import Qeg.
Import Qaw.
Import Q7S QbRZ Qac Qah.
Import QPa QPO Qoz Qtb QbL QBF.
Import QsL Qkt QU5 QE6 QadW Qab Qex Qaz QaZ QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV QcZH Qbz Qui Qao Qub.
Import QZ Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb QY QN QkT.
Import QiS Qje Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QaJ QaE QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qkj QZ Qab Qac Qgk Qfs Ql8 Qa3 Qpe Qbq Qaz QaR QjW Qah Qaw QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QgV QmJ QSN.
Import FrameIterationWork Qa4 QaR QhP QoF Qrb.
Import Qqn QoQ Qha Qaz Qbz Qa3 QBD Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QcTn Qp1 Qcu.
Import BBCopy.
Import QoV Qou Qhn Qbq Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG QAF QfY QcB.
Import Qc3d QHL Qp9 Qt9 QcHv QXx QcHy QcI2 Q7v Q2P Qc3c QkT Qiz Q6f QUT.
Import Qcpi Qci2 QcqR.
Import QcpU QcpV.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QeM Qh3.
Import Qah Qaw.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 Qac QaJ QdB Qab QaP QT QQ QJ QN QEK Qau QaL Qit QaE QZ Qas QY QaT QDz Qt8 QPS QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qa8 Qq7 QQG QchV QaH.
Import Q9k Q6P Qic QSO QbY QfQ QK4 Qcpb QXe QPX Qcq4 Qtu Q9z.
Import QQG Qcq9 QaE QJ QN QT QQ Qac QY Qaw Qah QaJ QbY QZ Qiz.
Import Q0S Qcq2 QaX.
Import QaYk.
Import Qc3Q.
Import QaZQ QaY3 Qbe.
Import Qc3G QQG.
Import QcN QZ Qa8.
Import QcF QaP Qah QEK QY Qc7 QkC QdB Qq7 QJ QaJ Qab QQ QN QT Qac QaT QcvB QcvD QctM QF0 Q6P Q2P Qau QdDs Qc3V QqP QaE QK4 Qcq4 QPX Qcq3 QcO QdDy Qcv5 QcvH QcvI QdDc QdDd QdDe QdDo.
Import Qiz Qfy ProtectedGlobal.
Import SiteTracker Q9z QXe.
Import QUJ QSY QzX Qtu Qic QdDt QdDY QdDz Qaw QaM Qsw Qanp Qann Qano QaL QdDr QdDv QdDw QdE0 QdE1 QdDu QdEO QdEk QdFg.
Import QdFk QdIL Q8W QTU QdBi Qau.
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
Import Qb4 QaR Qe9 QT QN QQ QfC QdY QhR QcL Qgf Qdk QeT QzV QzZ Q8W QdIN Qaz QJ QbZ QaT QTU QaL Qau QaE QZ QcIv QcIz QdEk QcJZ QdIO QdEB QRq Qaw.
Import SiteTracker QJ QQ QY QdDY Qsw QdFk.
Open Scope N_scope.
Import QdIQ QcJJ QhR QcJT QdIP QdJx QdJy QdKB QdKC QdKD QdKE QcN QeM Qs5 Q8W QTU QdKF QdKG QdKH Qh3 Qbe.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybr:=(Qb4.Ybr).
Local Abbreviation checkbody:=(Yh guestFn_validate_block_access_list_gas_limit).
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation check_name:=(strlit "validate_block_access_list_gas_limit").
  Lemma YkcG(t:word 64):ordinaryDomain(t+n2w 48)%w ->ordinaryDomain(t+n2w 64)%w ->ordinaryDomain(t+n2w 56)%w.
Proof.
intros A B;assert(Top:w2n(t+n2w 64)%w+8<=33806089704)by exact(proj2(QfC.YCC _ B));unfold ordinaryDomain in*;apply pan_globalsProof.in_addresses in A as(i&E&Li);apply pan_globalsProof.in_addresses.
change(i<3888119741)in Li;change((t+n2w 48)%w=(n2w sourceBase+n2w i*n2w 8)%w)in E.
assert(Up:forall d,(t+n2w(48+d))%w=(n2w(sourceBase+i*8+d):word 64)).
{ intro d;rewrite<-word_add_n2w,WORD_ADD_ASSOC,E,word_mul_n2w,!word_add_n2w;reflexivity. }
pose proof(Up 16)as U;change(48+16)with 64 in U;rewrite U,w2n_n2w in Top;change(dimword 64)with 18446744073709551616 in Top;change sourceBase with 2701131776 in Top.
rewrite N.mod_small in Top by lia.
exists(i+1);split;[|change(i+1<3888119741);lia].
change((t+n2w 56)%w=(n2w sourceBase+n2w(i+1)*n2w 8)%w);pose proof(Up 8)as V;change(48+8)with 56 in V;rewrite V,word_mul_n2w,word_add_n2w;f_equal;lia.
Qed.
  Lemma YkcH {F}(s0:state 64 F)h r w:mapped s0 ->wm w=memory s0 ->YaR s0 h r ->Yau r=32 ->quick_table w(Qau.Yq r).
Proof.
intros M0 Wm(Ready&Links)B G s M(Ws&_).
assert(Mem:memory s=memory s0)by exact(eq_trans Ws Wm).
assert(Dom:memaddrs s=memaddrs s0)by(rewrite(proj2 M),(proj2 M0);reflexivity).
assert(Slot:forall t off a,Yao s0 t off a ->Yao s t off a)by(intros t off a(D&C);unfold Yao,Yl in*;rewrite Dom,Mem;exact(conj D C)).
destruct Links as[Empty|(pos&next&live&tag&slots&root&_&Row)].
- destruct Ready as(_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&Head&_)).
pose proof Lay as(_&_&_&_&_&S0&_&_&S40&_&S48);rewrite B in S0.
exists(array_nodes(table_arrays_at r)),(n2w 0),(fun _=>False),(fun _=>n2w 0).
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[|intro Bad;contradiction(Bad eq_refl)]]].
apply Slot;split;[|exact Empty].
pose proof(proj1 S48)as D48;pose proof(proj1(Head 64 next ltac:(auto)))as D64;rewrite(proj2 M0)in*;exact(YkcG _ D48 D64).
- pose proof Row as(Lay&_&_&_&_&_& (Index&_) &_).
destruct Index as(_&_&S0&_&S40&_&S56& (Tree&Top&_) &_);rewrite B in S0,Tree.
exists(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[exact(Slot _ _ _ S56)|]]].
intros _;split;[|exact Top].
unfold YqH,Yly,YfQ in*;rewrite Mem,Dom;exact Tree.
Qed.
Definition YkcI:N:=Eval vm_compute in YkcE Yyz key_rows.
Lemma YkcJ:YkcE Yyz key_rows=YkcI/\dead_cost checkbody<=YkcI/\Yyz<=rows_cap/\key_rows<=rows_cap.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma YkcK {F}(s:state 64 F):mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YSf s tab(YCv 24) /\exists h,Ykbv s h tab) ->Ybr s checkbody YkcI.
Proof.
intros M(tab&Name& (pos&Slot&Le) &h&ns&ord&pos' & (_&Cp) & (_&Cn) & (_&Co) &Each);rewrite YkMW in Le.
destruct(YhsS F s[strlit "block_gas_limit"])as(vs&L&En).
destruct vs as[|g[|? ?]];try discriminate L.
refine(goes_work F Ykc8 100 checkbody s _ YkcI(Ykc9 F)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
destruct YkcJ as(Val&_&Cap&CapK).
assert(At:forall a x,memory s a=panSem.Word x ->Ygw w a=x)by(intros a x Eq;unfold Ygw;rewrite<-Wm,Eq;reflexivity).
refine(YkcF Yyz key_rows g w _ Cap CapK _ _ _).
- intros t G;right;rewrite<-Wg,Name in G;injection G as<-;rewrite(At _ _ Slot);exact Le.
- intros t G o Lt D0 D8;rewrite<-Wg,Name in G;injection G as<-;rewrite(At _ _ Cp)in Lt.
destruct(Each o Lt)as(i&v&Oi&Vi&Alt).
assert(Nv:Ykc0 w tab o=v).
{ unfold Ykc0;rewrite(At _ _ Cn),(At _ _ Co);change(ord+o*n2w 8)%w with(YfR ord o);rewrite(At _ _ Oi);exact(At _ _ Vi). }
rewrite Nv in*;destruct Alt as[Low|(r&q&C0&C8&Rr&Br&Rq&Bq)].
+exfalso;apply Qs5.Yhvs in D0;rewrite(proj1 WORD_ADD_0)in D0;unfold Qs5.YOp in D0;lia.
+split;[rewrite(At _ _ C0);exact(YkcH s h r w M(eq_sym Wm)Rr Br)|right].
destruct(Ykc4 s h q M Rq Bq)as(cn& (_&Cc) &Lc);rewrite(At _ _ C8),(At _ _ Cc);exact Lc.
- intros k K;rewrite<-Val;exact K.
Qed.
Theorem YkcL:phase_ok AccessCheck YkcI.
Proof.
destruct YkcJ as(Val&Dead&_).
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw(Yad _ _ YkMK YeF)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaS in Work;exact(N.le_trans _ _ _(YkMJ _ _ en j Z Work)Dead). }
destruct(YkaJ start en(proj1 M)At)as(e&site&caller&args&ls&rt&Block&Path0&Here&Enter&En);subst en.
change(clock caller-1<>0)in Live.
destruct check_shapes as(_&_&_&Mark).
destruct(YtP list_mark check_name block list_site e caller site args Mark Path0 Here)as(y&PathY&Ly).
pose proof(reached_trans _ _ _ _ _ _ Block(Yaa _ _ _ _(YAH _ _ _ _ _ PathY)))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Ly))as Ty.
destruct(Ykc5 y caller site args Ly Here)as(ll&lt&body&v&z&Eq0&Run&Gl&Mem&Dom&Bem).
pose proof(QdEk.YXb y _[]body ll lt listbody My Eq0 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry YkBA Eq0)as Rl.
destruct(Ykbp _ _ _ Run)as(bs&Gb);change(FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs))in Gb.
pose proof(QdFw.YkBy input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch y[]ll lt bs Rl Eq0 ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists y[]ll lt bs bo arr lg low Rl Eq0 ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
destruct(Ykc3 start y z v ll bs bo arr pl rows n cell low M(Yac _ _ _ D)Rl My Cat Ready Run)as(dir&Name& (pos& (Sd&Sc) &Le) &h&Rec).
refine(YkcK _ Me _ r t j E Good Work).
exists dir;split;[change(FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord dir));rewrite Gl;exact Name|].
split;[|exists h;apply(Ykby caller);[reflexivity|reflexivity|reflexivity|exact(Ykby z caller h dir Mem Dom Bem Rec)]].
exists pos;split;[|exact Le];split;[change(memaddrs caller(dir+n2w 24)%w);rewrite Dom;exact Sd|].
unfold Yl in*;change(memory caller(dir+n2w 24)%w=panSem.Word pos);rewrite Mem;exact Sc.
Qed.
End QdKI.
Module QSF.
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
Import QaR Qe9 Qaz QbZ QT QN QmX QdY Qfb Qpu QJB QHI Qik QJh Qga QcM Qxb QJ.
Import alist.
Import QiX.
Import Qrk Qfb QmX QnJ QdJv QdJu Qyk Qd4 Qau Qkz.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Fixpoint loose(p:prog 64):bool:=match p with|panLang.Break|panLang.Continue=>true|Dec _ _ _ q=>loose q|Seq a b|If _ a b=>loose a||loose b|DecCall _ _ _ _ q=>loose q|panLang.Call(Some(_,Some _))_ _|ShMemLoad _ _ _ _|ShMemStore _ _ _=>true|_=>false end.
Fixpoint settles(p:prog 64):bool:=match p with|panLang.Return _|Raise _ _=>true|Dec _ _ _ q|DecCall _ _ _ _ q=>settles q|Seq a b=>settles a||settles b|If _ a b=>settles a&&settles b|_=>false end.
Ltac crack E:=repeat lazymatch type of E with(match ?x with _=>_ end)=_=>destruct x eqn:? end.
Lemma YkcM {F} p:loose p=false ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->r<>Some panSem.Break/\r<>Some panSem.Continue.
Proof.
induction p;cbn[loose];intros L st t r E;try discriminate L.
all:try solve[split;intros ->;first[exact(while_not_break _ _ _ _ E)|exact(YasW _ _ _ _ E)]].
all:try(apply orb_false_iff in L as[L1 L2]).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:crack E;try solve[eauto];try solve[injection E as<- <-;first[split;discriminate|eauto]].
all:try discriminate L.
Qed.
Lemma YkcN {F} p:settles p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;cbn[settles];intros L st t E;try discriminate L.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try(apply andb_true_iff in L as[L1 L2]);try(apply orb_true_iff in L as[L|L]).
all:crack E;try discriminate E;try solve[eapply IHp;eauto];try solve[eapply IHp1;eauto];try solve[eapply IHp2;eauto];try solve[injection E as ->_;eapply IHp;eauto].
Qed.
Definition set_body:=Yh guestFn_htab_set.
Example set_shape:loose set_body=false/\settles set_body=true/\List.forallb(fun n=>Yka1 n<=?60718)[20;28;32;52;60]=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ynk:N:=60718.
Lemma YkcO {F}(s t:state 64 F)r:code s=Yi ->evaluate(set_body,s)=(r,t) ->alive r=true ->exists v,r=Some(panSem.Return v).
Proof.
intros Code E A;destruct set_shape as(L&St&_).
destruct(YkcM _ L _ _ _ E)as[Nb Nc];pose proof(YkcN _ St s t)as Nn.
apply(YcO9 s t r Code E);destruct r as[[]|];cbn in*;try exact I;try discriminate A;try contradiction;try congruence.
match type of A with Yd0 ?a ?b=true=>destruct(Ydr a b);[assumption|discriminate A]end.
Qed.
Theorem YkcP {F} C(s:state 64 F)hp r value:12<=C ->YGr s hp r ->has_heap s ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YcD C s set_body Ynk.
Proof.
intros Rate Rd Hp V o t k E Nt W A.
pose proof Rd as(M&_&_&_&Inst).
destruct(YkcO s t o(proj1 M)E A)as[v ->].
split;[|exact(proj2(YeB set_body s t _ ltac:(vm_compute;reflexivity)M Hp E eq_refl))].
pose proof(Yka6 s t hp r value v k C Rd V Rate E W)as Credit.
assert(Size:Yka1(Yau r)<=Ynk).
{ destruct set_shape as(_&_&Fees);cbn[List.forallb]in Fees;rewrite !andb_true_iff in Fees;destruct Fees as(F1&F2&F3&F4&F5&_);apply N.leb_le in F1,F2,F3,F4,F5.
assert(Width:Ylj(Yau r))by exact(proj1(proj2 Inst)).
destruct Width as[[->|[->|[->| ->]]]| ->];unfold Ynk;assumption. }
lia.
Qed.
End QSF.
Module QZR.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qxb QJ.
Import alist.
Import QiX.
Import Qrk Qkz.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Inductive fact:=Wd|NZ|K(c:word 64).
Definition key:=(mlstring*option N)%type.
Definition zenv:=list(key*fact).
Definition cost:=option N.
Definition kexp(k:key):exp 64:=match k with(x,None)=>Var Local x|(x,Some i)=>RField i(Var Local x)end.
Definition vfact(f:fact) (v:panSem.v 64):Prop:=match f with Wd=>exists w,v=ValWord w|NZ=>exists w,v=ValWord w/\w<>n2w 0|K c=>v=ValWord c end.
Definition holds {F} (l:zenv) (s:state 64 F):=forall k f v,List.In(k,f)l ->eval s(kexp k)=Some v ->vfact f v.
Definition ieqb(a b:option N):bool:=match a,b with None,None=>true|Some x,Some y=>x=?y|_,_=>false end.
Definition keqb(a b:key):bool:=andb(Yd0(fst a) (fst b)) (ieqb(snd a) (snd b)).
Definition weqb(a b:word 64):bool:=w2n a=?w2n b.
Lemma YkcQ a b:keqb a b=true ->a=b.
Proof.
destruct a as[x i],b as[y j];unfold keqb;cbn[fst snd];intro H;apply andb_true_iff in H as[A B].
destruct(Ydr x y)as[->|];[|discriminate A];destruct i,j;try discriminate B;[apply N.eqb_eq in B;subst|];reflexivity.
Qed.
Lemma YkcR a b:weqb a b=true ->a=b.
Proof. unfold weqb;intro H;apply N.eqb_eq in H;exact(proj1(w2n_11 _ _)H). Qed.
Lemma YkcS a b:weqb a b=false ->a<>b.
Proof. unfold weqb;intros H ->;rewrite N.eqb_refl in H;discriminate H. Qed.
Definition better(f g:fact):bool:=match f,g with _,Wd=>false|Wd,_=>true|NZ,K _=>true|_,_=>false end.
Fixpoint look(l:zenv)k:option fact:=match l with[]=>None|(a,f)::r=>if keqb a k then match look r k with Some g=>if better f g then Some g else Some f|None=>Some f end else look r k end.
Lemma YkcT l k f:look l k=Some f ->List.In(k,f)l.
Proof.
revert f;induction l as[|[a g]r IH];intros f Q;cbn[look]in Q;[discriminate Q|].
destruct(keqb a k)eqn:E;[|right;exact(IH _ Q)].
apply YkcQ in E;subst a;destruct(look r k)as[h|];[destruct(better g h)|];injection Q as<-;first[right;exact(IH _ eq_refl)|left;reflexivity].
Qed.
Definition keyof(e:exp 64):option key:=match e with Var Local x=>Some(x,None)|RField i(Var Local x)=>Some(x,Some i)|_=>None end.
Lemma YkcU e k:keyof e=Some k ->e=kexp k.
Proof. destruct e as[ |[]x| |i[ |[]x| | | | | | | | | | | | | |]| | | | | | | | | | | |];try discriminate;intros[= <-];reflexivity. Qed.
Definition ef(l:zenv) (e:exp 64):option fact:=match e with panLang.Const w=>Some(K w)|panLang.Load One _=>Some Wd|_=>match keyof e with Some k=>look l k|None=>None end end.
Definition killx x(l:zenv):zenv:=List.filter(fun a=>negb(Yd0(fst(fst a))x))l.
Definition YkcV(e:exp 64):option(bool*key*word 64):=match e with|Cmp asm.Equal a(panLang.Const c)=>option_map(fun k=>(true,k,c)) (keyof a) |Cmp asm.NotEqual a(panLang.Const c)=>option_map(fun k=>(false,k,c)) (keyof a)|_=>None end.
Definition rf e(b:bool) (l:zenv):zenv:=match YkcV e with Some(pos,k,c)=>if Bool.eqb pos b then(k,K c)::l else if weqb c(n2w 0)then(k,NZ)::l else l|None=>l end.
Definition gk e(l:zenv):option bool:=match YkcV e with Some(pos,k,c)=>match look l k with|Some(K d)=>Some(Bool.eqb pos(weqb d c))|Some NZ=>if weqb c(n2w 0)then Some(negb pos)else None|_=>None end|None=>None end.
Section Facts.
Context {F:Type}.
Implicit Types s t:state 64 F.
Lemma ef_ok l s e f v:holds l s ->ef l e=Some f ->eval s e=Some v ->vfact f v.
Proof.
intros H Q E;unfold ef in Q.
assert(Dflt:match keyof e with Some k=>look l k|None=>None end=Some f ->vfact f v).
{ destruct(keyof e)as[k|]eqn:Ke;[|discriminate];intro L;apply YkcU in Ke;subst e;exact(H k f v(YkcT _ _ _ L)E). }
destruct e;try exact(Dflt Q).
- injection Q as<-;cbn[eval]in E;injection E as<-;reflexivity.
- destruct s0;try exact(Dflt Q);injection Q as<-;cbn[eval]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;cbn[mem_load mem_load_f]in E;destruct(classical_dec _)in E;[|discriminate E].
destruct(memory s w)eqn:Mw;try discriminate E;injection E as<-;eexists;reflexivity.
Qed.
Lemma YkcW s t x i:FLOOKUP(locals s)x=FLOOKUP(locals t)x ->eval s(kexp(x,i))=eval t(kexp(x,i)).
Proof. intro E;destruct i;cbn[kexp eval];rewrite E;reflexivity. Qed.
Lemma YkcX l s t x:holds l s ->(forall y,y<>x ->FLOOKUP(locals t)y=FLOOKUP(locals s)y) ->holds(killx x l)t.
Proof.
intros H Q[y i]f v I E;unfold killx in I;apply List.filter_In in I as[I Ne];cbn[fst]in Ne.
destruct(Ydr y x)as[->|Dy];[discriminate Ne|].
rewrite(YkcW t s y i(Q y Dy))in E;exact(H _ _ _ I E).
Qed.
Lemma YkcY l s t:locals t=locals s ->holds l s ->holds l t.
Proof. intros Q H[y i]f v I E;rewrite(YkcW t s y i ltac:(rewrite Q;reflexivity))in E;exact(H _ _ _ I E). Qed.
Lemma holds_cons l s k f:holds l s ->(forall v,eval s(kexp k)=Some v ->vfact f v) ->holds((k,f)::l)s.
Proof. intros H Q k' f' v[[= <- <-]|I]E;[exact(Q v E)|exact(H _ _ _ I E)]. Qed.
Lemma YkcZ s e pos k c w:YkcV e=Some(pos,k,c) ->eval s e=Some(ValWord w) ->exists d,eval s(kexp k)=Some(ValWord d) /\(w<>n2w 0<->(if pos then d=c else d<>c)).
Proof.
intros Q E;destruct e as[ | | | | | | | | | | |op a b| | | |];try discriminate Q;cbn[YkcV]in Q.
destruct op;try discriminate Q;destruct b as[z| | | | | | | | | | | | | | |];try discriminate Q;destruct(keyof a)as[k0|]eqn:Ke;try discriminate Q;injection Q as<- <- <-;apply YkcU in Ke;subst a;cbn[eval]in E;destruct(eval s(kexp k0))as[[[d]| |]|];try discriminate E;exists d;(split;[reflexivity|]);injection E as<-;cbn[word_cmp]; (destruct(bool_decide(d=z))eqn:B;[apply bool_decide_spec in B|assert(d<>z)by(intro X;pose proof(proj2(bool_decide_spec(d=z))X);congruence)]);cbn[negb];split;intro X;try assumption;try congruence;try(intro Y;vm_compute in Y;discriminate Y);try(exfalso;apply X;reflexivity).
Qed.
Lemma rf_ok l s e w:holds l s ->eval s e=Some(ValWord w) ->holds(rf e(negb(bool_decide(w=n2w 0)))l)s.
Proof.
intros H E;unfold rf;destruct(YkcV e)as[[[pos k]c]|]eqn:G;[|exact H].
destruct(YkcZ s e pos k c w G E)as(d&D&T).
destruct(bool_decide(w=n2w 0))eqn:B;cbn[negb].
- apply bool_decide_spec in B;destruct pos;cbn[Bool.eqb].
+destruct(weqb c(n2w 0))eqn:Z;[|exact H];apply YkcR in Z;subst c;apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as<-;exists d;split;[reflexivity|intro X;apply(proj2 T X B)]].
+apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as<-;cbn[vfact];destruct(classic(d=c))as[->|N0];[reflexivity|destruct(proj2 T N0 B)]].
- assert(Nw:w<>n2w 0)by(intro X;pose proof(proj2(bool_decide_spec(w=n2w 0))X);congruence);destruct pos;cbn[Bool.eqb].
+apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as<-;cbn[vfact];rewrite(proj1 T Nw);reflexivity].
+destruct(weqb c(n2w 0))eqn:Z;[|exact H];apply YkcR in Z;subst c;apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as<-;exists d;split;[reflexivity|exact(proj1 T Nw)]].
Qed.
Lemma gk_ok l s e w b:holds l s ->eval s e=Some(ValWord w) ->gk e l=Some b ->negb(bool_decide(w=n2w 0))=b.
Proof.
intros H E Q;unfold gk in Q;destruct(YkcV e)as[[[pos k]c]|]eqn:G;[|discriminate Q].
destruct(YkcZ s e pos k c w G E)as(d&D&T);destruct(look l k)as[f|]eqn:L;[|discriminate Q].
pose proof(H k f _(YkcT _ _ _ L)D)as V.
assert(R:forall P:Prop,(w<>n2w 0<->P) ->(P ->negb(bool_decide(w=n2w 0))=true) /\(~P ->negb(bool_decide(w=n2w 0))=false)).
{ intros P I;split;intro X;destruct(bool_decide(w=n2w 0))eqn:B;try reflexivity;exfalso.
- apply bool_decide_spec in B;exact(proj2 I X B).
- apply X,(proj1 I);intro Y;pose proof(proj2(bool_decide_spec(w=n2w 0))Y);congruence. }
destruct f as[| |x];[discriminate Q| |].
- destruct(weqb c(n2w 0))eqn:Z;[|discriminate Q];injection Q as<-;apply YkcR in Z;subst c;destruct V as(y& [= <-] &Ny).
destruct pos;cbn[negb];[apply(proj2(R _ T));exact Ny|apply(proj1(R _ T));exact Ny].
- injection Q as<-;cbn[vfact]in V;injection V as ->;destruct(weqb x c)eqn:Z.
+apply YkcR in Z;subst x;destruct pos;cbn[Bool.eqb];[apply(proj1(R _ T));reflexivity|apply(proj2(R _ T));intro X;apply X;reflexivity].
+apply YkcS in Z;destruct pos;cbn[Bool.eqb];[apply(proj2(R _ T));exact Z|apply(proj1(R _ T));exact Z].
Qed.
  Definition through(d:exp 64):option key:=match d with Op asm.Add[a;panLang.Const c]=>if w2n c<?2701131776 then keyof a else None|_=>None end.
Definition stored(l:zenv)d e:zenv:=match through d,ef l e with Some k,Some _=>(k,NZ)::l|_,_=>l end.
Lemma Ykca l s t d e:mapped s ->holds l s ->evaluate(panLang.Store d e,s)=(None,t) ->locals t=locals s/\holds(stored l d e)t.
Proof.
intros M H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s d)as[[[a]| |]|]eqn:Ed;try discriminate E;destruct(eval s e)as[v|]eqn:Ee;[|discriminate E].
destruct(mem_stores a(flatten v) (memaddrs s) (memory s))as[m|]eqn:Ms;[|discriminate E];injection E as<-.
split;[reflexivity|].
apply(YkcY _ s);[reflexivity|].
unfold stored;destruct(through d)as[k|]eqn:Td;[|exact H];destruct(ef l e)as[f|]eqn:Fe;[|exact H].
apply holds_cons;[exact H|intros u U].
pose proof(ef_ok l s e f v H Fe Ee)as V.
assert(Wv:exists w,v=ValWord w)by(destruct f;[exact V|destruct V as(w& -> &_);eauto|cbn in V;eauto]);destruct Wv as(w& ->).
change(flatten(ValWord w))with[panSem.Word w]in Ms;cbn[mem_stores]in Ms;unfold mem_store in Ms.
destruct(classical_dec _)as[Dom|]in Ms;[|discriminate Ms].
rewrite(proj2 M)in Dom;pose proof(proj1(Qpu.YkLN a Dom))as Low.
destruct d as[ | | | | | | | | |op es| | | | | |];try discriminate Td;cbn[through]in Td;destruct op;try discriminate Td.
destruct es as[|a0[|[c| | | | | | | | | | | | | | |] [|]]];try discriminate Td.
destruct(N.ltb_spec(w2n c)2701131776)as[Sm|];[|discriminate Td];apply YkcU in Td;subst a0.
cbn[eval extra.OPT_MMAP]in Ed;rewrite U in Ed.
destruct u as[[x]| |];try(cbn in Ed;discriminate Ed);cbn in Ed;injection Ed as<-;exists x;split;[reflexivity|intros ->].
rewrite ?WORD_ADD_0 in Low;cbn in Low;lia.
Qed.
End Facts.
End QZR.
Module Q0C.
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
Import QaR Qe9 Qaz QbZ Qap QT QN QdY QhR Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qxb QJ.
Import alist.
Import QiX.
Import Qrk Qkz.
Import QZR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition addc(c:cost)n:cost:=option_map(fun x=>x+n)c.
Definition addo(c d:cost):cost:=match c,d with Some x,Some y=>Some(x+y)|_,_=>None end.
Definition within(c:cost)B:bool:=match c with Some x=>x<=?B|None=>false end.
Definition spec:=(cost*cost)%type.
Definition zeroish(v:panSem.v 64):Prop:=v=ValWord(n2w 0) \/v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Definition nzw(l:zenv)e:bool:=match ef l e with Some NZ=>true|Some(K c)=>negb(weqb c(n2w 0))|_=>false end.
Definition rnz(l:zenv)e:bool:=match e with panLang.RStruct[a;b]=>orb(nzw l a) (nzw l b)|panLang.RStruct _=>false|_=>nzw l e end.
Definition posts(sp:spec)sh x(l:zenv) (c:cost):list(zenv*cost):=let l':=killx x l in let f:=addo c(fst sp)in match snd sp with None=>[(l',f)]|Some z=>match sh with|One=>[(((x,None),K(n2w 0))::l',addc c z);(((x,None),NZ)::l',f)] |Comb[One;One]=>[(((x,Some 0),K(n2w 0))::((x,Some 1),K(n2w 0))::l',addc c z);(((x,Some 0),NZ)::l',f);(((x,Some 1),NZ)::l',f)] |_=>[(l',f)]end end.
Fixpoint every {A B} (g:A ->option(list B)) (xs:list A):option(list B):=match xs with[]=>Some[]|a::r=>match g a,every g r with Some x,Some y=>Some(List.app x y)|_,_=>None end end.
Definition infact(l:zenv) (a:key*fact):bool:=match look l(fst a),snd a with|Some NZ,NZ=>true|Some(K c),NZ=>negb(weqb c(n2w 0))|Some(K c),K d=>weqb c d|_,_=>false end.
Definition inJ(J:list zenv)l:bool:=List.existsb(fun j=>List.forallb(infact l)j)J.
Section Walk.
Variable G:mlstring ->spec.
Variable J:list zenv.
Variable B:N.
Section Loop.
Variable W:zenv ->cost ->option(list(zenv*cost)).
Variable e:exp 64.
Variable st:N.
Definition jexits:list(zenv*cost):=List.map(fun j=>(rf e false j,None)) (List.filter(fun j=>match gk e j with Some true=>false|_=>true end)J).
Definition stable:bool:=List.forallb(fun j=>match gk e j with Some false=>true|_=>match W(rf e true j)None with Some ps=>List.forallb(fun b=>inJ J(fst b))ps|None=>false end end)J.
Fixpoint unroll(u:nat) (l:zenv) (c:cost):option(list(zenv*cost)):=match u with O=>None|S u=>let c1:=addc c st in let stop:=(rf e false l,c1)in match gk e l with Some false=>Some[stop]|g=>match W(rf e true l)c1 with None=>None|Some ps=>option_map(fun xs=>match g with None=>stop::xs|_=>xs end) (every(fun b=>if inJ J(fst b)then Some jexits else unroll u(fst b) (snd b))ps)end end end.
End Loop.
Fixpoint zw fuel(l:zenv) (c:cost) (p:prog 64):option(list(zenv*cost)):=match fuel with O=>None|S fuel=>let c1:=addc c(YE p)in match p with|panLang.Skip=>Some[(l,c1)] |Dec x _ e q=>let l':=killx x l in option_map(List.map(fun a=>(killx x(fst a),snd a))) (zw fuel(match ef l e with Some f=>((x,None),f)::l'|None=>l' end)c1 q) |Assign Local x e=>let l':=killx x l in Some[(match ef l e with Some f=>((x,None),f)::l'|None=>l' end,c1)] |Assign Global _ _=>Some[(l,c1)] |panLang.Store d e=>Some[(stored l d e,c1)] |Seq a b=>match zw fuel l c1 a with None=>None|Some ps=>every(fun x=>zw fuel(fst x) (snd x)b)ps end|If e a b=>match gk e l with Some true=>zw fuel(rf e true l)c1 a|Some false=>zw fuel(rf e false l)c1 b|None=>match zw fuel(rf e true l)c1 a,zw fuel(rf e false l)c1 b with Some x,Some y=>Some(List.app x y)|_,_=>None end end|While e q=>let W:=fun l c=>zw fuel l c q in if stable W e then unroll W e(YE p)5 l c else None|panLang.Raise _ _=>Some[] |panLang.Return e=>if orb(rnz l e) (within c1 B)then Some[]else None|DecCall x sh f _ q=>match every(fun a=>zw fuel(fst a) (snd a)q) (posts(G f)sh x l c1)with Some ps=>Some(List.map(fun a=>(killx x(fst a),snd a))ps)|None=>None end|panLang.Call(Some(None,None))f _=>Some[(l,addo c1(fst(G f)))] |panLang.Call(Some(Some(Local,x),h))f _=>match FLOOKUP Yi f with None=>None|Some(_,(_,rt))=>match h with None=>Some(posts(G f)rt x l c1)|Some(_,(y,hd))=>match zw fuel(killx y l) (addo c1(fst(G f)))hd with None=>None|Some ps=>Some(List.app(posts(G f)rt x l c1)ps)end end end|_=>None end end.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition spec_ok f(sp:spec):Prop:=forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->forall(vs:list(panSem.v 64))s r t k,mapped s ->locals s=FEMPTY|++ZIP(List.map fst ps,vs) ->List.Forall2(fun p v=>snd p=shape_of v)ps vs ->evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YE body s=Some k -> (forall n,fst sp=Some n ->k<=n) /\(forall z v,snd sp=Some z ->r=Some(panSem.Return v) ->zeroish v ->k<=z).
Hypothesis Gs:forall f,spec_ok f(G f).
Definition le_cost(c:cost)k(d:cost):Prop:=match d with None=>True|Some m=>exists x,c=Some x/\x+k<=m end.
Definition concl(c:cost)out r t k:Prop:=match r with|None=>exists a,List.In a out/\holds(fst a)t/\le_cost c k(snd a) |Some(panSem.Return v)=>zeroish v ->exists x,c=Some x/\x+k<=B|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Lemma le_cost_add c n k d:le_cost(addc c n)k d ->le_cost c(n+k)d.
Proof. destruct d as[m|];[|trivial];intros(x&Q&L);destruct c as[y|];[|discriminate Q];injection Q as<-;exists y;split;[reflexivity|lia]. Qed.
Lemma le_cost_base c n:le_cost c n(addc c n).
Proof. destruct c as[x|];[exists x;split;[reflexivity|lia]|exact I]. Qed.
Lemma le_cost_trans c a b d e0:le_cost c a d ->le_cost d b e0 ->le_cost c(a+b)e0.
Proof. destruct e0 as[m|];[|trivial];intros P(x& -> &L);destruct P as(y& -> &L2);exists y;split;[reflexivity|lia]. Qed.
Lemma concl_add c n out r t k:concl(addc c n)out r t k ->concl c out r t(n+k).
Proof.
destruct r as[[]|];cbn[concl];try trivial.
- intros H Z;destruct(H Z)as(x&Q&L);destruct c as[y|];[|discriminate Q];injection Q as<-;exists y;split;[reflexivity|lia].
- intros(a&I0&H&L);exists a;split;[exact I0|split;[exact H|exact(le_cost_add _ _ _ _ L)]].
Qed.
Lemma concl_after c d a b out r t:le_cost c a d ->concl d out r t b ->concl c out r t(a+b).
Proof.
intro L;destruct r as[[]|];cbn[concl];try trivial.
- intros H Z;destruct(H Z)as(x& -> &L2);destruct L as(y& -> &L3);exists y;split;[reflexivity|lia].
- intros(x&I0&H&L2);exists x;split;[exact I0|split;[exact H|exact(le_cost_trans _ _ _ _ _ L L2)]].
Qed.
Lemma concl_sub c out out' r t k:(forall a,List.In a out ->List.In a out') ->concl c out r t k ->concl c out' r t k.
Proof. intro I0;destruct r as[[]|];cbn[concl];try trivial;intros(a&Ia&H);exists a;split;[exact(I0 a Ia)|exact H]. Qed.
Lemma every_in {A C} (g:A ->option(list C))xs out:every g xs=Some out ->forall a,List.In a xs ->exists o,g a=Some o/\forall b,List.In b o ->List.In b out.
Proof.
revert out;induction xs as[|x r IH];intros out Q a Ia;[destruct Ia|cbn[every]in Q].
destruct(g x)as[y|]eqn:Gx;[|discriminate Q];destruct(every g r)as[z|];[|discriminate Q];injection Q as<-.
destruct Ia as[->|Ia];[exists y;split;[exact Gx|intros b I0;apply List.in_or_app;left;exact I0]|].
destruct(IH z eq_refl a Ia)as(o&Go&S0);exists o;split;[exact Go|intros b I0;apply List.in_or_app;right;exact(S0 b I0)].
Qed.
Lemma nzw_ok l s e v:holds l s ->nzw l e=true ->eval s e=Some v ->v<>ValWord(n2w 0).
Proof.
intros H Q E;unfold nzw in Q;destruct(ef l e)as[f|]eqn:Fe;[|discriminate Q];pose proof(ef_ok l s e f v H Fe E)as V;destruct f;[discriminate Q| |].
- destruct V as(w& -> &N0);intros[=X];exact(N0 X).
- cbn in V;subst v;intros[=X];subst c;unfold weqb in Q;rewrite N.eqb_refl in Q;discriminate Q.
Qed.
Lemma rnz_ok l s e v:holds l s ->rnz l e=true ->eval s e=Some v ->~zeroish v.
Proof.
intros H Q E.
assert(One0:nzw l e=true ->(forall vs,v<>panSem.RStruct vs) ->~zeroish v)by(intros N0 S0[Z|Z];[exact(nzw_ok l s e v H N0 E Z)|exact(S0 _ Z)]).
assert(Wd0:nzw l e=true ->forall vs,v<>panSem.RStruct vs).
{ intros N0 vs ->;unfold nzw in N0;destruct(ef l e)as[f|]eqn:Fe;[|discriminate N0];pose proof(ef_ok l s e f _ H Fe E)as V;destruct f;[discriminate N0|destruct V as(w&X&_);discriminate X|discriminate V]. }
destruct e;try exact(One0 Q(Wd0 Q)).
destruct l0 as[|a[|b[|]]];try discriminate Q;cbn[rnz]in Q.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[x|]eqn:Ea;[|discriminate E];destruct(eval s b)as[y|]eqn:Eb;[|discriminate E];injection E as<-.
intros[Z|Z];[discriminate Z|injection Z as -> ->];apply orb_true_iff in Q as[Q|Q];[exact(nzw_ok l s a _ H Q Ea eq_refl)|exact(nzw_ok l s b _ H Q Eb eq_refl)].
Qed.
Lemma inJ_ok l s:holds l s ->inJ J l=true ->exists j,List.In j J/\holds j s.
Proof.
intros H Q;apply List.existsb_exists in Q as(j&Ij&Q);exists j;split;[exact Ij|].
intros k f v Ik E;pose proof(proj1(List.forallb_forall _ _)Q _ Ik)as Q0;unfold infact in Q0;cbn[fst snd]in Q0.
destruct(look l k)as[g|]eqn:L;[|discriminate Q0];pose proof(H _ _ _(YkcT _ _ _ L)E)as V;destruct g,f;try discriminate Q0.
- exact V.
- cbn in V;subst v;eexists;split;[reflexivity|];intro X;subst;unfold weqb in Q0;rewrite N.eqb_refl in Q0;discriminate Q0.
- apply YkcR in Q0;subst;exact V.
Qed.
  Lemma posts_ok f sh x l c s t v k:holds l s ->shape_of v=sh ->(forall y,y<>x ->FLOOKUP(locals t)y=FLOOKUP(locals s)y) ->FLOOKUP(locals t)x=Some v -> (forall n,fst(G f)=Some n ->k<=n) ->(forall z,snd(G f)=Some z ->zeroish v ->k<=z) ->exists a,List.In a(posts(G f)sh x l c) /\holds(fst a)t/\le_cost c k(snd a).
Proof.
intros H Sh Oth X Fl Ze.
pose proof(YkcX l s t x H Oth)as H'.
assert(Lf:le_cost c k(addo c(fst(G f))))by(destruct c as[y|];[|exact I];destruct(fst(G f))as[n|];[|exact I];exists y;split;[reflexivity|specialize(Fl n eq_refl);lia]).
assert(Lz:forall z,snd(G f)=Some z ->zeroish v ->le_cost c k(addc c z))by(intros z Q Z;destruct c as[y|];[|exact I];exists y;split;[reflexivity|specialize(Ze z Q Z);lia]).
assert(Plain:exists a,List.In a[(killx x l,addo c(fst(G f)))] /\holds(fst a)t/\le_cost c k(snd a))by(eexists;split;[left;reflexivity|split;[exact H'|exact Lf]]).
unfold posts;destruct(snd(G f))as[z|]eqn:Sz;[|exact Plain].
destruct sh as[|shs|nm];[| |exact Plain].
- destruct v as[[w]| |];try discriminate Sh;destruct(classic(w=n2w 0))as[->|Nw].
+eexists;split;[left;reflexivity|split;[|exact(Lz z eq_refl(or_introl eq_refl))]].
apply holds_cons;[exact H'|intros u U;cbn[kexp eval]in U;rewrite X in U;injection U as<-;reflexivity].
+eexists;split;[right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn[kexp eval]in U;rewrite X in U;injection U as<-;exists w;split;[reflexivity|exact Nw]].
- destruct shs as[|[| |] [|[| |] [|]]];try exact Plain.
destruct v as[|vs|];try discriminate Sh;destruct vs as[|v1[|v2[|]]];try discriminate Sh;injection Sh as S1 S2.
destruct v1 as[[a]| |];try discriminate S1;destruct v2 as[[b]| |];try discriminate S2.
destruct(classic(a=n2w 0))as[->|Na];[destruct(classic(b=n2w 0))as[->|Nb]|].
+eexists;split;[left;reflexivity|split;[|exact(Lz z eq_refl(or_intror eq_refl))]].
apply holds_cons;[apply holds_cons;[exact H'|]|];intros u U;cbn[kexp eval]in U;rewrite X in U;cbn in U;injection U as<-;reflexivity.
+eexists;split;[right;right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn[kexp eval]in U;rewrite X in U;cbn in U;injection U as<-;exists b;split;[reflexivity|exact Nb]].
+eexists;split;[right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn[kexp eval]in U;rewrite X in U;cbn in U;injection U as<-;exists a;split;[reflexivity|exact Na]].
Qed.
End Sound.
End Walk.
End Q0C.
Module QEP.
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
Import QT QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4.
Import QJ Qe9 Qhz QaR Qpu.
Import Classical.
Import QcM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Fixpoint alike(fuel:nat)(x y:exp 64):bool:=match fuel with O=>false|S fuel=>match x,y with|Var Local v,Var Local w=>bool_decide(v=w) ||(bool_decide(v=strlit "a") &&bool_decide(w=strlit "b")) |panLang.Const v,panLang.Const w=>w2n v=?w2n w|panLang.Load One e,panLang.Load One f=>alike fuel e f|LoadByte e,LoadByte f=>alike fuel e f|Op asm.Add l,Op asm.Add m=>forallb(fun p=>alike fuel(fst p)(snd p))(List.combine l m) &&Nat.eqb(List.length l)(List.length m) |_,_=>false end end.
Definition Ykcb(k:varname):bool:=negb(bool_decide(k=strlit "a")) &&negb(bool_decide(k=strlit "b")).
Definition unequal(e:exp 64):bool:=match e with Cmp NotEqual x y=>alike 9 x y|_=>false end.
Fixpoint sane(p:prog 64):bool:=match p with|Dec k _ _ q=>Ykcb k&&sane q|Seq p q=>sane p&&sane q|If e p q=>sane q&&(unequal e||sane p) |While _ q=>sane q|Assign Local k _=>Ykcb k|panLang.Return(panLang.Const w)=>w2n w=?1|panLang.Skip=>true|_=>false end.
Example memeq_sane:sane(Yh guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
Section Self.
Context {F:Type}.
Definition pointers(s:state 64 F)(v:word 64):=FLOOKUP(locals s)(strlit "a")=Some(ValWord v) /\FLOOKUP(locals s)(strlit "b")=Some(ValWord v).
Lemma Ykcc(s:state 64 F)fuel:(forall x y,alike fuel x y=true ->eval s x=eval s y) ->forall l m,forallb(fun p=>alike fuel(fst p)(snd p))(List.combine l m)=true ->List.length l=List.length m ->extra.OPT_MMAP(eval s)l=extra.OPT_MMAP(eval s)m.
Proof.
intros IH;induction l as[|x l Il];intros[|y m]H L;try discriminate L;[reflexivity|].
cbn[List.combine forallb fst snd]in H;apply andb_true_iff in H as(H1&H2);cbn[extra.OPT_MMAP];rewrite(IH _ _ H1),(Il m H2)by(now injection L);reflexivity.
Qed.
Lemma Ykcd(s:state 64 F)v:pointers s v ->forall fuel x y,alike fuel x y=true ->eval s x=eval s y.
Proof.
intros(A&B);induction fuel as[|fuel IH];intros x y H;[discriminate H|cbn[alike]in H].
destruct x;try discriminate H;destruct y;repeat match type of H with context[match ?z with _=>_ end]=>is_var z;destruct z;try discriminate H end;try discriminate H.
- apply N.eqb_eq,w2n_11 in H as ->;reflexivity.
- apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H as ->;reflexivity|apply andb_true_iff in H as(H1&H2)].
apply bool_decide_spec in H1;apply bool_decide_spec in H2;subst;cbn[eval];congruence.
- cbn[eval];rewrite(IH _ _ H);reflexivity.
- cbn[eval];rewrite(IH _ _ H);reflexivity.
- apply andb_true_iff in H as(H&L);apply Nat.eqb_eq in L.
cbn[eval];rewrite(Ykcc s fuel IH _ _ H L);reflexivity.
Qed.
Lemma Ykce(s:state 64 F)v e w:pointers s v ->unequal e=true ->eval s e=Some(ValWord w) ->w=n2w 0.
Proof.
intros P U E;destruct e;try discriminate U;match goal with c:cmp|-_=>destruct c end;try discriminate U;unfold unequal in U.
cbn[eval]in E;rewrite(Ykcd s v P 9%nat _ _ U)in E.
match type of E with context[eval s ?y]=>destruct(eval s y)as[[[z]| |]|];try discriminate E end.
cbn[word_cmp]in E;rewrite(proj2(bool_decide_spec(z=z))eq_refl)in E;cbn in E;now injection E.
Qed.
Definition answered(v:word 64)(r:option(panSem.result 64))(t:state 64 F):Prop:=match r with|None|Some panSem.Continue|Some panSem.Break=>pointers t v|Some(panSem.Return w)=>w=ValWord(n2w 1)|_=>True end.
Lemma Ykcf(k n:varname):negb(bool_decide(k=n))=true ->k<>n.
Proof. intros H ->;rewrite(proj2(bool_decide_spec(n=n))eq_refl)in H;discriminate H. Qed.
Lemma kept_lookup k(l:fmap varname(panSem.v 64))o n:Ykcb k=true ->n=strlit "a" \/n=strlit "b" ->FLOOKUP(res_var l(k,o))n=FLOOKUP l n.
Proof.
intros K N0;unfold Ykcb in K;apply andb_true_iff in K as(K1&K2);apply Ykcf in K1;apply Ykcf in K2.
destruct o as[o|];cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E|_];try reflexivity;destruct N0;congruence.
Qed.
Theorem Ykcg:forall c p(s t:state 64 F)r v,clock s<=c ->sane p=true ->pointers s v ->evaluate(p,s)=(r,t) ->answered v r t.
Proof.
induction c as[c IHc]using(well_founded_induction N.lt_wf_0).
fix IH 1;intros p s t r v Ck Ok P E;rewrite evaluate_eqn in E;destruct p;try discriminate Ok;cbn[sane]in Ok;cbn[evaluate_body]in E.
all:try(match type of E with(None,_)=_=>injection E as<- <-;exact P end).
- apply andb_true_iff in Ok as(K&Ok);destruct(eval s e)as[w|];[|injection E as<- <-;exact I].
destruct(bool_decide _);[|injection E as<- <-;exact I].
match type of E with context[evaluate(p,?u)]=>destruct(evaluate(p,u))as[o z]eqn:B end.
injection E as<- <-;apply(IH p _ _ _ v)in B;[|exact Ck|exact Ok|].
+assert(Pz:pointers z v ->pointers(set_locals(res_var(locals z)(m,FLOOKUP(locals s)m))z)v).
{ intros(A1&A2);split;cbn[set_locals locals];rewrite kept_lookup by(auto);assumption. }
destruct o as[[]|];cbn[answered]in*;auto.
+destruct P as(A1&A2);unfold Ykcb in K;apply andb_true_iff in K as(K1&K2);apply Ykcf in K1;apply Ykcf in K2.
split;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- match goal with k:varkind|-_=>destruct k;[|discriminate Ok]end.
destruct(eval s e)as[w|];[|injection E as<- <-;exact I].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|exact I].
destruct P as(A1&A2);unfold Ykcb in Ok;apply andb_true_iff in Ok as(K1&K2);apply Ykcf in K1;apply Ykcf in K2.
split;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- apply andb_true_iff in Ok as(O1&O2);rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o z]eqn:B;pose proof(IH p1 _ _ _ v Ck O1 P B)as X.
destruct o as[o|];[injection E as<- <-;exact X|].
exact(IH p2 _ _ _ v(N.le_trans _ _ _(evaluate_clock _ _ _ _ B)Ck)O2 X E).
- apply andb_true_iff in Ok as(O2&O1);destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;exact I].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;[exact(IH p2 _ _ _ v Ck O2 P E)|].
apply orb_true_iff in O1 as[U|O1];[|exact(IH p1 _ _ _ v Ck O1 P E)].
rewrite(proj2(bool_decide_spec _)(Ykce s v e w P U G))in Z;discriminate Z.
- destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;exact I].
destruct(negb _);[|injection E as<- <-;exact P].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact I|apply N.eqb_neq in Z;rewrite fix_clock_evaluate in E].
destruct(evaluate(p,dec_clock s))as[o z]eqn:B.
assert(Cd1:clock(dec_clock s)<=c)by(change(clock s-1<=c);lia).
pose proof(IH p _ _ _ v Cd1 Ok P B)as X.
pose proof(evaluate_clock _ _ _ _ B)as T;change(clock z<=clock s-1)in T.
destruct o as[[]|];try solve[injection E as<- <-;exact X];refine(IHc(clock z)_(While e p)z t r v(N.le_refl _)Ok X E);lia.
- destruct e;try discriminate Ok;cbn[eval]in E;apply N.eqb_eq in Ok.
destruct(_<=?_)in E;injection E as<- <-;[|exact I].
cbn[answered];f_equal;f_equal;apply w2n_11;rewrite Ok;reflexivity.
Qed.
Theorem Ykch(s t:state 64 F)v w:pointers s v ->evaluate(Yh guestFn_memeq,s)=(Some(panSem.Return w),t) ->w=ValWord(n2w 1).
Proof. intros P E;exact(Ykcg _ _ s t _ v(N.le_refl _)memeq_sane P E). Qed.
End Self.
End QEP.
Module QDw.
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
Import QU QT QQ QN QbZ.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4.
Import QJ Qe9 Qhz QaR Qbw Qad Qax Qpu Qc6.
Import Classical.
Import QcM.
Open Scope N_scope.
Import Qad Qbw.
Local Opaque evaluate Yi guestAst.
  Definition YTU f p:=option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit f))=Some p.
Local Ltac decl:=vm_compute;reflexivity.
Lemma Ykci:YTU "ws_get_account_optional"(Yh guestFn_ws_get_account_optional). Proof. decl. Qed.
Lemma alloc_code:YTU "alloc"(Yh guestFn_alloc). Proof. decl. Qed.
Lemma Ykcj:YTU "memeq"(Yh guestFn_memeq). Proof. decl. Qed.
Lemma root_code:YTU "ws_storage_root_of"(Yh guestFn_ws_storage_root_of). Proof. decl. Qed.
Section Kept.
Context {F:Type}.
Lemma Yxs(s:state 64 F)f args body ls rt p:mapped s ->entry_call s(strlit f)args body ls rt ->YTU f p ->body=p.
Proof.
intros M(vs&_&L&_)D;unfold YTU in D;unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP Yi(strlit f))as[[ps[b r]]|];[|discriminate L].
destruct(_&&_)%bool in L;[|discriminate L];cbn in D;congruence.
Qed.
Lemma seq_return p q(s t:state 64 F)v:evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->evaluate(p,s)=(Some(panSem.Return v),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:B;[left;exact E|right;exists u;auto].
Qed.
Lemma guard_return g e(s t:state 64 F)v:evaluate(If g(panLang.Return e)(panLang.Skip),s)=(Some(panSem.Return v),t) ->eval s e=Some v/\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|discriminate E].
destruct(eval s e)as[x|];[|discriminate E];destruct(_<=?_)in E;[|discriminate E];injection E as<- <-;split;reflexivity.
Qed.
Lemma Ykck g e(s u:state 64 F):evaluate(If g(panLang.Return e)(panLang.Skip),s)=(None,u) ->u=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- apply bool_decide_spec in Z as ->;injection E as<-;split;reflexivity.
- destruct(eval s e);[destruct(_<=?_)in E|];discriminate E.
Qed.
Lemma alloc_room(s t:state 64 F)v:mapped s ->has_heap s ->Ya s(strlit "n")(n2w 56) ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return v),t) ->room t+56<=room s/\has_heap t.
Proof.
intros M(low&H)N0 E;destruct(YkVK low s H)as(hp& (hq&Hq&Lo&Hi) &R).
destruct(YdX s t(n2w 56)v(proj1 M)N0 E)as(p&P&Up&Top&_&_&G).
rewrite Hq in P;injection P as<-;pose proof(Up Hi)as Up'.
assert(P2:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yab hq(n2w 56))))by(rewrite G,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
rewrite(YvV s hq Hq Hi),(YvV t _ P2 Top);change(w2n(n2w 56:word 64))with 56 in Up'.
split;[lia|exists(w2n(Yab hq(n2w 56)));eexists;split;[exact P2|split;[apply N.le_refl|exact Top]]].
Qed.
Definition Ykcl:=match Yh guestFn_ws_get_account_optional with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Ykcm:=match Ykcl with Seq _ q=>q|_=>panLang.Skip end.
Definition Ykcn:=match Ykcm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Ykco(s t:state 64 F)v:mapped s ->has_heap s ->evaluate(Yh guestFn_ws_get_account_optional,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 1) \/room t+56<=room s.
Proof.
intros M H E.
match type of E with evaluate(?p,_)=_=>let q:=eval cbn in p in change p with q in E end.
destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y&En&B&Q&G).
assert(Fb:floor_ok body=true).
{ destruct En as(vs&_&L&_);unfold lookup_code in L;rewrite(proj1 M)in L.
assert(X:match FLOOKUP Yi(strlit "ws_account_leaf")with Some(_,(p,_))=>floor_ok p|None=>false end=true)by decl.
destruct(FLOOKUP Yi _)as[[ps[b r]]|];[|discriminate X];destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _ _;exact X. }
destruct(YeB body _ z _ Fb(M:mapped(set_locals ls(dec_clock s)))H B eq_refl)as(R1&H1).
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
change(room(set_locals ls(dec_clock s)))with(room s)in R1.
destruct(seq_return _ _ _ _ _ Q)as[Q1|(u&Q1&Q2)].
{ left;destruct(guard_return _ _ _ _ _ Q1)as(V&_);cbn[eval]in V;now injection V. }
right;destruct(Ykck _ _ _ _ Q1)as(-> &_).
match type of Q2 with evaluate(_,?u)=_=>assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact H1;change(room z)with(room u)in R1;revert Mu Hu R1 Q2;generalize u end.
intros u Mu Hu R1 Q2;destruct(bound_return _ _ _ _ _ _ _ _ Q2)as(b2&l2&r2&w&z2&y2&En2&B2&Q3&G2).
pose proof(Yxs _ _ _ _ _ _ _ Mu En2 alloc_code)as ->.
assert(Nw:Ya(set_locals l2(dec_clock u))(strlit "n")(n2w 56)).
{ destruct En2 as(vs&A&L&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-;rewrite(proj1 Mu)in L.
destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(m&X&Y&_);injection X as<-;exact Y. }
destruct(alloc_room _ z2 w(Mu:mapped(set_locals l2(dec_clock u)))Hu Nw B2)as(R2&H2);change(room(set_locals l2(dec_clock u)))with(room u)in R2.
assert(Mz2:mapped z2)by exact(YI _ _ _ _ B2 Mu).
assert(Ff:floor_ok Ykcn=true)by decl.
pose proof(proj1(YeB Ykcn _ y2 _ Ff(Mz2:mapped(set_var(strlit "a")w(set_locals(locals u)z2)))H2 Q3 eq_refl))as R3.
change(room(set_var(strlit "a")w(set_locals(locals u)z2)))with(room z2)in R3.
assert(room t=room y)by(unfold room;rewrite G;reflexivity);assert(room y=room y2)by(unfold room;rewrite G2;reflexivity);lia.
Qed.
Theorem root_keeps(s t:state 64 F)v:mapped s ->has_heap s ->evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->FLOOKUP(globals t)(strlit "empty_trie_root")=Some v \/room t+56<=room s.
Proof.
intros M H E.
match type of E with evaluate(?p,_)=_=>let q:=eval cbn in p in change p with q in E end.
destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y&En&B&Q&G).
pose proof(Yxs _ _ _ _ _ _ _ M En Ykci)as ->.
destruct(seq_return _ _ _ _ _ Q)as[Q1|(u&Q1&Q2)].
{ left;destruct(guard_return _ _ _ _ _ Q1)as(V&Gy);cbn[eval]in V;rewrite G,Gy;exact V. }
destruct(Ykck _ _ _ _ Q1)as(-> &Ne).
destruct(Ykco _ z rv(M:mapped(set_locals ls(dec_clock s)))H B)as[->|R].
{ exfalso;cbn[eval set_var set_locals locals]in Ne;rewrite FLOOKUP_UPDATE in Ne;destruct(decide _)as[_|X];[|exact(X eq_refl)].
cbn[word_cmp ValWord]in Ne;match type of Ne with context[bool_decide ?P]=>rewrite(proj2(bool_decide_spec P)eq_refl)in Ne end;cbn in Ne;injection Ne as X;vm_compute in X;discriminate X. }
right;change(room(set_locals ls(dec_clock s)))with(room s)in R.
rewrite evaluate_eqn in Q2;cbn[evaluate_body]in Q2;destruct(eval _ _)in Q2;[|discriminate Q2];destruct(_<=?_)in Q2;[|discriminate Q2];injection Q2 as _<-.
assert(room t=room z)by(unfold room;rewrite G;reflexivity);lia.
Qed.
End Kept.
End QDw.
Module QBk.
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
Import QU QT Qb4 QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo QiD QxN Qb4 Qll Qew QJ Qe9 Qhz QaR QmF Qpu Qc6.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
  Lemma work_more {F}(s:state 64 F)p a b:Ybr s p a ->a<=b ->Ybr s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YVh(count_word "sw") (YVh zero(1+((scan_cost(below(strlit "i") (var "cap"))Yte r1 L+c*2952790018)+tail_cost r3 r4 w e L))).
Definition heap_root_calc L c callee w:=bind(heap_quote c callee no_marks slot_row) (fun r=>bind(heap_quote c callee no_marks YkLa) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t))Yte) (fun r1=>bind(region_quote no_marks no_loops callee YCh) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YPE) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYY root start L.
Hypothesis Env:Yh1 root start callee.
Hypothesis Wit:YbY root start(Yh guestFn_mpt_from_witness)w.
Local Opaque slot_row Yte YCh account_row YkLa YkLd YPE scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YkLZ(YkLh r L).
Proof.
intros Row s R M.
destruct phrases as(_&_&_&_&_&_&_&_&_&_&E1&E2&E3).
rewrite E1 in R|-*;unfold YkLh;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab&pos&Tab&Slot&Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YKc _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+intros st y;exact(YXJ "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+intros st H;exact H.
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+exact M.
+apply YMp;[discriminate|apply YAF].
+exact(YAF _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YI _ _ _ _ Run M)(YkLg u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YkLa t ->paid C root start YVU(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_&_&_&_&_&_&_&_&E1&E2&_).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YkLZ(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+vm_compute;reflexivity.
+intros st v _ _;reflexivity.
+intros st _;reflexivity.
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YAF.
+vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start Yte r1 ->YbY root start YCh r3 ->YbY root start account_row r4 ->YbY root start YPE e ->YbY root start YGA(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(Ybr s YGA(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSx root start);[exact R|];intros v V R1.
pose proof(YKc _ _ _ _ _ Tab Slot V)as ->.
apply(YSx root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YMp;[discriminate|apply YAF]).
rewrite E2 in R2|-*.
apply YxV.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")Yte pos r1 L _ small _ _ _ Row1 _ M(YAF _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YXJ "cap" Yte pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold room;pose proof(Yb6v(globals s2));lia. }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YI _ _ _ _ Run M)as M3.
pose proof(YkLQ(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkLR;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YMp;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2j;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YCh YkLW pos r3 _ L); [exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(YXJ "cap" YCh pos st y(f_equal(fun x=>snd(fst(fst x)))St)) |intros st H;exact H|exact Row3|exact R5|exact M4|apply YAF|apply YMp;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSx root start);[exact R6|];intros av AV R7.
pose proof(YKc _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2j;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YPE apos r4 e L); [exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(YXJ "acap" account_row apos st y(f_equal snd St)) |intros st H;exact H|exact Row4|exact R8|exact M6|apply YAF|apply YMp;[discriminate|apply YAF]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
Local Opaque region_quote heap_quote YGA YVU mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:marked_regions(mark_at "pass" a)Yte=[(YVU,a)] /\ marked_regions(mark_at "cap" b)replay=[(YGA,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C callee w=Some n ->YbY root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>YMZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YVU(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start Yte r1).
{ refine(quote_marks C root start callee Env _ _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YMZ root start _ _ replay n Env _ Q);apply YRQ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QBk.
Module QdKJ.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qaz QbZ QaR.
Open Scope N_scope.
  Theorem Ykcp {F} charge g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall j,source_work charge body(dec_clock s)=Some j ->match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ charge(While g body)+j+m<=n|_=>j<=n+price end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +price+n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(YaC charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaS,J in W.
destruct res as[res|];[destruct res|];cbn[Yku]in W;try solve[injection W as<-;lia].
all:destruct next as(m&smaller&next&Paid);destruct(YaC charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;lia.
Qed.
End QdKJ.
Module QdKK.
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
Import QT QU QN Qbb QcW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qar QQ QgE.
Import alist.
Import QJ QU QcW Qgb QiN QmP Qp3 QQ Qap QnQ QaDX QaJz QaP.
Import extra.
Import QaKD QaDW Qap QPk QdK7 QdIr Qnj QbZ Qaz QaR QdKJ.
Definition spare {F}(s:state 64 F):N:=match FLOOKUP(globals s)(strlit "heap_ptr")with Some(Val(Word w))=>2952790016-w2n w|_=>0 end.
Definition Ykcq:N:=10000.
Definition Ykcr {F}(s:state 64 F)frames:=(4+Ykcq)*possible_pops frames+20*spare s.
Definition Ykcs:=4+YkbC+(4+Ykcq)*YcCS+20*2952790016.
Section Up.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Price:YbY root start YqZ YkbC.
Hypothesis Paid:forall(st u:state 64 F)hp fp sp next j,mapped st ->YaI st hp fp sp ->YbA hp fp sp ->evaluate(YqZ,st)=(None,u) ->source_work YE YqZ st=Some j ->YaI u next fp sp ->j+20*w2n hp<=Ykcq+20*w2n next.
Theorem Ykct(s t:state 64 F)fs limit r k:reached root start(While Yix YqZ)s ->mapped s ->YcDe s fs limit ->evaluate(While Yix YqZ,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While Yix YqZ)s=Some k ->k<=Ykcs.
Proof.
intros At M Start E NT W.
assert(Cap:possible_pops fs<=YcCS).
{ destruct Start as(hp&fp&sp&low&rv&P&O&Low&Ceiling&T&R&Stack&Layout).
pose proof(Ybil _ _ _ Stack)as Count;change(possible_pops fs<=1+(33806089704+39-low)/40)in Count.
change(possible_pops fs<=1+(33806089704+39-YcCQ)/40).
destruct O as(_&_&B&_).
assert(YcCQ<=low)by(change(2952790016<=w2n fp)in B;change(2701131768<=low);lia).
assert(D:(33806089704+39-low)/40<=(33806089704+39-YcCQ)/40)by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>reached root start(While Yix YqZ)st/\mapped st/\exists frames,YcDe st frames limit/\n=Ykcr st frames).
set(price:=YkbC).
assert(B:k<=YE(While Yix YqZ)+price+Ykcr s fs).
{ eapply(Ykcp YE Yix YqZ inv price); [|exact(conj At(conj M(ex_intro _ fs(conj Start eq_refl))))|exact E|exact NT|exact W].
intros st n v out u(As&Ms&frames&Ready& ->)G Nz Clock Run Good j J.
destruct Ready as(hp&fp&sp&low&rv&P&O&Low&Ceiling&Top&Result&Stack&Layout).
destruct frames as[|q tail].
- unfold Yix,YvE in G;cbn[eval]in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction.
- pose proof(Price(dec_clock st)out u j(reached_child _ _ _ _ _ _ As(while_body_run Yix YqZ st v G Nz ltac:(lia)))Ms Run Good J)as Last.
assert(Pos:0<possible_pops(q::tail))by(cbn[possible_pops];destruct(_<? _);lia).
destruct out as[exit|];[destruct exit|];try solve[unfold price;lia];try solve[exfalso;exact(Yb1j YqZ eq_refl F _ _ Run)].
pose proof(Ybig(dec_clock st)u Ms Run)as Dom.
change(Ya st Ybw q)in Top;change(YNL st "top"<33806089704)in Dom;unfold YNL in Dom;fold Ybw in Dom;rewrite(Yxd w2n _ _ _ Top)in Dom.
destruct(YcDd(dec_clock st)u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)as(next&val&Ptr&Ord&Next&Res&Rest&Layout').
pose proof(Paid(dec_clock st)u hp fp sp next j Ms P O Run J Ptr)as A.
assert(Pay:4+j+Ykcr u tail<=Ykcr st(q::tail)).
{ unfold Ykcr,spare;rewrite(proj1 P),(proj1 Ptr).
cbn[possible_pops];apply N.ltb_lt in Dom;match goal with|-context[N.ltb ?a ?b]=>change(N.ltb a b)with(N.ltb a 33806089704)end;rewrite Dom.
pose proof(proj1(proj2 O))as Hi;pose proof(proj1(proj2 Ord))as Hi'.
change(w2n hp<=2952790016)in Hi;change(w2n next<=2952790016)in Hi'.
unfold Ykcq in*;clear -Hi Hi' A. cbn[ValWord];lia. }
exists(Ykcr u tail);split;[lia|split;[|exact Pay]].
split;[exact(reached_child _ _ _ _ _ _ As(while_next_run Yix YqZ st v None u G Nz ltac:(lia)Run(or_introl eq_refl)))|].
split;[exact(YI _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q&_);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(YE(While Yix YqZ))with 4 in B;unfold price,Ykcr in B;unfold Ykcs.
assert(U:spare s<=2952790016)by(unfold spare;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x end;lia).
unfold Ykcq in*;lia.
Qed.
End Up.
End QdKK.
Module QdKL.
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
Import QaR Qe9 QU Qaz QbZ Qap QT QN QQ QdY QhR Qs5 QsA Qkk QcJH QcJJ Qpp.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
Import Qmc QaP.
Definition Ykcu(vs:list(panSem.v 64)):=match vs with| [_;panSem.Val(Word a);_;panSem.Val(Word b)]=>800+20*(w2n a+w2n b) |_=>0 end.
Theorem Ykcv F:spec_ok F(strlit "nibbles_concat") (priced Ykcu(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_nibbles_concat));[tables;[exact(YQf F)|exact(Y8j F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|p[|[[a]|?|? ?] [|q[|[[b]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
cbn[Ykcu]in Hx,Hr.
unfold guestFn_nibbles_concat;walk.
all:unfold after,YiN in*;first[apply Hx;lia|apply Hr;[lia|exact I]].
Qed.
Import QaDE Qar.
Open Scope fmap_scope.
Definition Ykcw:= [strlit "a";strlit "al";strlit "b";strlit "bl"].
Lemma Ykcx:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ykcy {F} (s t:state 64 F)hp fp sp(p a q b:word 64)v k:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->locals s=FEMPTY|++ZIP(Ykcw,[ValWord p;ValWord a;ValWord q;ValWord b]) ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->source_work YE(Yh guestFn_nibbles_concat)s=Some k ->exists next,YaI t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ k+20*w2n hp<=800+20*w2n next.
Proof.
intros M P O L E W.
assert(A:Ya s(strlit "al")a)by(unfold Ya;rewrite L;reflexivity).
assert(B:Ya s(strlit "bl")b)by(unfold Ya;rewrite L;reflexivity).
destruct(Ybhs _ _ _ _ _ M A B E)as[U V].
change(w2n a<=33806089704+31)in U;change(w2n b<=33806089704+31)in V.
destruct(Yb96 s t hp fp sp(w2n a) (w2n b)v(proj1 M)P O ltac:(rewrite n2w_w2n;exact A)ltac:(rewrite n2w_w2n;exact B)ltac:(change(w2n a+w2n b+32<18446744073709551616);lia)E)as(_&T&Ot&Grow&_).
set(n:=800+20*(w2n a+w2n b)).
pose proof(Ykcv F _ _ _ Ykcx s {|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}
[ValWord p;ValWord a;ValWord q;ValWord b] (fun j=>j<=n) (fun _ _ j=>j<=n)M ltac:(split;[reflexivity|intros;reflexivity])L eq_refl ltac:(split;[intros j H;exact H|intros x y j H _;exact H])_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(w&_&K). unfold n in K. eexists;split;[exact T|split;[exact Ot|lia]].
Qed.
End QdKL.
Module QdKM.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QsA Qkk QcJH QcJJ Qpp.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
Import QaP QdKL Qar QhT.
Open Scope fmap_scope.
Definition Ykcz(w:world)hp fp sp:=wg w(strlit "heap_ptr")=Some(ValWord hp) /\ wg w(strlit "frame_mem_ptr")=Some(ValWord fp) /\ wg w(strlit "scratch_ptr")=Some(ValWord sp) /\YbA hp fp sp.
Definition Ykd0(base:N):spec:=fun _ w kx kr=> (forall k,kx k) /\exists hp fp sp,Ykcz w hp fp sp/\ forall v w' k next,Ykcz w' next fp sp ->k+20*w2n hp<=base+20*w2n next ->kr v w' k.
Definition view {F}(s:state 64 F):world:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}.
Lemma Ykd1 {F}(s:state 64 F):YN8 s(view s).
Proof. split;[reflexivity|intros;reflexivity]. Qed.
Lemma Ykd2 {F}(s:state 64 F)w hp fp sp:YN8 s w -> (Ykcz w hp fp sp<->YaI s hp fp sp/\YbA hp fp sp).
Proof. intros[_ G];unfold Ykcz,YaI;rewrite !G;tauto. Qed.
Theorem Ykd3 F:spec_ok F(strlit "nibbles_concat") (Ykd0 800).
Proof.
intros ps p sh D s w vs kx kr M H L Sh[X[hp[fp[sp[A R]]]]]r t k E Nt W.
destruct r as[r|];[destruct r|];try apply X.
rewrite Ykcx in D;injection D as<- <- <-.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
apply(Ykd2 s _ _ _ _ H)in A as[P O].
destruct(Ykcy s t hp fp sp a b c d _ k M P O L E W)as[next[T[Ot[_ Pay]]]].
exists(view t);split;[apply Ykd1|].
eapply R;[apply(Ykd2 t _ _ _ _(Ykd1 t));split;[exact T|exact Ot]|exact Pay].
Qed.
Lemma Ykd4:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. found. Qed.
Theorem alloc_paid F:spec_ok F(strlit "alloc") (Ykd0 100).
Proof.
intros ps p sh D s w vs kx kr M H L Sh[X[hp[fp[sp[A R]]]]]r t k E Nt W.
destruct r as[r|];[destruct r|];try apply X.
pose proof(YQf F _ _ _ D s w vs(fun n=>n<=100) (fun _ _ n=>n<=100)M H L Sh ltac:(split;[auto|intros;assumption])_ _ _ E Nt W)as[_w[_ K]].
rewrite Ykd4 in D;injection D as<- <- <-.
destruct vs as[|[[a]|?|? ?] [|? ?]];try discriminate Sh.
apply(Ykd2 s _ _ _ _ H)in A as[P O].
assert(Look:lookup_code Yi(strlit "alloc") [ValWord a]=Some(Yh guestFn_alloc,(locals s,One))).
{ unfold lookup_code;rewrite Ykd4,L. destruct(bool_decide _)eqn:T;[reflexivity|]. exfalso;match type of T with bool_decide ?B=false=>assert(B)as Y by(constructor;[reflexivity|constructor]);apply(proj2(bool_decide_spec _))in Y;congruence end. }
assert(Same:set_locals(locals s)s=s)by(destruct s;reflexivity). rewrite<-Same in E.
destruct(YAC a _ _ _ s t hp fp sp _(proj1 M)P O Look E)as[_[Grow[T[Ot _]]]].
exists(view t);split;[apply Ykd1|].
eapply R;[apply(Ykd2 t _ _ _ _(Ykd1 t));split;[exact T|exact Ot]|lia].
Qed.
Ltac pay_step X R kr:=first[apply X|match goal with|L:Ykcz ?w ?h ?f ?s|- Ykd0 _ _ ?w _ _=>split;[intro;apply X|exists h,f,s;split;[exact L|intros ? ? ? ? ? ?;cbv beta]] |L:Ykcz ?w ?h ?f ?s|- kr _ _ _=>eapply R;[exact L|unfold after in*;lia]end|progress walk].
Theorem leaf_paid F:spec_ok F(strlit "node_new_leaf") (Ykd0 200).
Proof.
eapply(body_ok F[(strlit "alloc",_)]24 _ _ _(Yh guestFn_node_new_leaf));[tables;exact(alloc_paid F)|found|reflexivity|].
intros vs w kx kr Sh[X[hp[fp[sp[A R]]]]].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_node_new_leaf;repeat(pay_step X R kr).
Qed.
Theorem Ykd5 F:spec_ok F(strlit "node_new_ext") (Ykd0 200).
Proof.
eapply(body_ok F[(strlit "alloc",_)]24 _ _ _(Yh guestFn_node_new_ext));[tables;exact(alloc_paid F)|found|reflexivity|].
intros vs w kx kr Sh[X[hp[fp[sp[A R]]]]].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_node_new_ext;repeat(pay_step X R kr).
Qed.
Definition fails:spec:=fun _ _ kx _=>forall k,kx k.
Theorem Ykd6 F:spec_ok F(strlit "mpt_fail")fails.
Proof.
eapply(body_ok F[]5 _ _ _(Yh guestFn_mpt_fail));[apply specs_nil|found|reflexivity|].
intros vs w kx kr Sh X. destruct vs as[|[[a]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_mpt_fail;walk;apply X.
Qed.
Definition Ykd7:specs:=[(strlit "mpt_fail",fails);(strlit "node_new_leaf",Ykd0 200); (strlit "node_new_ext",Ykd0 200);(strlit "alloc",Ykd0 100);(strlit "nibbles_concat",Ykd0 800)].
Lemma Ykd8 F:@QdY.specs_ok F Ykd7.
Proof. unfold Ykd7;tables;[apply Ykd6|apply leaf_paid|apply Ykd5|apply alloc_paid|apply Ykd3]. Qed.
End QdKM.
Module QdKN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QT QN QQ QfC Qt7 QaO QhS QaA QdL.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition touches {F} (f:mlstring) (j:nat):Prop:=forall(vs:list(panSem.v 64))p ls sh(s t:state 64 F)w r,mapped s ->List.nth_error vs j=Some(ValWord w) ->lookup_code Yi f vs=Some(p,(ls,sh)) ->evaluate(p,set_locals ls s)=(Some(panSem.Return r),t) ->YJG w.
Definition Ykd9:=list(mlstring*nat).
Definition YkdA {F} (T:Ykd9):Prop:=forall f j,List.In(f,j)T ->@touches F f j.
Definition is_var(key:mlstring) (e:exp 64):bool:=match e with Var Local k=>bool_decide(k=key) |_=>false end.
Definition YkdB(T:Ykd9)key f(args:list(exp 64)):bool:=List.existsb(fun gj:mlstring*nat=>bool_decide(f=fst gj) &&match List.nth_error args(snd gj)with Some e=>is_var key e|None=>false end)T|| (bool_decide(f=strlit "memcpy") &&match args with[d;_;panLang.Const c]=>is_var key d&& (w2n c=?32) |_=>false end).
Definition first_read(key:mlstring) (e:exp 64):bool:=match e with|Op Or(panLang.Shift _(LoadByte(Op Add[v;panLang.Const c]))_::_)=>is_var key v&& (w2n c=?0) |_=>false end.
Fixpoint norm_touch T key(p:prog 64):bool:=match p with|Dec k _ e b=>first_read key e|| (negb(bool_decide(k=key)) &&norm_touch T key b) |DecCall k _ f args b=>YkdB T key f args|| (negb(bool_decide(k=key)) &&norm_touch T key b) |Seq a b=>norm_touch T key a|| (framed key a&&norm_touch T key b) |If _ a b=>norm_touch T key a&&norm_touch T key b|Call(Some(None,None))f args=>YkdB T key f args|panLang.Return _=>true|_=>false end.
Fixpoint ret_touch T key(p:prog 64):bool:=match p with|Dec k _ e b=>first_read key e|| (negb(bool_decide(k=key)) &&ret_touch T key b) |DecCall k _ f args b=>YkdB T key f args|| (negb(bool_decide(k=key)) &&ret_touch T key b) |Seq a b=>ret_touch T key a&& (norm_touch T key a|| (framed key a&&ret_touch T key b)) |If _ a b=>ret_touch T key a&&ret_touch T key b|p=>all_returns(fun _=>false)p end.
Lemma YkdC {F} key e(s:state 64 F)w:is_var key e=true ->Ya s key w ->eval s e=Some(ValWord w).
Proof. destruct e;try discriminate;destruct v;try discriminate;cbn[is_var];intros H W;apply bool_decide_spec in H;subst;exact W. Qed.
Lemma YkdD {F} (s:state 64 F)args vs j e v:extra.OPT_MMAP(eval s)args=Some vs ->List.nth_error args j=Some e ->eval s e=Some v ->List.nth_error vs j=Some v.
Proof.
revert vs j;induction args as[|a args IH];intros vs j A N V;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in A;destruct(eval s a)as[x|]eqn:X;[|discriminate A];destruct(extra.OPT_MMAP(eval s)args)as[xs|]eqn:Xs;[|discriminate A].
injection A as<-;destruct j;cbn[List.nth_error]in*;[injection N as ->;congruence|exact(IH _ _ eq_refl N V)].
Qed.
Lemma YkdE {F} (vs:list(panSem.v 64))p ls sh(s t:state 64 F)w x r:mapped s ->vs=[ValWord w;x;ValWord(n2w 32)] ->lookup_code Yi(strlit "memcpy")vs=Some(p,(ls,sh)) ->evaluate(p,set_locals ls s)=(Some(panSem.Return r),t) ->YJG w.
Proof.
intros[C D] ->L E;destruct(Classical_Prop.classic(YJG w))as[ok|bad];[exact ok|exfalso].
unfold lookup_code in L;rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of E with evaluate(_,?en)=_=>pose proof(Ya3e en w D eq_refl eq_refl bad)as Fm end.
change(failed(fst(Some(panSem.Return r),t)));rewrite<-E;exact Fm.
Qed.
Lemma YkdF {F} T key f args vs p ls sh(s t:state 64 F)w r:@YkdA F T ->mapped s ->Ya s key w ->YkdB T key f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return r),t) ->YJG w.
Proof.
intros Env M W H A L E;apply Bool.orb_true_iff in H as[H|H].
- apply List.existsb_exists in H as((g&j) &In&H);cbn[fst snd]in H;apply andb_true_iff in H as(G&H);apply bool_decide_spec in G;subst g.
destruct(List.nth_error args j)as[e|]eqn:N;[|discriminate H].
exact(Env f j In vs p ls sh(dec_clock s)t w r M(YkdD _ _ _ _ _ _ A N(YkdC _ _ _ _ H W))L E).
- apply andb_true_iff in H as(G&H);apply bool_decide_spec in G;subst f.
destruct args as[|d[|x[|c[|]]]];try discriminate H;destruct c;try discriminate H.
apply andb_true_iff in H as(D&N);apply N.eqb_eq in N.
cbn[extra.OPT_MMAP]in A;rewrite(YkdC _ _ _ _ D W)in A;destruct(eval s x)as[v|];[|discriminate A].
match type of N with w2n ?c=_=>assert(Eq:c=n2w 32)by(apply word_eq_w2n;rewrite N;reflexivity);subst c end;cbn[eval extra.OPT_MMAP]in A;injection A as<-.
exact(YkdE _ p ls sh(dec_clock s)t w v r M eq_refl L E).
Qed.
Lemma Yekn key e:first_read key e=true ->exists v rest sh a,e=Op Or(panLang.Shift sh(LoadByte(Op Add[v;panLang.Const(n2w 0)]))a::rest) /\is_var key v=true.
Proof.
intro H;unfold first_read in H;repeat(match type of H with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate H end).
apply andb_true_iff in H as(V&Z);apply N.eqb_eq in Z;match type of Z with w2n ?c=_=>assert(Eq:c=n2w 0)by(apply word_eq_w2n;rewrite Z;reflexivity);subst c end.
repeat eexists;exact V.
Qed.
Lemma YkdG {F} key e(s:state 64 F)w v:memaddrs s=ordinaryDomain ->Ya s key w ->first_read key e=true ->eval s e=Some v ->YJG w.
Proof.
intros D W H E;destruct(Yekn _ _ H)as(x&rest&sh&a& -> &V).
set(ad:=Op Add[x;panLang.Const(n2w 0)])in E.
assert(Ad:eval s ad=Some(ValWord w)).
{ unfold ad;cbn[eval extra.OPT_MMAP];rewrite(YkdC _ _ _ _ V W);change(Some(ValWord(w+(n2w 0+n2w 0))%w)=Some(ValWord w));rewrite !(proj1 WORD_ADD_0);reflexivity. }
clearbody ad;cbn[eval extra.OPT_MMAP]in E;rewrite Ad in E;cbn[ValWord]in E.
destruct(mem_load_byte(memory s) (memaddrs s) (be s)w)eqn:B;[|discriminate E].
unfold mem_load_byte in B;destruct(memory s _);try discriminate B;destruct(classical_dec _)as[ok|];[|discriminate B].
apply Ya24;rewrite<-D;exact ok.
Qed.
Definition YkdH {F} T key(p:prog 64):Prop:=forall(s t:state 64 F)r w,mapped s ->Ya s key w ->evaluate(p,s)=(r,t) -> (norm_touch T key p=true ->r=None ->YJG w) /\(ret_touch T key p=true ->forall v,r=Some(panSem.Return v) ->YJG w).
Lemma YkdI {F} key k v(l:state 64 F) (s:state 64 F)w:negb(bool_decide(k=key))=true ->Ya s key w ->Ya(set_var k v(set_locals(locals s)l))key w.
Proof. intros N W;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N|exact W]. Qed.
Theorem YkdJ {F} T key p:@YkdA F T ->@YkdH F T key p.
Proof.
intro Env;induction p;intros st fin res w M W E.
all:try solve[split;[intros H;discriminate H|intros H vv ->;exact(False_ind _(YOc(fun _=>false) (fun _=>False)ltac:(intros ? Q;discriminate Q)_ H _ _ _ E))]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:V;[|injection E as<- _;split;intros;discriminate].
destruct(bool_decide _);[|injection E as<- _;split;intros;discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- _.
split;cbn[norm_touch ret_touch];intros H;[intros Z|intros v0 Z];apply Bool.orb_true_iff in H as[H|H];try exact(YkdG _ _ _ _ _(proj2 M)W H V);apply andb_true_iff in H as(K&H);destruct((fun a b=>IHp _ _ _ w a b B)M(YkdI key m v st st w K W))as(X&Y);[exact(X H Z)|exact(Y H _ Z)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[o|]u]eqn:A.
+injection E as<- <-;destruct(IHp1 _ _ _ w M W A)as(X&Y);split;[intros _ Z;discriminate Z|cbn[ret_touch];intros H v Z;apply andb_true_iff in H as(H&_);exact(Y H _ Z)].
+destruct(IHp1 _ _ _ w M W A)as(X&_).
assert(Next:framed key p2=framed key p2 ->framed key p1=true ->Ya u key w)by(intros _ Fr;unfold Ya;rewrite(Ybf _ _ Fr _ _ _ A Logic.I);exact W).
split;cbn[norm_touch ret_touch];intros H;[intros Z|intros v Z;apply andb_true_iff in H as(_&H)];apply Bool.orb_true_iff in H as[H|H];try exact(X H eq_refl);apply andb_true_iff in H as(K&H);destruct(IHp2 _ _ _ w(YI _ _ _ _ A M) (Next eq_refl K)E)as(X' &Y');[exact(X' H Z)|exact(Y' H _ Z)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[c]|?|? ?]|];try(injection E as<- _;split;intros;discriminate).
split;cbn[norm_touch ret_touch];intros H;[intros Z|intros v Z];apply andb_true_iff in H as(H1&H2);destruct(negb _);first[destruct(IHp1 _ _ _ w M W E)as(X&Y);solve[exact(X H1 Z)|exact(Y H1 _ Z)]|destruct(IHp2 _ _ _ w M W E)as(X&Y);solve[exact(X H2 Z)|exact(Y H2 _ Z)]].
- split;[cbn[norm_touch]|cbn[ret_touch];intros H v ->;exact(False_ind _(YOc(fun _=>false) (fun _=>False)ltac:(intros ? Q;discriminate Q)_ H _ _ _ E))].
destruct o as[[[|][|]]|];try(intro H;discriminate H);intros H ->.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&b&ls&rt&v&u&A&L&R&_);rewrite(proj1 M)in L.
exact(YkdF T key _ _ _ _ _ _ _ _ _ _ Env M W H A L R).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;split;intros;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;split;intros;discriminate];rewrite(proj1 M)in L.
destruct(clock st=?0);[injection E as<- _;split;intros;discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[o|]u]eqn:R;[destruct o|];try(injection E as<- _;split;intros;discriminate).
destruct(_&&_)%bool;[|injection E as<- _;split;intros;discriminate].
destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _.
split;cbn[norm_touch ret_touch];intros H;[intros Z|intros v0 Z];apply Bool.orb_true_iff in H as[H|H];try exact(YkdF T key _ _ _ _ _ _ _ _ _ _ Env M W H A L R);apply andb_true_iff in H as(K&H);destruct((fun a b=>IHp _ _ _ w a b B) (YI _ _ _ _ R M) (YkdI key _ _ u st w K W))as(X&Y);[exact(X H Z)|exact(Y H _ Z)].
- split;[intros _ ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)in E|];discriminate E|intro H;discriminate H].
Qed.
  Definition YkdK T f j:bool:=match FLOOKUP Yi f with|Some(ps,(p,_))=>match List.nth_error ps j with Some(key,_)=>ret_touch T key p|None=>false end|None=>false end.
Lemma YkdL f(vs:list(panSem.v 64))ps body rt p ls sh j key shp w:FLOOKUP Yi f=Some(ps,(body,rt)) ->lookup_code Yi f vs=Some(p,(ls,sh)) ->List.nth_error ps j=Some(key,shp) ->List.nth_error vs j=Some(ValWord w) ->p=body/\FLOOKUP ls key=Some(ValWord w).
Proof.
intros D L P V;unfold lookup_code in L;rewrite D in L;destruct(ALL_DISTINCT(List.map fst ps))eqn:Dis;[|discriminate L].
cbn[andb]in L;destruct(bool_decide _)in L;[|discriminate L];injection L as<- <- _;split;[reflexivity|].
apply ALL_DISTINCT_iff in Dis.
assert(G:forall(m:fmap mlstring(panSem.v 64))ps vs j,List.NoDup(List.map fst ps) ->List.nth_error ps j=Some(key,shp) ->List.nth_error vs j=Some(ValWord w) ->FLOOKUP(m|++ZIP(List.map fst ps,vs))key=Some(ValWord w)).
{ clear;intros m ps;revert m;induction ps as[|[k q]ps IH];intros m vs j N P V;[destruct j;discriminate P|].
destruct vs as[|v vs];[destruct j;discriminate V|]. change(List.map fst((k,q)::ps))with(k::List.map fst ps)in*;inversion N;subst.
change(m|++ZIP(k::List.map fst ps,v::vs))with((m|+ (k,v)) |++ZIP(List.map fst ps,vs)).
destruct j;cbn[List.nth_error]in*;[|exact(IH _ _ _ H2 P V)].
injection P as -> ->;injection V as ->.
rewrite FLOOKUP_FUPDATE_LIST_notin;[rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]|].
intro A;apply H1;clear -A;revert vs A;induction(List.map fst ps)as[|a l IHl];intros vs A;[destruct vs;contradiction A|].
destruct vs as[|y vs];[contradiction A|]. change(List.In key(a::List.map fst(ZIP(l,vs))))in A;destruct A as[->|A];[left;reflexivity|right;exact(IHl _ A)]. }
exact(G FEMPTY ps vs j Dis P V).
Qed.
Lemma YkdM {F} T f j:@YkdA F T ->YkdK T f j=true ->@touches F f j.
Proof.
intros Env H vs p ls sh s t w r M V L E;unfold YkdK in H.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate H].
destruct(List.nth_error ps j)as[[key shp]|]eqn:P;[|discriminate H].
destruct(YkdL _ _ _ _ _ _ _ _ _ _ _ _ D L P V)as(-> &K).
exact(proj2(YkdJ T key body Env(set_locals ls s)t _ w M K E)H r eq_refl).
Qed.
Strategy 1000[YkdK].
Definition YkdN(T:Ykd9) (x:mlstring*nat):Ykd9:=if YkdK T(fst x) (snd x)then x::T else T.
Lemma YkdO {F} T x:@YkdA F T ->@YkdA F(YkdN T x).
Proof.
intro Env;unfold YkdN;case_eq(YkdK T(fst x) (snd x));intros H;[|exact Env].
pose proof(YkdM(F:=F)T(fst x) (snd x)Env H)as New;clear H;destruct x as[f j].
intros g i[Eq|In];[injection Eq as<- <-;exact New|exact(Env g i In)].
Qed.
Lemma YkdP {A B} (P:A ->Prop) (f:A ->B ->A):(forall a x,P a ->P(f a x)) ->forall l a,P a ->P(List.fold_left f l a).
Proof. intro Step;induction l as[|x l IH];intros a H;[exact H|exact(IH _(Step a x H))]. Qed.
Definition YkdQ {F} l T(Env:@YkdA F T):@YkdA F(List.fold_left YkdN l T):=YkdP(@YkdA F)YkdN YkdO l T Env.
  Definition YkdR:=List.map(fun x=>(strlit(fst x),snd x)) [("sha256_pair",0%nat);("sha256_pair",1%nat);("merkleize",3%nat);("merkleize_progressive",2%nat); ("htr_plist_chunks",3%nat);("htr_pbytes",2%nat);("htr_withdrawal",1%nat);("htr_deposit",1%nat);("htr_wdreq",1%nat);("htr_cons",1%nat);("htr_bdep",1%nat);("htr_bexit",1%nat)].
Local Transparent Yi guestAst.
Definition YUd:=List.fold_left YkdN YkdR[].
Local Opaque Yi guestAst.
Theorem YkdS {F}:@YkdA F YUd.
Proof. apply YkdQ;intros f j[]. Qed.
End QdKN.
Module QdKO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QT QN QQ QfC Qt7 QaO QaA QdL QaZ QdKN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YkdT w stride:0<stride<=4096 ->YJG w ->Yxq(w+n2w stride)%w stride<Yxq w stride.
Proof.
intros range inside;change(2701131776<=w2n w<33806089704)in inside.
change((33806089704-N.max 2701131776(w2n(w+n2w stride)%w)+(stride-1))/stride<(33806089704-N.max 2701131776(w2n w)+(stride-1))/stride).
unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small stride)by lia;rewrite N.mod_small by lia;rewrite !N.max_r by lia.
destruct(N.leb_spec(w2n w+stride)33806089704).
- replace(33806089704-w2n w+(stride-1))with((33806089704-(w2n w+stride)+(stride-1))+1*stride)by lia;rewrite N.div_add by lia;lia.
- replace(33806089704-(w2n w+stride))with 0 by lia;rewrite N.add_0_l,N.div_small by lia;apply N.div_str_pos;lia.
Qed.
Definition YkdU {F} (e:exp 64) (s:state 64 F):option(word 64):=match eval s e with Some(Val(Word a))=>Some a|_=>None end.
Definition moves {F} (e:exp 64)d(K:state 64 F ->Prop) (b:prog 64):Prop:=forall s t,mapped s ->K s ->evaluate(b,s)=(None,t) ->K t/\exists a,YkdU e s=Some a/\YJG a/\YkdU e t=Some(a+n2w d)%w.
Definition YkdV {F} e d(s:state 64 F):=match YkdU e s with Some a=>Yxq a d|None=>0 end.
Lemma YkdW {F} e d(s:state 64 F):0<d ->1+YkdV e d s<=Yj3 d.
Proof. intro P;unfold YkdV,Yj3;apply N.add_le_mono_l;destruct(YkdU e s);[unfold Yxq;apply N.Div0.div_le_mono;lia|lia]. Qed.
Theorem YkdX {F} g b e d n(K:state 64 F ->Prop):0<d<=4096 ->(forall s,K s ->K(dec_clock s)) ->(forall s:state 64 F,YkdU e(dec_clock s)=YkdU e s) ->no_loop_control b=true ->(forall s,mapped s ->K s ->clock s<=n+clock(snd(evaluate(b,s)))) ->moves e d K b ->forall s,mapped s ->K s ->clock s<=Yj3 d*(1+n)+clock(snd(evaluate(While g b,s))).
Proof.
intros Range Tick Same Plain Cost Move.
assert(G:forall r s,YkdV e d s=r ->mapped s ->K s ->clock s<=(1+r)*(1+n)+clock(snd(evaluate(While g b,s)))).
{ induction r as[r IH]using(well_founded_induction N.lt_wf_0);intros s R M Ks.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(eval s g)as[[[w]|?|? ?]|];try(cbn[snd];lia). destruct(negb _);[|cbn[snd];lia].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;cbn[snd];lia|apply N.eqb_neq in Z].
pose proof(Cost(dec_clock s)M(Tick _ Ks))as B;destruct(evaluate(b,dec_clock s))as[[o|]t]eqn:E;cbn[snd clock dec_clock set_clock]in B.
- destruct o;try(cbn[snd];nia). exfalso;exact(Ya3z b Plain _ _ E).
- destruct(Move(dec_clock s)t M(Tick _ Ks)E)as(Kt&a&A&In&A'). rewrite Same in A.
assert(Less:YkdV e d t<r).
{ rewrite<-R;unfold YkdV;rewrite A,A';exact(YkdT a d Range In). }
pose proof(IH _ Less t eq_refl(YI _ _ _ _ E M)Kt)as Rest;nia. }
intros s M Ks;eapply N.le_trans;[exact(G _ s eq_refl M Ks)|apply N.add_le_mono_r,N.mul_le_mono_r,YkdW;lia].
Qed.
  Definition slot(b:exp 64)i d:exp 64:=Op Add[b;Panop Mul[Var Local i;panLang.Const(n2w d)]].
Definition YkdY(b:exp 64):bool:=match b with Var _ _=>true|_=>false end.
Lemma slot_word {F} b i d(s:state 64 F)v:YkdY b=true ->eval s(slot b i d)=Some v ->exists w x,eval s b=Some(ValWord w) /\Ya s i x/\v=ValWord(w+x*n2w d)%w.
Proof.
intros P;assert(B:forall r:option(panSem.v 64),eval s b=r ->eval s b=r)by auto.
destruct b;try discriminate P;cbn[slot eval extra.OPT_MMAP].
match goal with|- context[OPTION_BIND ?x _]=>destruct x as[[[w]|?|? ?]|]end;try discriminate.
all:destruct(FLOOKUP(locals s)i)as[[[x]|?|? ?]|]eqn:I;try discriminate.
intro E;change(Some(ValWord(w+(x*n2w d+n2w 0))%w)=Some v)in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-;exists w,x;auto.
Qed.
Lemma slot_eval {F} b i d(s:state 64 F)w x:YkdY b=true ->eval s b=Some(ValWord w) ->Ya s i x ->eval s(slot b i d)=Some(ValWord(w+x*n2w d)%w).
Proof.
intros P B I;destruct b;try discriminate P;cbn[slot eval extra.OPT_MMAP]in*;rewrite B,I.
change(Some(ValWord(w+(x*n2w d+n2w 0))%w)=Some(ValWord(w+x*n2w d)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition counted_call f args i:prog 64:=Seq(Call(Some(None,None))f args) (Assign Local i(increment i(n2w 1))).
Lemma YkdZ {F} (T:Ykd9)f args i b d j(K:state 64 F ->Prop):@YkdA F T ->List.In(f,j)T ->List.nth_error args j=Some(slot b i d) ->YkdY b=true -> (forall s t,mapped s ->K s ->evaluate(counted_call f args i,s)=(None,t) ->K t/\eval t b=eval s b) ->moves(slot b i d)d K(counted_call f args i).
Proof.
intros Env In Arg P Keep s t M Ks E;destruct(Keep s t M Ks E)as(Kt&Base);split;[exact Kt|].
destruct(Ya2 _ _ _ _ E)as(u&A&B);destruct(YbM _ _ _ _ _ A Logic.I)as(vs&p&ls&rt&v&z&Args&L&R&_& ->).
rewrite(proj1 M)in L.
assert(Ev:exists y,eval s(slot b i d)=Some y).
{ clear -Args Arg;revert vs j Args Arg;induction args as[|a args IH];intros vs j Args Arg;[destruct j;discriminate Arg|].
cbn[extra.OPT_MMAP]in Args;destruct(eval s a)eqn:X;[|discriminate Args];destruct(extra.OPT_MMAP(eval s)args)eqn:Y;[|discriminate Args].
destruct j;cbn[List.nth_error]in Arg;[injection Arg as ->;eauto|exact(IH _ _ eq_refl Arg)]. }
destruct Ev as(y&Ev);destruct(slot_word b i d s y P Ev)as(w&x&Bw&I& ->).
pose proof(Env f j In vs p ls rt(dec_clock s)z _ v M(YkdD _ _ _ _ _ _ Args Arg Ev)L R)as Inside.
destruct(Ya3s _ _ _ _ B)as(v' &V&Lt).
rewrite(Ybg _ i x(n2w 1) (I:Ya(set_locals(locals s)z)i x))in V;injection V as<-.
assert(I':Ya t i(x+n2w 1)%w)by(unfold Ya;rewrite Lt,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]).
exists(w+x*n2w d)%w;unfold YkdU;rewrite Ev;split;[reflexivity|split;[exact Inside|]].
rewrite(slot_eval b i d t w(x+n2w 1)%w P(eq_trans Base Bw)I');cbn[ValWord].
rewrite WORD_RIGHT_ADD_DISTRIB;replace(n2w 1*n2w d:word 64)%w with(n2w d:word 64)by(rewrite word_mul_n2w,N.mul_1_l;reflexivity).
rewrite WORD_ADD_ASSOC;reflexivity.
Qed.
Lemma Ykda {F} f args i key(s t:state 64 F):bool_decide(key=i)=false ->evaluate(counted_call f args i,s)=(None,t) ->eval t(Var Local key)=eval s(Var Local key).
Proof.
intros D E;assert(Fr:framed key(counted_call f args i)=true)by(cbn[counted_call framed];rewrite D;reflexivity).
exact(Ybf key _ Fr s t None E Logic.I).
Qed.
  Theorem Ykdb {F} (T:Ykd9)g f args i key d j n:@YkdA F T ->List.In(f,j)T ->List.nth_error args j=Some(slot(Var Local key)i d) ->bool_decide(key=i)=false ->0<d<=4096 ->@YD4 F(counted_call f args i)n -> @YD4 F(While g(counted_call f args i)) (Yj3 d*(1+n)).
Proof.
intros Env In Arg D Range B s M.
apply(YkdX g _(slot(Var Local key)i d)d n(fun _=>True)Range);try auto.
apply(YkdZ T f args i(Var Local key)d j);try auto.
intros a t _ _ E;split;[exact Logic.I|exact(Ykda _ _ _ _ _ _ D E)].
Qed.
End QdKO.
Module QdKP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QT QN QbR QQ QfC QaO QdL QaZ Qa2 QdKN QBU QdO QdKO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition Ykdc(e:edge) (sites:list(list edge*N)):list(list edge*N):=List.flat_map(fun x=>match fst x,e with|nested::q,nested|left_seq::q,left_seq|right_seq::q,right_seq=>[(q,snd x)] |_,_=>[]end)sites.
Fixpoint Yir(m:YoJ) (sites:list(list edge*N)) (p:prog 64):option N:=match sites with| []=>summarize m p| ([],n)::_=>Some n|_=>match p with|Dec _ _ _ q=>Yir m(Ykdc nested sites)q|DecCall _ _ f _ q=>Yyi(fun b k=>1+b+k) (FLOOKUP m f) (Yir m(Ykdc nested sites)q) |Seq l r=>Yyi N.add(Yir m(Ykdc left_seq sites)l) (Yir m(Ykdc right_seq sites)r) |_=>None end end.
Lemma Ykdd e sites q n:List.In(q,n) (Ykdc e sites) ->List.In(e::q,n)sites.
Proof.
unfold Ykdc;intro H;apply List.in_flat_map in H as([p k] &In&H);cbn[fst snd]in H.
destruct p as[|x p];[contradiction H|];destruct x,e;try contradiction H;destruct H as[[= <- <-]|[]];exact In.
Qed.
Theorem Ykde {F} m:@Ya3F F m ->forall p sites n,(forall q k,List.In(q,k)sites ->@YD4 F(site q p)k) ->Yir m sites p=Some n ->@YD4 F p n.
Proof.
intros S p;induction p;intros sites b Marks H.
all:destruct sites as[|[[|x q]k]sites];[exact(Ya3H m S _ _ H)|injection H as<-;exact(Marks[]k(or_introl eq_refl))|].
all:try discriminate H;cbn[Yir]in H;set(all:=(x::q,k)::sites)in*.
- apply Ya39;refine(IHp _ _ _ H);intros q' k' In;exact(Marks _ _(Ykdd nested _ _ _ In)).
- destruct(Yir m(Ykdc left_seq all)p1)as[u|]eqn:U;[|discriminate H];destruct(Yir m(Ykdc right_seq all)p2)as[v|]eqn:V;[|discriminate H].
injection H as<-;apply Ya38;[refine(IHp1 _ _ _ U)|refine(IHp2 _ _ _ V)];intros q' k' In;[exact(Marks _ _(Ykdd left_seq _ _ _ In))|exact(Marks _ _(Ykdd right_seq _ _ _ In))].
- match type of H with context[FLOOKUP m ?f]=>destruct(FLOOKUP m f)as[c|]eqn:L end;[|discriminate H].
destruct(Yir m(Ykdc nested all)p)as[v|]eqn:V;[|discriminate H];injection H as<-.
apply Ya37;[exact(S _ _ L)|refine(IHp _ _ _ V);intros q' k' In;exact(Marks _ _(Ykdd nested _ _ _ In))].
Qed.
  Definition Ykdf:=Yj3 64.
Definition pair_args:=match Ya3S with Call _ _ a=>a|_=>[]end.
Lemma pair_shape:pair_body=counted_call(strlit "sha256_pair")pair_args j.
Proof. reflexivity. Qed.
Lemma Ykdg:List.nth_error pair_args 0=Some(slot(Var Local(strlit "buf"))j 64).
Proof. reflexivity. Qed.
Lemma Ykdh f i:List.existsb(fun x=>bool_decide(x=(f,i)))YUd=true ->List.In(f,i)YUd.
Proof. intro H;apply List.existsb_exists in H as(x&In&E);apply bool_decide_spec in E;subst;exact In. Qed.
Local Transparent Yi guestAst.
Lemma Ykdi:List.In(strlit "sha256_pair",0%nat)YUd.
Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Lemma Ykdj:List.In(strlit "sha256_pair",1%nat)YUd.
Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma Ykdk {F}:@YD4 F pair_body 1.
Proof. intros s[C _];exact(Ya1X 16 pair_body 1 eq_refl s C). Qed.
Lemma pair_loop_cost {F}:@YD4 F(While pair_guard pair_body) (Ykdf*2).
Proof.
rewrite pair_shape;apply(Ykdb YUd pair_guard _ pair_args j(strlit "buf")64 0 1 YkdS Ykdi Ykdg); [vm_compute;reflexivity|lia|rewrite<-pair_shape;exact Ykdk].
Qed.
Lemma Ykdl {F}:moves(slot(Var Local(strlit "buf"))j 64)64(fun _:state 64 F=>True)pair_body.
Proof.
rewrite pair_shape;apply(YkdZ YUd _ pair_args j(Var Local(strlit "buf"))64 0);[exact YkdS|exact Ykdi|exact Ykdg|reflexivity|].
intros a t _ _ E;split;[exact Logic.I|refine(Ykda _ _ _ _ _ _ _ E);vm_compute;reflexivity].
Qed.
Lemma small_less(x y:N):x<2^63 ->y<2^63 ->word_cmp Less(n2w x:word 64) (n2w y)=(x<?y).
Proof.
intros X Y;cbn[word_cmp];rewrite word_lt_Zs;unfold Zs;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616;change(INT_MIN 64)with 9223372036854775808.
change(2^63)with 9223372036854775808 in*;rewrite !N.mod_small by lia.
destruct(N.leb_spec 9223372036854775808 x);[lia|];destruct(N.leb_spec 9223372036854775808 y);[lia|].
destruct(N.ltb_spec x y),(Z.ltb_spec(Z.of_N x) (Z.of_N y));reflexivity||lia.
Qed.
Lemma Ykdm {F} H:H<2^63 ->forall r(s t:state 64 F)i,YkdV(slot(Var Local(strlit "buf"))j 64)64 s=r ->mapped s ->Ya s j(n2w i) ->i<=H ->Ya s half(n2w H) ->evaluate(While pair_guard pair_body,s)=(None,t) ->H-i<=r.
Proof.
intros Fit r;induction r as[r IH]using(well_founded_induction N.lt_wf_0);intros s t i R M I Le Hw E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s pair_guard=Some(ValWord(if i<?H then n2w 1 else n2w 0))).
{ unfold pair_guard;cbn[eval];rewrite I,Hw;cbn[ValWord];rewrite(small_less i H)by lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec i H)as[Lt|Ge];[|lia].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(clock s=?0);[discriminate E|].
destruct(evaluate(pair_body,dec_clock s))as[[o|]u]eqn:B.
- destruct o;try discriminate E. exfalso;exact(Ya3V _ _ B).
exfalso;exact(Ya3z pair_body eq_refl _ _ B).
- destruct(Ykdl(dec_clock s)u M Logic.I B)as(_&a&A&In&A').
assert(Less:YkdV(slot(Var Local(strlit "buf"))j 64)64 u<r).
{ rewrite<-R;unfold YkdV;rewrite A'. change(YkdU(slot(Var Local(strlit "buf"))j 64) (dec_clock s))with(YkdU(slot(Var Local(strlit "buf"))j 64)s)in A.
rewrite A;apply YkdT;[lia|exact In]. }
assert(Step:Ya u j(n2w(i+1))).
{ pose proof(Yp0 j pair_body 1 eq_refl(dec_clock s) (n2w i)I)as P;rewrite B,word_add_n2w in P;exact P. }
assert(Keep:Ya u half(n2w H)).
{ unfold Ya;rewrite(Ybf half pair_body ltac:(vm_compute;reflexivity)_ _ _ B Logic.I);exact Hw. }
pose proof(IH _ Less u t(i+1)eq_refl(YI _ _ _ _ B M)Step ltac:(lia)Keep E);lia.
Qed.
Lemma Ykdn {F}:@YD4 F Ya3R(Ykdf*2).
Proof.
rewrite row_structure;apply Ya39,Ya39;rewrite<-(N.add_0_r(Ykdf*2));apply Ya38;[exact pair_loop_cost|].
intros s _;exact(YFb row_tail 0 eq_refl s).
Qed.
Lemma Ykdo {F} (s t:state 64 F)w:mapped s ->Ya s cur w ->evaluate(Ya3R,s)=(None,t) ->w2n(word_lsr w 1)<=Ykdf.
Proof.
intros M C E;rewrite row_structure,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ya3U _ _ C)in E.
destruct(bool_decide _)in E;[|discriminate E];set(outer:=set_locals _ s)in E.
destruct(evaluate(Dec j One _ _,outer))as[[o|]u]eqn:B;[discriminate E|clear E].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;destruct(bool_decide _)in B;[|discriminate B];set(entry:=set_locals _ outer)in B.
destruct(evaluate(Seq _ _,entry))as[[o|]v]eqn:D;[discriminate B|clear B].
destruct(Ya2 _ _ _ _ D)as(mid&L&_).
assert(Small:w2n(word_lsr w 1)<2^63).
{ rewrite w2n_lsr;pose proof(w2n_lt w)as Top;change(dimword 64)with 18446744073709551616 in Top;change(2^63)with 9223372036854775808;change(2^1)with 2;apply N.Div0.div_lt_upper_bound;lia. }
assert(I:Ya entry j(n2w 0))by(unfold Ya,entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hw:Ya entry half(n2w(w2n(word_lsr w 1))))by(rewrite n2w_w2n;unfold Ya,entry,outer;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Ykdm _ Small _ entry mid 0 eq_refl M I ltac:(lia)Hw L)as Bound.
rewrite N.sub_0_r in Bound;eapply N.le_trans;[exact Bound|].
eapply N.le_trans;[apply(N.le_add_l _ 1)|exact(YkdW(slot(Var Local(strlit "buf"))j 64)64 entry ltac:(lia))].
Qed.
Definition Ykdp:=1+5*Ykdf.
Theorem Ykdq {F}:@YD4 F Ya3Q Ykdp.
Proof.
intros s M;change Ya3Q with(While row_guard Ya3R);unfold Ykdp.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(FLOOKUP(locals s)cur)as[[[w]|?|? ?]|]eqn:C.
2,3,4:assert(G:eval s row_guard=None)by(unfold row_guard;cbn[eval];rewrite C;reflexivity);rewrite G;cbn[snd];lia.
destruct(eval s row_guard)as[[[g]|?|? ?]|];try(cbn[snd];lia). destruct(negb _);[|cbn[snd];lia].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;cbn[snd];lia|apply N.eqb_neq in Z].
pose proof(Ykdn(dec_clock s)M)as B;pose proof(row_progress(dec_clock s)w C)as Next.
destruct(evaluate(Ya3R,dec_clock s))as[[o|]t]eqn:E;cbn[snd clock dec_clock set_clock]in B.
- destruct o;try(cbn[snd];lia);contradiction Next.
- pose proof(Ykdo(dec_clock s)t w M C E)as Half.
pose proof(Ya3X t _(proj1(YI _ _ _ _ E M))Next)as Rest;lia.
Qed.
Lemma Ykdr {F} (s t:state 64 F)w:mapped s ->Ya s cur w ->2*Ykdf+1<w2n w ->w2n w<2^63 ->evaluate(Ya3Q,s)<>(None,t).
Proof.
intros M C Big Fit E;change Ya3Q with(While row_guard Ya3R)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s row_guard=Some(ValWord(n2w 1))).
{ unfold row_guard;cbn[eval];rewrite C;cbn[ValWord];rewrite<-(n2w_w2n w),small_less by lia;destruct(N.ltb_spec 1(w2n w));[reflexivity|lia]. }
rewrite G in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(clock s=?0);[discriminate E|].
pose proof(row_progress(dec_clock s)w C)as Next;destruct(evaluate(Ya3R,dec_clock s))as[[o|]u]eqn:R.
- pose proof(YfF Ya3R ltac:(vm_compute;reflexivity)_ _ _ R)as Flow;destruct o;try discriminate E;contradiction Flow.
- pose proof(Ykdo(dec_clock s)u w M C R)as Half;rewrite w2n_lsr in Half;change(2^1)with 2 in Half.
pose proof(N.div_mod(w2n w)2 ltac:(discriminate));pose proof(N.mod_lt(w2n w)2 ltac:(discriminate));lia.
Qed.
  Definition Ykds:=[nested;nested;nested;right_seq;nested;nested;nested;right_seq;right_seq;nested;right_seq;nested;left_seq].
Definition extend_loop:=site Ykds merkle.
Definition Ykdt:exp 64:=match extend_loop with While g _=>g|_=>panLang.Const(n2w 0)end.
Definition Ykdu:=match extend_loop with While _ b=>b|_=>panLang.Skip end.
Definition Ykdv:=match Ykdu with Seq(Call _ _ a)_=>a|_=>[]end.
Definition hashes:exp 64:=Var Global(strlit "zero_hashes").
Lemma Ykdw:extend_loop=While Ykdt(counted_call(strlit "sha256_pair")Ykdv(strlit "d")) /\ List.nth_error Ykdv 1=Some(slot hashes(strlit "d")32).
Proof. split;reflexivity. Qed.
Lemma Ykdx {F}:@YD4 F(counted_call(strlit "sha256_pair")Ykdv(strlit "d"))1.
Proof. intros s[C _];exact(Ya1X 16(counted_call(strlit "sha256_pair")Ykdv(strlit "d"))1 eq_refl s C). Qed.
Local Transparent Yi guestAst.
Lemma Ykdy:call_global_check(strlit "zero_hashes") (preserves_key(strlit "zero_hashes")6) (counted_call(strlit "sha256_pair")Ykdv(strlit "d"))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem Ykdz {F}:@YD4 F extend_loop(Yj3 32*2).
Proof.
rewrite(proj1 Ykdw);intros s M.
apply(YkdX Ykdt _(slot hashes(strlit "d")32)32 1(fun _=>True)ltac:(lia));try auto.
- intros a Ma _;exact(Ykdx a Ma).
- apply(YkdZ YUd _ Ykdv(strlit "d")hashes 32 1);[exact YkdS|exact Ykdj|exact(proj2 Ykdw)|reflexivity|].
intros a t Ma _ E;split;[exact Logic.I|].
exact(YbN(strlit "zero_hashes")_(YbK _ 6)_ Ykdy a t None(proj1 Ma)E).
Qed.
Definition Yke0:=[(row_path,Ykdp);(Ykds,Yj3 32*2)].
Definition Yke1:=84080589568.
Example merkle_capped_checked:Yir Ya3O Yke0 merkle=Some Yke1.
Proof. vm_compute;reflexivity. Qed.
Theorem Yke2 {F}:@Ya35 F(strlit "merkleize")Yke1.
Proof.
eapply Ya36;[exact merkle_decl|].
refine(Ykde Ya3O Ya3P merkle Yke0 _ _ merkle_capped_checked).
intros q k[[= <- <-]|[[= <- <-]|[]]];[rewrite actual_row_site;exact Ykdq|exact Ykdz].
Qed.
End QdKP.
Module QdKQ.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QsA Qkk QcJH QcJJ Qpp.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
Import QaP QdKL.
Open Scope fmap_scope.
Import QdKM QdK7.
Theorem finish_paid F:spec_ok F(strlit "_delete_ext_finish") (Ykd0 2000).
Proof.
eapply(body_ok F Ykd7 24 _ _ _(Yh guestFn__delete_ext_finish));[apply Ykd8|found|reflexivity|].
intros vs w kx kr Sh[X[hp[fp[sp[A R]]]]].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn__delete_ext_finish,Ykd7;repeat first[pay_step X R kr|match goal with L:Ykcz ?w ?h ?f ?s|- Ykd0 _ _ _ _ _=>split;[intro;apply X|exists h,f,s;split;[exact L|intros ? ? ? ? ? ?;cbv beta]]end|match goal with|- fails _ _ _ _=>intro;apply X end].
Qed.
Import QdKP QcJQ.
Ltac paid_walk X R kr:=repeat first[pay_step X R kr|match goal with L:Ykcz ?w ?h ?f ?s|- Ykd0 _ _ _ _ _=>split;[intro;apply X|exists h,f,s;split;[exact L|intros ? ? ? ? ? ?;cbv beta]]end|match goal with|- fails _ _ _ _=>intro;apply X end].
Theorem Yke3 F:spec_ok F(strlit "_collapse_branch") (Ykd0 6000).
Proof.
eapply(body_ok F Ykd7 40 _ _ _(Yh guestFn__collapse_branch));[apply Ykd8|found|reflexivity|].
intros vs w kx kr Sh[X[hp[fp[sp[A R]]]]].
destruct vs as[|[[a]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn__collapse_branch,Ykd7;paid_walk X R kr.
apply(Ye1(fun l w' n=>exists i idx cnt:word 64,l=[(strlit "i",ValWord i);(strlit "idx",ValWord idx);(strlit "count",ValWord cnt);(strlit "node",ValWord a)] /\ w'=w/\ w2n i<=16/\ n<=20+50*w2n i)).
- do 3 eexists;split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia]].
- intros l w' n(i&idx&cnt&->&->&B&C). reduce;split;[apply X|split;intro G;paid_walk X R kr].
all:do 3 eexists;split;[reflexivity|split;[reflexivity|]].
all:assert(D:w2n i<16)by(rewrite<-(n2w_w2n i)in G;rewrite small_less in G by(change(2^63)with 9223372036854775808;lia);destruct(N.ltb_spec(w2n i)16);[assumption|contradiction]).
all:rewrite small_add by(unfold Ycp;lia);unfold after;lia.
Qed.
End QdKQ.
Module QdKR.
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
Import QaR Qe9 Qaz QbZ Qap QT QN QQ QdY QhR Qs5 QsA Qkk QcJH QcJJ Qpp.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Local Abbreviation spec_ok F:=(@QdY.spec_ok F).
Import QaP QdKL Qar.
Open Scope fmap_scope.
Import QdKM QdK7 QmP QdKK QdKQ.
Definition arms:specs:=[(strlit "_delete_ext_finish",Ykd0 2000);(strlit "_collapse_branch",Ykd0 6000)].
Lemma Yke4 F:@QdY.specs_ok F arms.
Proof. unfold arms;tables;[apply finish_paid|apply Yke3]. Qed.
Definition done(hp:word 64)fp sp(_:env) (w:world)k:Prop:=exists next,Ykcz w next fp sp/\ k+20*w2n hp<=Ykcq+20*w2n next.
Definition literal_row:prog 64:=(Dec(strlit "fnode")One(panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 8))])) (Seq(If(Cmp Equal(panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 16))])) (panLang.Const(n2w 2))) (panLang.Call(Some((Some(Local, ( (strlit "res")))), (None))) (strlit "_delete_ext_finish") [(Var Local(strlit "fnode")); (panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 24))])); (panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 32))])); (Var Local(strlit "res"))]) (Seq(Store(Op asm.Add[(Var Local(strlit "fnode")); (panLang.Const(n2w 32)); (Panop Mul[(panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 32))])); (panLang.Const(n2w 8))])]) (Var Local(strlit "res"))) (panLang.Call(Some((Some(Local, ( (strlit "res")))), (None))) (strlit "_collapse_branch") [(Var Local(strlit "fnode"))]))) (panLang.Assign Local(strlit "top") (panLang.Load One(Op asm.Add[(Var Local(strlit "top")); (panLang.Const(n2w 0))]))))).
Lemma Yke5 w hp fp sp:Ykcz w hp fp sp ->goes arms 16 YqZ[]w 0(fun _=>True) (fun _ _ _=>True) (done hp fp sp) (fun _ _ _=>True).
Proof.
intro A. change YqZ with literal_row. unfold arms,literal_row.
repeat first[exact I|match goal with| |- Ykd0 _ _ _ _ _=>split;[intro;exact I|exists hp,fp,sp;split;[exact A|intros ? ? ? ? ? ?;cbv beta]] |L:Ykcz _ ?h _ _|- done _ _ _ _ _ _=>exists h;split;[exact L|unfold after,Ykcq in*;lia]end|progress walk].
Qed.
Theorem normal_paid {F} (st u:state 64 F)hp fp sp next j:mapped st ->YaI st hp fp sp ->YbA hp fp sp ->evaluate(YqZ,st)=(None,u) ->source_work YE YqZ st=Some j ->YaI u next fp sp ->j+20*w2n hp<=Ykcq+20*w2n next.
Proof.
intros M A O E W B.
pose proof(@goes_sound F arms 16(Yke4 F)YqZ st[] (view st)0(fun _=>True) (fun _ _ _=>True) (done hp fp sp) (fun _ _ _=>True)M ltac:(intros ? ? ? H;discriminate) (Ykd1 st) (Yke5 _ hp fp sp ltac:(apply(Ykd2 st _ _ _ _(Ykd1 st));tauto))_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&w&_&V&h&H&Pay). apply(Ykd2 u _ _ _ _ V)in H as[[G _]_].
rewrite(proj1 B)in G;injection G as<-;exact Pay.
Qed.
End QdKR.
Module QdKS.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import Qmc QJ Qgb QiN QmP QQ QaP.
Import extra.
Import Qb4 QdK7 QdIr QG QxN Qh0 QH9 Qnj QkH QbZ Qaz QaR QdKK QdKR.
Definition small_deletion:=2+(2+(2+(1+(YkbL+(1+(Ykcs+2)))))).
Theorem Yke6 {F}(start:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YcDg QG.entry_call start ->YbY QG.entry_call start(Yh guestFn__mpt_delete_node_body)small_deletion.
Proof.
intros M0 B0 Descent s r t k At M;set(root:=QG.entry_call)in*.
assert(B:Qb4.Ybr s(Yh guestFn__mpt_delete_node_body)small_deletion).
{ pose proof At as Enter;enter_delete_prefix Enter.
unfold small_deletion;do 3(apply YaPe;intros ? [= <-]_).
change(Qb4.Ybr(delete_start s) (Seq(While YeD YjH) (Seq(While Yix YqZ)(panLang.Return(named "res")))) (1+(YkbL+(1+(Ykcs+2))))).
change(reached root start(Seq(While YeD YjH)(Seq(While Yix YqZ)(panLang.Return(named "res"))))(delete_start s))in Enter.
apply YxV.
- exact(YkbM start M0 B0(delete_start s) (reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))M).
- intros mid Down.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_right_run _ _ _ _ Down))as After.
apply YxV.
+intros o u h;destruct(Yan Yix mid)eqn:Guard.
*destruct(Descent s mid At M Down Guard)as(fs&Ready).
exact(Ykct root start(YkbK start M0 B0)normal_paid mid u fs _ o h(reached_child _ _ _ _ _ _ After(seq_left_run _ _ _)) (YI _ _ _ _ Down M)Ready).
*intros Run NT Work;rewrite YaS in Work;cbn[work_layer]in Work;rewrite Guard in Work;injection Work as<-.
change(4<=Ykcs);unfold Ykcs;lia.
+intros u _ o z h _ _ W;rewrite YaS in W;cbn[work_layer]in W;injection W as<-;reflexivity. }
exact(B r t k).
Qed.
Definition deletion_literal:=Eval vm_compute in small_deletion.
End QdKS.
Module QA3.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ Qgb Qnj QbZ Qa6Q QcL QjG Qgf QdK6 QdK4 QdK8 QdK9 QnU Qfb Qaw Qdk.
Open Scope N_scope.
Import Qx0 QdKS.
Theorem deletion_covered:Yjy(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw Ykav)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with small_deletion;exact(Yke6 start M B Descent).
Qed.
Local Transparent over walk_row YbGC.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",fill_price)].
Definition set_price:N:=780582178710818.
Definition root_price:N:=123867887013455658261.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",123867887013455658261);(strlit "mpt_set",780582178710818);(strlit "node_hash",123867879361636006959);(strlit "node_rlp",123867876038894569060);(strlit "_mpt_delete_node",deletion_literal+33)].
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y3k trie_layers.
Proof.
refine(YRp _ _ _ _ _ _ _ Yb22 insert_covered).
refine(YRp _ _ _ _ _ _ _ Yb23 deletion_covered).
exact(YRp _ _ _ _ _ _ Ykbc Yb24 fill_covered).
Qed.
Theorem trie_env_covered:Y3k(trie_tops++trie_layers).
Proof. exact(Ykbh _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:Yjy YkKk set_price.
Proof. refine(Ybk _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb25(proj1 tops_named)). Qed.
Theorem sharp_root:Yjy YkKl root_price.
Proof. refine(Ybk _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb26(proj2 tops_named)). Qed.
End QA3.
Module QAB.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcL Qgf Qll QzV QaR QbZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk Qx0 QA3 QtT Qrf QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
  Definition witness_params:=match FLOOKUP Yi(strlit "mpt_from_witness")with Some(ps,_)=>ps|None=>[]end.
Lemma witness_decl:FLOOKUP Yi(strlit "mpt_from_witness")=Some(witness_params,(Yh guestFn_mpt_from_witness,One)).
Proof. vm_compute;reflexivity. Qed.
Definition root_layers:list(mlstring*N):=(strlit "mpt_from_witness",YWL)::trie_tops++trie_layers.
Lemma root_layers_covered:Y3k root_layers.
Proof. exact(YRp _ _ _ _ _ _ trie_env_covered witness_decl(YkOS)). Qed.
Definition paid_root_price:N:=Eval vm_compute in match heap_root_calc table_limit set_price(over root_layers)YWL with Some n=>n|None=>0 end.
Lemma paid_root_checked:heap_root_calc table_limit set_price(over root_layers)YWL=Some paid_root_price/\dead_cost replay<=paid_root_price.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque heap_root_calc set_price over YWL paid_root_price root_layers.
Theorem paid_root_phase:phase_ok StateRoot paid_root_price.
Proof.
refine(Ybk _ _ _(Yad _ _ YkML(Yad _ _ root_layers_covered(YkOS)))).
intros input ctxt s0 k(Counts&Env&Bw)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaS in Work;exact(N.le_trans _ _ _(YkMJ _ _ en j Z Work)(proj2 paid_root_checked)).
- refine(heap_root_paid replay en table_limit set_price YWL(over root_layers)_(Counts en At _)_ _ _(proj1 paid_root_checked)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
Qed.
End QAB.
Module QdKT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QrZ QtJ Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1 Qa1B Qa1A Qa19 Qa1C QaO Qa6.
  Corollary paid_list_node {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ (YaHR t out next fp sp top fs \/exists f,w2n hp+8*(Ya9x f+2)<=w2n next/\ YaHM t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YaHP s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)as[Br|(u&final&Frame&Mu&A&Src&Size&G&Mem&Pair)].
- exists(Yab(Yab hp(n2w 272)) (n2w 176));split;[|right;exists(BranchFrame 0);split;[cbn[Ya9x]|exact Br]];destruct O as(_&Heap&_);change(w2n hp<=2952790016)in Heap;pose proof(YaHT hp 272 ltac:(change(w2n hp+272+7<18446744073709551616);lia))as H1;pose proof(YaHT(Yab hp(n2w 272))176 ltac:(change(w2n(Yab hp(n2w 272))+176+7<18446744073709551616);lia))as H2;lia.
- destruct Frame as(Room&Pu&Ou&_&High).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YFZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n(Yab hp(n2w 32)))).
{ apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply High,Low]. }
destruct(YaHS u final(Yab hp(n2w 32))fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)as(next&Rise& [Leaf|Ext]).
+exists next;split;[clear -Rise Room;lia|left];unfold YaHR,YaI in*;rewrite G,Mem;exact Leaf.
+exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame;split;[cbn[Ya9x];clear -Rise Room;lia|]];exact(YaHO final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
Definition paid_step_result {F} (t:state 64 F)out next fp sp top fs(hp:word 64) := (out=YaHX/\ YaI t next fp sp/\ YbA next fp sp/\ witness_chain(memory t) (w2n sp)scratchEnd top fs/\ branch_owners(memory t)top fs(w2n next)) \/YaHR t out next fp sp top fs \/exists f,w2n hp+8*(Ya9x f+2)<=w2n next/\ YaHM t out next fp sp fs top f.
Theorem paid_step_state {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG5 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:QtJ.framed s(set_locals ls(dec_clock entry))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHV _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
assert(Ch:witness_chain(memory body_entry) (w2n sp)scratchEnd top fs).
{ eapply(YFZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];apply High,B|exact Chain]. }
assert(Own:branch_owners(memory body_entry)top fs(w2n hp)).
{ apply(YaHF _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[B _];apply High,B]. }
destruct(YaHY _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(paid_list_node body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own(proj1 Src) (proj2 Src)List)as(next&Rise&Result).
exists next;split;[exact Rise|right];exact Result.
Qed.
Corollary paid_step_call {F} args pc ls rt(s t:state 64 F)hp fp sp top fs out:lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->mapped s ->YaI s hp fp sp ->YbA hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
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
End QdKT.
Module QdKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z QgE Qa0X QaB Qa18 Qa6 Qa1D QdKT.
Definition residual(hp:word 64):N:=(2952790016-w2n hp)/8.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+8*(Ya9x f+2)<=w2n next ->YoQ(residual next) (f::fs)2<YoQ(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold YoQ,residual;cbn[chain_work];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s Ybw root ->Ya s YeS(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yiy,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaI t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybw root' /\ Ya t YeS(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHC t mode hp') /\ YoQ(residual hp')fs' mode<YoQ(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybw root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaI z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeS(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycy;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold YoQ,residual;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaI u next fp q);unfold YaI;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycy;[discriminate|exact Top']|split;[apply Ycy;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdKU.
Module QdKV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8u Q9h.
Import Ast.
Import Parameters.
Import Qa10 QbB Qa1I Qa1E QgE Qa0X Qa19 QfR Qa1J QdKU.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaI s hp fp sp/\ rank=residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysi s hp fp sp root fs mode/\ rank=YoQ(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysi s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yiy,s)=(None,t) ->exists rank,rank<YoQ(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFv s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHt s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(YoQ(residual hp)frames mode);split;[exact Rank|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHp in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Ysi s hp fp sp root fs mode ->evaluate(snd Yiy,s)=(None,t) ->exists rank,rank<YoQ(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHH s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(YoQ(residual next) (f::fs)mode);split;[unfold YoQ,residual in*;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists(residual hp);split;[unfold YoQ;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG3 s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHj s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(YoQ(residual(Yab hp(n2w 56)))fs 0);split;[unfold YoQ,residual in*;lia|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysi;repeat first[assumption|split].
Qed.
End QdKV.
Module QdKW.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qaz QbZ QaR Qap Qc6 QcM.
Open Scope N_scope.
  Theorem Yke7 {F} C g body(inv:state 64 F ->N ->Prop)price(bound:forall s n,inv s n ->C*room s<=n) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall j,source_work YE body(dec_clock s)=Some j ->match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ YE(While g body)+j+m<=n|_=>j+owed C r u<=n+price end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work YE(While g body)s=Some k ->k+owed C r t<=YE(While g body) +price+n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W;pose proof(bound s n I)as B0.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;injection W as<-;cbn[owed resumes]in*;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection E as<- <-;injection W as<-;cbn[owed resumes]in*;lia|].
destruct(clock s=?0)eqn:Ck;[injection E as<- <-;injection W as<-;cbn[owed resumes]in*;lia|apply N.eqb_neq in Ck].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(YaC YE body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaS,J in W.
destruct res as[res|];[destruct res|];cbn[Yku]in W;try solve[injection E as<- <-;injection W as<-;cbn[owed resumes]in*;lia].
all:destruct next as(m&smaller&next&Paid);destruct(YaC YE(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;cbn[owed resumes]in*;lia.
Qed.
End QdKW.
Module QdKX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QgE Qa0X Qa0Y QfR Qa1J Qbt Qap Qaz QdKV QdKU QdKW QcM Qc6.
Lemma scan_floor:floor_ok(snd Yiy)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb9 F YE(snd Yiy)price.
Hypothesis Fits:YE witness_scan+price<=8*C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(8*n+8).
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
rewrite(YvV s hp H(proj2 B));apply N.mul_le_mono_l.
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold YoQ,residual;lia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YE witness_scan s=Some k ->k+owed C r t<=YE witness_scan+price+n.
Proof.
intros Start E Nt W.
refine(Yke7 C _ _ funded_inv price bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YeB _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
assert(Exit:j+owed C res u<=bank(YoQ(residual hp)frames mode)+price).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHv _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
exists(bank d);fold witness_scan;split;[unfold bank;nia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*unfold bank;nia.
Qed.
End Funding.
End QdKX.
Module Qyd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QgE Qa0X Qa0Y QfR Qa1J Qbt Qap Qaz Qbf QdKV QdKU QcM Qc6.
Import panProps.
Import QdKX QbZ.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->Yd8 C(set_var key v s)q n) ->Yd8 C s(Dec key sh e q) (YE(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaS in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaC YE q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YE(Dec key sh e q)+j+owed C o z<=YE(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:Yd8 C s p a ->Yd8 C s(Seq p(panLang.Return e)) (1+(a+YE(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaS in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaS in W;destruct(YaC YE p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YE(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YE(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YE(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QtT QdIm.
Definition witness_rate:N:=87000000000000.
Definition body_allowance C:=YE witness_scan+decoder_row+24*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaI s hp fp sp ->YbA hp fp sp ->Yd8 C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb9 F YE(snd Yiy)decoder_row)by exact(Yeg _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:YE witness_scan+decoder_row<=8*C/\ 0<C).
{ assert(A:YE witness_scan+decoder_row<=688454782106540)by(vm_compute;discriminate);unfold witness_rate in Big;lia. }
assert(Goal:forall b,Yd8 C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->Yd8 C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yd8 _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(YoQ(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysi;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybw(n2w 0) /\ Ya entry YeS(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(YoQ(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(YvV s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold bank,YoQ,residual,body_allowance in*;cbn[chain_work]in L;nia.
- exact(fun R=>proj2(YeB witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YE ?p] =>let x:=eval vm_compute in(YE p)in change(YE p)with x end;lia.
Qed.
End Qyd.
Module QdKY.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcE Qaw Qb7.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qci Qar QcM Qyd QcK QcL Qdk.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>Yby C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yli scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdKY.
Module QBt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QfR QbQ QcM.
Import panProps.
Import QbZ QfH QdIm Qyd.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaN capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdKY QcK QcL QJ QG.
Definition from_base:N:=2782625228137968.
Definition decode_base:N:=2782625228137862.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",2776454782106673);(strlit "_decode_witness_node_mpt",2776454782106640); (core_name,2776454782106619)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>Ycq witness_rate QG.entry_call(set_clock k s0) (Ybp funded_prices)).
Proof.
refine(Ybk _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(YkVx witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydz;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YzF.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QBt.
Module QAi.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcE Qaw Qb7.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qci Qar QcM Qyd QcK QcL Qdk.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QBt QAB QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->Yd8 C s mpt_in from_base).
Proof.
intro Big;refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yli mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices _ _ _ _ from_base witness_decl eq_refl u Site Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L&G).
split;[|exact G].
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeB mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End QAi.
Module QdKZ.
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
Import QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ QuK Qqo Qi2 Qe4 QCo Qpu.
Local Opaque root_lookup.
Import QJ Qe9 Qap QaO Qhz QaR Qpu.
Local Opaque root_lookup.
  Import Qc6 QcM.
Section Bind.
Context {F:Type}.
Variable C:N.
Lemma Yke8 key sh f args q(s:state 64 F)a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->Yd8 C(set_locals ls(dec_clock s))body a) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays C u q b) ->mapped s ->pays C s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[Qc6.left owed resumes]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[Qc6.left owed resumes]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Cost _ _ _ En _ _ _ B Good J)as(Paid&_);change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[Qc6.left owed resumes]in*;lia].
cbn[owed resumes]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[Qc6.left owed resumes]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[Qc6.left _ ?o ?u]=>assert(Lf:Qc6.left C o u=Qc6.left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
End Bind.
End QdKZ.
Module QdKa.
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
Import QT Qap QQ QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo Qll QJ Qe9 Qap Qhz QaR QmF Qpu Qc6.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdKZ QBk QcM QAi QBt QAB QDw.
Lemma mpt_code:YTU "mpt_from_witness" mpt_in.
Proof. unfold YTU;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)Yte)).
Definition funding_tail:=YkLT 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)Yte=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YVU,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=YE funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYY root start L.
Hypothesis Env:Yh1 root start callee.
Hypothesis Wit:YbY root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->Yd8 C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(Yke8 C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(Yxs _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
End QdKa.
Module QBu.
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
Import QT QQ QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo Qll QJ Qe9 Qhz QaR QmF Qpu Qc6.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBk QcM QAi QBt QAB QDw QdKa.
Definition Yke9 L c callee w:=bind(heap_quote c callee no_marks slot_row) (fun r=>bind(heap_quote c callee no_marks YkLa) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t))funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b))Yte) (fun r1=>bind(region_quote no_marks no_loops callee YCh) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YPE) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YYY root start L.
Hypothesis Env:Yh1 root start callee.
Hypothesis Wit:YbY root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->Yd8 C s mpt_in from_base.
Lemma funded_root_paid n:Yke9 L C callee w=Some n ->YbY root start replay n.
Proof.
intros Q;unfold Yke9 in Q.
pose proof(fun p m=>YMZ root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YVU(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact(quote_marks C root start callee Env no_marks _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _ _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start Yte r1).
{ refine(quote_marks C root start callee Env _ _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YMZ root start _ _ replay n Env _ Q);apply YRQ;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QBu.
Module QdKb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Qam Q9h.
Import Ast.
Import Parameters SourceSemantics.
Import QbB QfR Qa1J Qbt Qap QcM.
Import panProps.
Import QbZ.
Import extra.
Import QaB QcV QfC Qdx.
Import ast.
Import asm.
Import panLang.
Import lemmas.
Definition nonce_step:prog 64:= (Seq(Assign Local(strlit "nonce") (Op Or[(panLang.Shift Lsl(Var Local(strlit "nonce")) (panLang.Const(n2w 8))); (LoadByte(Op Add[(RField 1(Var Local(strlit "f0"))); (Var Local(strlit "i"))]))])) (Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))).
Definition YkeA:prog 64:= (Dec(strlit "pos")One(Op Sub[(Op Sub[(RField 2(Var Local(strlit "f1"))); (panLang.Const(n2w 1))]); (Var Local(strlit "i"))]) (Dec(strlit "lp")One(Op Add[(Var Local(strlit "acct_out")); (panLang.Const(n2w 8)); (Panop Mul[(panLang.Shift Lsr(Var Local(strlit "pos")) (panLang.Const(n2w 3))); (panLang.Const(n2w 8))])]) (Seq(Store(Var Local(strlit "lp")) (Op Or[(panLang.Load One(Var Local(strlit "lp"))); (panLang.Shift Lsl(LoadByte(Op Add[(RField 1(Var Local(strlit "f1"))); (Var Local(strlit "i"))])) (Panop Mul[(Op And[(Var Local(strlit "pos")); (panLang.Const(n2w 7))]); (panLang.Const(n2w 8))]))])) (Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))))).
Definition YkeB f:exp 64:=RField 1(Var Local(strlit f)).
Definition YkeC f:exp 64:=Op Add[YkeB f;Var Local(strlit "i")].
Definition YkeD {F} f(s:state 64 F):=match eval s(YkeC f)with Some(Val(Word w))=>Yxq w 1|_=>0 end.
Lemma YkeE {F} f(s:state 64 F):YkeD f s<=heapEnd-sourceBase.
Proof. unfold YkeD;destruct(eval s _)as[[[w]| |]|];try lia;unfold Yxq;lia. Qed.
Lemma YkeF {F} f(s:state 64 F)v:mapped s ->eval s(LoadByte(YkeC f))=Some v ->exists w,eval s(YkeC f)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros(_&M);cbn[eval];destruct(eval s(YkeC f))as[[[w]| |]|];try discriminate.
unfold mem_load_byte;destruct(memory s(byte_align w));destruct(classical_dec _)as[D|];try discriminate.
intros _;exists w;split;[reflexivity|apply Ya24;now rewrite<-M].
Qed.
Lemma YkeG {F} f p(s t:state 64 F)v:keeps_local(strlit f)p=true ->nested_stride(strlit "i")p=Some 1 ->mapped s ->evaluate(p,s)=(None,t) ->eval s(LoadByte(YkeC f))=Some v ->YkeD f t<YkeD f s.
Proof.
intros K S M Run Hit;destruct(YkeF f s v M Hit)as(w&A&B).
pose proof(YeN(strlit f)(p,s)K None t Run(or_introl eq_refl))as L;cbn[snd]in L.
assert(E:eval t(YkeB f)=eval s(YkeB f))by(cbn[YkeB eval];rewrite L;reflexivity).
unfold YkeD;rewrite A;cbn[YkeC eval extra.OPT_MMAP]in A|-*;rewrite E.
destruct(eval s(YkeB f))as[[[b]| |]|],(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:J;try discriminate A.
pose proof(Yhy _ _ _ S s i J)as Inc;rewrite Run in Inc;change(Ya t(strlit "i")(i+n2w 1)%w)in Inc;rewrite Inc.
change(Some(ValWord(b+(i+n2w 0))%w)=Some(ValWord w))in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
change(Yxq(b+(i+n2w 1+n2w 0))%w 1<Yxq(b+i)%w 1).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;apply Ya25;[lia|exact B].
Qed.
Lemma hit_or {F}(s:state 64 F)e addr v:eval s(Op Or[e;addr])=Some v ->exists w,eval s addr=Some w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e),(eval s addr);try discriminate;eauto.
Qed.
Lemma YkeH {F}(s:state 64 F)e addr amount v:eval s(Op Or[e;panLang.Shift Lsl addr amount])=Some v ->exists w,eval s addr=Some w.
Proof.
intro A;destruct(hit_or _ _ _ _ A)as(u&U).
cbn[eval]in U;destruct(eval s addr)as[[[a]| |]|];try discriminate;eauto.
Qed.
Lemma YkeI {F}(s t:state 64 F)p q:evaluate(Seq p q,s)=(None,t) ->exists u,evaluate(p,s)=(None,u).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u];[discriminate|eauto]. Qed.
Lemma YkeJ {F}(s t:state 64 F):mapped s ->evaluate(nonce_step,s)=(None,t) ->YkeD "f0" t<YkeD "f0" s.
Proof.
intros M Run;destruct(YkeI _ _ _ _ Run)as(u&U).
destruct(YcZ _ _ _ _ U)as(v&A&_).
destruct(hit_or _ _ _ _ A)as(w&Hit).
exact(YkeG "f0" nonce_step s t w eq_refl eq_refl M Run Hit).
Qed.
Lemma YkeK {F}(s t:state 64 F):mapped s ->evaluate(YkeA,s)=(None,t) ->YkeD "f1" t<YkeD "f1" s.
Proof.
intros M Run;destruct(YdW _ _ _ _ _ _ Run)as(x&u&_&U&_).
destruct(YdW _ _ _ _ _ _ U)as(y&z&_&Z&_).
destruct(YkeI _ _ _ _ Z)as(w&W).
destruct(Yuq _ _ _ _ W)as(v&A).
destruct(YkeH _ _ _ _ _ A)as(a&Hit).
refine(YkeG "f1" YkeA s t a eq_refl eq_refl M Run _).
change(eval(set_var(strlit "lp")y(set_var(strlit "pos")x s))(LoadByte(YkeC "f1"))=Some a)in Hit.
cbn[YkeC YkeB set_var set_locals eval extra.OPT_MMAP locals]in Hit|-*;rewrite !FLOOKUP_UPDATE in Hit;exact Hit.
Qed.
Definition YkeL:N:=(heapEnd-sourceBase+1)*200.
Lemma YkeM {F} f g p: (forall s t:state 64 F,mapped s ->evaluate(p,s)=(None,t) ->YkeD f t<YkeD f s) ->body_without_continue p=true ->@Yb9 F YE p 150 ->YE(While g p)<=50 -> @Yb9 F YE(While g p) (YE(While g p)+YkeL).
Proof.
intros D No Cost G s r t k M Run Nt Work.
eapply N.le_trans with(m:=YE(While g p)+(YE(While g p)+150)*(YkeD f s+1)).
2:{ unfold YkeL;pose proof(YkeE f s);nia. }
refine(Yn7 YE g p(fun u n=>mapped u/\ n=YkeD f u+1)150 _ _ _ _ _(conj M eq_refl)Run Nt _ Work).
intros z n v res u(Map& ->)_ _ _ B Good;split.
- intros j J;exact(Cost(dec_clock z)res u j Map B Good J).
- destruct res as[x|];[destruct x;try lia;exfalso;exact(YaHu _ No _ _ B)|].
exists(YkeD f u+1);split;[apply N.add_lt_mono_r;exact(D(dec_clock z)u Map B)|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
Qed.
End QdKb.
Module QBi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QfR Qbt Qap Qbf QbQ QcM Qc6.
Import panProps.
Import QbZ QdIm QdKb.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some YkeL.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaN capped_prices)leaf_body.
Definition leaf_cost:N:=1019722584046842.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=YkeA) ->@Yb9 F YE p 150.
Proof.
intros D.
assert(Q:exists n,Ydp(YaN capped_prices)p=Some n/\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n&Q&Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(Yeg _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Yb9 F YE leaf_body leaf_cost.
Proof.
refine(YBK _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply YkeM with(p:=nonce_step);[exact YkeJ|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply YkeM with(p:=YkeA);[exact YkeK|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End QBi.
Module QBd.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcL Qgf Qll QzV QaR QbZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk Qx0 QA3 QtT Qrf QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QAi Qyd QBu.
Lemma YkeN:witness_rate<=set_price.
Proof. vm_compute;discriminate. Qed.
Definition YkeO:N:=Eval vm_compute in match Yke9 table_limit set_price(over root_layers)YWL with Some n=>n|None=>0 end.
Lemma YkeP:Yke9 table_limit set_price(over root_layers)YWL=Some YkeO/\dead_cost replay<=YkeO.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Yke9 set_price over YWL YkeO root_layers.
Theorem YkeQ:phase_ok StateRoot YkeO.
Proof.
refine(Ybk _ _ _(Yad _ _ YkML(Yad _ _ root_layers_covered(Yad _ _ YkOS(funded_mpt _ YkeN))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaS in Work;exact(N.le_trans _ _ _(YkMJ _ _ en j Z Work)(proj2 YkeP)).
- refine(funded_root_paid replay en table_limit set_price YWL(over root_layers)_(Counts en At _)_ _ _ _(proj1 YkeP)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(reached_trans _ _ _ _ _ _ At As)).
Qed.
End QBd.
Module QBh.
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
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcL Qgf Qdk Qll QzV QaR QbZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk Qx0 QA3 QtT Qrf QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QAi QBu QBi QBd Qdk QfP Qx0.
Definition account_args:=match FLOOKUP Yi(strlit "decode_account_from_leaf")with Some(ps,_)=>ps|None=>[]end.
Lemma account_decl:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some(account_args,(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition account_seed:=(strlit "decode_account_from_leaf",leaf_cost)::root_layers.
Definition price_of m p:=match YmK(over m)2(Yh p)with Some k=>k|None=>0 end.
Definition optional_cost:=Eval vm_compute in price_of account_seed guestFn_ws_get_account_optional.
Definition root_cost:=Eval vm_compute in price_of((strlit "ws_get_account_optional",optional_cost)::account_seed)guestFn_ws_storage_root_of.
Definition account_layers:=[(strlit "ws_storage_root_of",root_cost);(strlit "ws_get_account_optional",optional_cost)].
Definition refreshed:=account_layers++account_seed.
Lemma account_prices_ok:Y3k refreshed.
Proof.
apply Ykbh;[|vm_compute;reflexivity].
refine(YRp _ _ _ _ _ _ root_layers_covered account_decl _).
refine(Ybk _ _ _ Ycw);intros input ctxt s0 k _;apply Ydz;exact account_price.
Qed.
Definition YkeR:N:=Eval vm_compute in match Yke9 table_limit QA3.set_price(over refreshed)YWL with Some n=>n|None=>0 end.
Lemma YkeS:Yke9 table_limit QA3.set_price(over refreshed)YWL=Some YkeR/\dead_cost replay<=YkeR.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Yke9 QA3.set_price over YWL YkeR refreshed.
Theorem YkeT:phase_ok StateRoot YkeR.
Proof.
refine(Ybk _ _ _(Yad _ _ YkML(Yad _ _ account_prices_ok(Yad _ _ YkOS(funded_mpt _ YkeN))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaS in Work;exact(N.le_trans _ _ _(YkMJ _ _ en j Z Work)(proj2 YkeS)).
- refine(funded_root_paid replay en table_limit QA3.set_price YWL(over refreshed)_(Counts en At _)_ _ _ _(proj1 YkeS)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(reached_trans _ _ _ _ _ _ At As)).
Qed.
End QBh.
Module QBE.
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
Import QaR Qe9 Qaz QbZ Qap QT QN QdY QhR Qs5 QsA Qkk Qbt.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtL.
Import Qpp QdIj.
Lemma Yc5p(p c:word 64):YrJ(p+c)%w ->w2n c<=Ykv(w2n p)0(w2n c) ->w2n c+1<=Ykv(w2n p)0(w2n c+1).
Proof.
intros M Bound;pose proof(YkO6 p c M);pose proof(YkO5(w2n p)0(w2n c)(w2n c+1)ltac:(lia)ltac:(lia));lia.
Qed.
Definition YkeU:N:=1000+200*Yhd.
Theorem YkeV F:@Yb9 F YE(Yh guestFn_u256_from_be)YkeU.
Proof.
refine(YqE F[(strlit "bswap64",Yfl 200)]40 _[strlit "p";strlit "n"]_ _ _).
{ apply specs_cons;[exact(Yhwx F)|apply specs_nil]. }
intros vs w Sh;destruct vs as[|a[|b[|? ?]]];try discriminate Sh;clear Sh.
destruct a as[[p]|?|? ?];[destruct b as[[n]|?|? ?]| |].
all:unfold guestFn_u256_from_be;walk;unfold YkeU in*;try solve[unfold after;lia].
all:apply(Ye1(fun l _ a=>exists c x3 x2 x1 x0:word 64,l=[(strlit "i",ValWord c);(strlit "l3",ValWord x3);(strlit "l2",ValWord x2);(strlit "l1",ValWord x1);(strlit "l0",ValWord x0);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=Ykv(w2n p)0(w2n c) /\a<=100+200*w2n c)); [eexists _,_,_,_,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia]|].
all:intros l w2 a(c&x3&x2&x1&x0& -> &Le&Co);pose proof(YkO4(w2n p)(w2n c)(Ykh p)(N.lt_le_incl _ _(Ykh c)));reduce;split;[unfold after;lia|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Ykh n);lia))).
all:walk;try solve[unfold after;lia].
all:assert(New:w2n c+1<=Ykv(w2n p)0(w2n c+1))by(apply Yc5p;assumption).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;unfold after;lia].
Qed.
End QBE.
Module QyQ.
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
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK QcL Qgf Qdk Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk Qx0 QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB Qyd QBu QBd Qdk Qx0 QBh QBt QfH QBE.
Definition limb_args:=match FLOOKUP Yi(strlit "u256_from_be")with Some(ps,_)=>ps|None=>[]end.
Lemma YkeW:FLOOKUP Yi(strlit "u256_from_be")=Some(limb_args,(Yh guestFn_u256_from_be,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YkeX:=(strlit "u256_from_be",YkeU)::refreshed.
Lemma YkeY:Y3k YkeX.
Proof.
refine(YRp _ _ _ _ _ _ account_prices_ok YkeW _).
refine(Ybk _ _ _ Ycw);intros input ctxt s0 k _;apply Ydz;apply YkeV.
Qed.
Definition YkeZ:=List.map strlit["ws_storage_trie";"ws_get_storage";"stor_lookup";"record_pre_state_read";"get_pre_tx_storage";"idx_start_storage"].
Definition ws_prices:=paid_table(over YkeX)funded_prices YkeZ.
Definition ws_layers:=[(strlit "idx_start_storage",5779068574797671);(strlit "get_pre_tx_storage",5710870954529063); (strlit "record_pre_state_read",51638118288557);(strlit "stor_lookup",2511725354439); (strlit "ws_get_storage",5656721110886042);(strlit "ws_storage_trie",2835519209103653)]++funded_prices.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>Ycq witness_rate QG.entry_call(set_clock k s0) (Ybp ws_layers)).
Proof.
refine(Ybk _ _ _(Yad _ _ YkeY funded_environment)).
intros input ctxt s0 k(E&R).
exact(YkVx witness_rate _ _ _ YkeZ E _ _ R ws_checked).
Qed.
End QyQ.
Module Qn1.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QN QT Qbf QbQ QdY Qfb QxI Qik Qga Qoe Qlx QbR.
Open Scope N_scope.
  Definition YoV:YoJ:=YkW1 YkYU.
Definition Ykea(m:mlstring ->option N)f n:bool:=match m(strlit f)with Some k=>k=?n|None=>false end.
Lemma YGc {F}:@Yds F(YaN YoV).
Proof. exact(YkW3 _(YkYY F)). Qed.
Lemma Ykeb {F} m f p n:@Yds F(YaN m) ->option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p ->Ykea(YaN m)f n=true ->@Yb9 F YE p n.
Proof.
intros E D Q;unfold Ykea in Q;destruct(YaN m(strlit f))as[k|]eqn:L;[|discriminate Q];apply N.eqb_eq in Q;subst k.
destruct(FLOOKUP Yi(strlit f))as[[ps[b sh]]|]eqn:T;[|discriminate D];injection D as<-;exact(E _ _ _ _ _ T L).
Qed.
Definition Ykec:N:=8762041851617.
Lemma recover_checked:Ykea(YaN YoV) "secp256k1_recover" Ykec=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  End Qn1.
Module Qxi.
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
Import Qbb Qao Qam Qa6 QuX Qab QbT.
Import QbR Qap Qaz QbZ Qbf QJ QQ Qbd FrameIterationWork QaF QfD QN QT QaR QfR QuN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yked {A} (a b:A):Some a=Some b ->a=b.
Proof. congruence. Qed.
Definition Ykee(table:mlstring->option N) (v:N):option N:=match Yge(n2w v:word 64)dispatcher with|Some(c,Some p)=>YiK c(Ydp table p) |Some(c,None)=>Some c|None=>None end.
Definition Y7c:list N:=Eval vm_compute in List.map N.of_nat(List.seq 0 256).
Definition listed(skip:list N)v:=List.existsb(N.eqb v)skip.
Fixpoint most_leaf table skip(vs:list N):option N:=match vs with| []=>Some 0|v::rest=>if listed skip v then most_leaf table skip rest else Yyi N.max(Ykee table v) (most_leaf table skip rest)end.
Definition round_quote table skip:=Yyi N.max(YiK 31(Ydp table Ybo)) (YiK 139(most_leaf table skip Y7c)).
Lemma Ykef(b:word 8):List.In(w2n b)Y7c.
Proof.
pose proof(w2n_lt b)as L;change(dimword 8)with 256 in L.
change Y7c with(List.map N.of_nat(List.seq 0 256));apply List.in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply List.in_seq;lia.
Qed.
  Definition YqT {F} (s t:state 64 F) (b:word 8)j:Prop:=exists pc,eval s(Ybb(strlit "ev")0)=Some pc/\eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ source_work YE dispatcher(YaY(Ybj(YaX s)pc) (w2w b))=Some j.
  Lemma Ykeg {F} f body(s z:state 64 F)r j:mapped s ->FLOOKUP Yi f=Some([],(body,One)) ->evaluate(Ykk f,s)=(r,z) ->r<>Some TimeOut ->source_work YE(Ykk f)s=Some j ->exists r' u h,evaluate(body,set_locals FEMPTY(dec_clock s))=(r',u) /\r'<>Some TimeOut/\ source_work YE body(set_locals FEMPTY(dec_clock s))=Some h/\j<=4+h.
Proof.
intros M Fn E Nt W;unfold Ykk in E,W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W;cbn[extra.OPT_MMAP]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E,W;cbn[evaluate_body extra.OPT_MMAP]in E,W.
rewrite(proj1 M),(Yxw _ _ Fn)in E,W.
destruct(clock s=?0)eqn:C in E,W;[injection E as<- _;contradiction|].
rewrite !fix_clock_evaluate in E,W.
destruct(evaluate(body,set_locals FEMPTY(dec_clock s)))as[r' u]eqn:B.
destruct(YaC YE body(set_locals FEMPTY(dec_clock s)))as(h&H).
exists r',u,h;split;[reflexivity|split;[intros ->;injection E as<- _;contradiction|split;[exact H|]]].
rewrite H in W.
assert(Ret:YE(panLang.Return(Const(n2w 0)):prog 64)<=2)by(vm_compute;discriminate).
destruct r' as[[| | | |v|tag ex|evt]|];try destruct(negb _);cbn beta iota in W;first[assert(1+(1+(h+0))=j)by exact(Yked _ _ W);lia|assert(1+((1+(h+0))+(YE(panLang.Return(Const(n2w 0)):prog 64)+0))=j)by exact(Yked _ _ W);lia].
Qed.
End Qxi.
Module QkI.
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
Import Qbb Qao Qa6 QuX Qab Qaz QkF QbZ Qbd QaR QfR QN QT Qbf QbQ.
Import FrameIterationWork QJ QrG.
Import QdY Qfb QxI Qik Qga QnZ Qoe Qlx Qn1 Qxi QbR QcK QcL Qgf.
Open Scope N_scope.
  Definition Ykeh:list mlstring:=List.map strlit[
"op_blobbasefee";"destroy_account";"modify_state_commit";"increment_nonce";"move_ether";"set_code";"create_finish";"run_precompile";"frame_prologue";"frame_start";"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_create2";"op_staticcall";"op_selfdestruct";"incorporate_child_on_success";"rollback_child_access";"op_dispatch";"finish_child";"frame_epilogue"].
Definition dispatch_name:mlstring:=strlit "op_dispatch".
Definition Ykei:list rng:=[(0,83);(84,84);(85,85);(86,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition Ykej(P:list(mlstring*N))f:=List.existsb(fun a=>Yd0 f(fst a))P.
Definition Yey:=all_loops trial_text YoV sharp_rows 40.
Definition Ykek(P:list(mlstring*N)) (w:YoJ)f:YoJ:=if Ykej P f then w else if Yd0 f dispatch_name then match YkVF(known w sharp_rows)Yey 40(strlit "op") (Yh guestFn_op_dispatch)Ykei with Some n=>w|+ (f,n)|None=>w end else YkVG Yey sharp_rows 40 w f.
Definition YDV(P:list(mlstring*N)):YoJ:=List.fold_left(fun m a=>m|+ (fst a,snd a))P YoV.
Definition YbW P:YoJ:=List.fold_left(Ykek P)Ykeh(YDV P).
Definition round_price P:option N:=Ydp(YaN(YbW P))YR.
Definition Ya0 {F} root(start:state 64 F) (a:mlstring*N):Prop:=forall ps p sh,FLOOKUP Yi(fst a)=Some(ps,(p,sh)) ->YbY root start p(snd a).
Lemma Ykel:covers 0 Ykei=true. Proof. reflexivity. Qed.
Lemma YSC:FLOOKUP Yi dispatch_name=Some([(strlit "op",One)],(Yh guestFn_op_dispatch,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykem a b:Yd0 a b=true ->a=b.
Proof. intro H;destruct(Ydr a b)as[E|E];[exact E|discriminate H]. Qed.
Lemma put_given {F} root(start:state 64 F)m a:Yh1 root start(YaN m) ->Ya0 root start a ->Yh1 root start(YaN(m|+ (fst a,snd a))).
Proof.
intros E G f ps p sh n D Q;unfold YaN in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[<-|Dif];[injection Q as<-;exact(G _ _ _ D)|exact(E _ _ _ _ _ D Q)].
Qed.
Definition insideb(a:rng)n:bool:=andb(fst a<=?n) (n<=?snd a).
Lemma YSS a n:insideb a n=true ->inside a n.
Proof. intro H;apply andb_true_iff in H as[A B];apply N.leb_le in A;apply N.leb_le in B;apply inside_of;split;assumption. Qed.
Local Opaque evaluate Yi source_work YaN YkYU sharp_rows YkW1.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Yken:YkVC Yey F.
Proof. exact(all_loops_ok F _ 40 _ _(trial_text_ok F)YGc(YP5 F)). Qed.
Lemma YMC P:List.Forall(Ya0 root start)P ->Yh1 root start(YaN(YDV P)).
Proof.
unfold YDV;assert(E:Yh1 root start(YaN YoV))by(intros f ps p sh n D Q;apply Ydz;exact(YGc _ _ _ _ _ D Q)).
revert E;generalize YoV as m;induction P as[|a r IH];intros m E G;[exact E|inversion G as[|? ? Ga Gr];subst;cbn[List.fold_left]].
exact(IH _(put_given root start m a E Ga)Gr).
Qed.
Lemma Y0W P w f:Yh1 root start(YaN w) ->Yh1 root start(YaN(Ykek P w f)).
Proof.
intro E;unfold Ykek;destruct(Ykej P f);[exact E|];destruct(Yd0 f dispatch_name)eqn:N0.
- apply Ykem in N0;subst f;destruct(YkVF _ _ _ _ _ _)as[n|]eqn:Q;[|exact E].
refine(Y4s root start w _ _ _ _ n E YSC _).
exact(split_body root start YoV Yey YGc Yken sharp_rows w 40 _ _ _ n(YP5 F)E Ykel Q).
- exact(YkVI root start YoV Yey YGc Yken sharp_rows 40 w f(YP5 F)E).
Qed.
Theorem YEk P:List.Forall(Ya0 root start)P ->Yh1 root start(YaN(YbW P)).
Proof.
intro G;unfold YbW;apply(YkVH(Ykek P) (fun w=>Yh1 root start(YaN w)) (fun w f=>Y0W P w f)).
exact(YMC P G).
Qed.
Theorem Ykeo P n:List.Forall(Ya0 root start)P ->round_price P=Some n ->YbY root start YR n.
Proof. intros G Q;exact(YMW root start _ _(YEk P G)_ _(YSz _)Q). Qed.
  Definition split_quote P skip(rs:list rng):option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Y7c then match Ydp(YaN(YbW P))Ybo,YkVF(known(YbW P)sharp_rows)Yey 40(strlit "op")dispatcher rs with|Some f,Some m=>Some(N.max(31+f) (139+m))|_,_=>None end else None.
Definition Ykep P skip(rs:list rng):option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Y7c then option_map(N.add 139) (YkVF(known(YbW P)sharp_rows)Yey 40(strlit "op")dispatcher rs)else None.
    End Round.
  Definition Ykeq(P:list(mlstring*N)):Prop:=covered_starts(fun _ _ s0 k=>List.Forall(Ya0 QG.entry_call(set_clock k s0))P).
Theorem covered_table P:Ykeq P ->covered_starts(fun _ _ s0 k=>Yh1 QG.entry_call(set_clock k s0) (YaN(YbW P))).
Proof. exact(Ybk _ _(fun _ _ s0 k G=>YEk QG.entry_call(set_clock k s0)P G)). Qed.
End QkI.
Module QdKc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qbo QJ Qak Qa5j Qa5k QU QT Qbf QbQ Qaz QbZ.
Open Scope N_scope.
Definition YXY:=Yh guestFn_set_delegation.
Definition Yker:=panLang.Load One(increment(strlit "te") (n2w 152)).
Definition Ykes:prog 64:=Seq YLC(panLang.Return(Const(n2w 0))).
Definition Yket:=Dec(strlit "n")One Yker(Dec(strlit "i")One(Const(n2w 0))Ykes).
Definition Ykeu:=before_mark(Yaez "n")YXY.
Definition prefix_cap:=39813036929749800234788689338144580399483.
Example prefix_price:Ydp(YaN Yaus)Ykeu=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YXY Yzo YLC evaluate source_work YaN Yaus.
End QdKc.
Module QZS.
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
Import QT.
Open Scope N_scope.
Import Qaz QbQ FrameIterationWork QJ QbZ.
Import Qa5j Qa5k QdKc QaM.
Local Opaque Yzo YLC evaluate source_work Yaus YaN.
Definition count_reads {F} root(start:state 64 F)n:=forall site count,reached root start Yket site ->eval site Yker=Some(ValWord count) ->w2n count<=n.
Definition no_loop(_:exp 64) (_:prog 64):option N:=None.
End QZS.
Module QHD.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbf QbQ QdY Qfb QxI Qik Qga Qoe Qlx Qn1 QbR.
Open Scope N_scope.
  Definition Ykev:list order:=[Do(Row 40 "u256_byte_length" [top]);Do(Sink 300 "u256_to_be_min");Do(Sink 300 "rlp_put_u256");Do(Sink 300 "recover_authority");Do(Sink 300 "get_code");Do(Sink 300 "get_pre_state_account");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "validate_authorization_checks");Do(Sink 300 "account_exists")].
Definition Ykew:list string:=["u256_to_be_min";"rlp_put_u256";"recover_authority";"get_code";"get_pre_state_account";"is_valid_delegation";"validate_authorization_checks";"account_exists"].
Definition signed:state2:=List.fold_left(YkWL trial_text)Ykev(YoV,sharp_rows).
Definition Ykex:list N:=Eval vm_compute in List.map(fun f=>match YaN(fst signed) (strlit f)with Some n=>n|None=>0 end)Ykew.
Definition Ykey:list(mlstring*N):=List.combine(List.map strlit Ykew)Ykex.
Lemma Ykez:List.forallb(Y8G(YaN(fst signed)))Ykey=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykev YoV sharp_rows.
Lemma Ykf0 F:good F signed.
Proof. unfold signed;apply(YkWN F _ _ _(trial_text_ok F));split;[exact YGc|exact(YP5 F)]. Qed.
Theorem Ykf1 F:List.Forall(@YPU F)Ykey.
Proof.
pose proof(proj1(Ykf0 F))as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)Ykez a Ia)as C;unfold Y8G in C.
destruct(YaN(fst signed) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition Ykf2:YoJ:=List.fold_left(fun m a=>m|+ (fst a,snd a))Ykey YoV.
Local Opaque YaN.
Theorem Ykf3 F:@Yds F(YaN Ykf2).
Proof.
unfold Ykf2;pose proof(@YGc F)as E;revert E;generalize YoV as m;generalize(Ykf1 F);generalize Ykey as l.
induction l as[|a l IH];intros G m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);destruct a as[f n];exact(YwX _ _ _ E Ga).
Qed.
  End QHD.
Module Qyz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcW QbR.
Import SourceSemantics.
Import QfC.
Import Qaz.
Import string.
Import mlstring.
Import Ast.
Import Qaz QT.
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
Import Qaz QbQ QbR FrameIterationWork QJ Qak QbZ.
Import Qa5j Qa5k QdKc QaM QU QmF QfC QZS QdY Qfb Qik Qga Qoe QdJH Qlx Qn1 QHD QkI Qgf.
Import list.
Import finite_map.
Import SourceSemantics.
  Local Opaque evaluate source_work.
Local Lemma signed_auth_guard {F} (s:state 64 F)i n w:Ya s(strlit "i")i ->Ya s(strlit "n")n ->eval s(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord w) ->w<>n2w 0 ->YeQ i<YeQ n.
Proof.
intros I N;cbn[eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs i)(Zs n));intros[= <-]NZ;[pose proof(signed_index_Z i);pose proof(signed_index_Z n);lia|contradiction].
Qed.
  Definition counted_price item n:=5+2+1+4+(4+item)*N.min n(QfC.Yj3 120)+2.
Local Opaque Yzo YLC evaluate source_work Yaus YaN.
Definition item_mark item n(p:prog 64):=if Yaez "n" p then Some(counted_price item n)else None.
  Definition Ykf4(m:YoJ):YoJ:=List.fold_left(fun m a=>m|+ (fst a,snd a))Ykey m.
Definition Ykf5 P:=Ykf4(YbW P).
Definition Ykf6 P:option N:=match cost(known(Ykf5 P)sharp_rows)Yey 40 Yzo[]with Some o=>Some(rc o)|None=>None end.
Definition Ykf7 P n:option N:=match Ykf6 P with None=>None|Some item=>region_quote(item_mark item n)no_loop(YaN(Ykf5 P))YXY end.
Local Opaque YoV sharp_rows Yey Yi.
Lemma Ykf8 {F} root(start:state 64 F)m:Yh1 root start(YaN m) ->Yh1 root start(YaN(Ykf4 m)).
Proof.
unfold Ykf4;generalize(Ykf1 F);generalize Ykey as l;intros l G;revert m;induction l as[|a l IH];intros m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply Ydz;exact(Ga ps p sh D).
Qed.
  End Qyz.
Module Q6q.
Import QEl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Open Scope N_scope.
Import QaMt Qaw QcE Qa4.
Import QfF QaH Qex Qa3 QQ QG QT QN QJ Qah QgV Qb7 QafE QD0 Q5p QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaql.
Local Opaque YcAA baselineSubmission YWt.
Import QDa.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qao QaG QaH QJ Qa4 QaR Qcu Qf2 Qld.
Open Scope N_scope.
Open Scope N_scope.
Import Qa4 QaR QaG Qcu Qao Qbq QaX QJ Qld QcIt QcK Qy8 QcL Qqm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qac QaMu QaY Qil Qbu QaP.
Import QZ QbZ Qao Qqm QcN Qfk Qabq Qau Qa2z Qab Qabs Qa8 QD0 Qd2M Qad Qaz Qap Qgf.
Open Scope N_scope.
  Theorem Ykf9:covered_starts(fun _ _ s0 k=>Yd64(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd YkLM)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv beta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs1 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydx5 input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQ8(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ).
}
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as[U0 P0].
destruct(YcDK QG.entry_call start 0 1 ltac:(lia)U0 P0)as(U1&P1).
assert(Frame:forall fin child,reached QG.entry_call start Qcu.finish_body fin ->QaG.YF fin child ->Qao.YH child).
{ intros fin child At Ev;destruct(YgN9 input ctxt s0 k 0 fin D Zero Records U1 P1 At(N.le_0_l _))as(actual&rec&E&_&Fr&_).
unfold QaG.YF in Ev,E;rewrite Ev in E;injection E as<-;exact Fr.
}
pose proof(YgNB input ctxt s0 k D Sites Frame(fun fin At=>Yhs2 input ctxt s0 k 0 fin D Records U1 P1 At(N.le_0_l _))Zero)as Rollback.
exact Rollback.
Qed.
Lemma YkfA {F}(s:state 64 F)hp r:YaR s hp r ->w2n(Y8(memory s)(Yq r)24)<=2^27.
Proof.
intros((_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_) &_).
destruct Layout as((A1&A2&A3) &_&_&Pc&_&_&_&_&_& (_&Cell) &_).
assert(E:Y8(memory s)(Yq r)24=pos)by(unfold Y8,Yl in*;rewrite Cell;reflexivity).
rewrite E;change(w2n Yy)with 2965299200 in A3||(let v:=eval vm_compute in(w2n Yy)in change(w2n Yy)with v in A3).
change(2^27)with 134217728;lia.
Qed.
Definition YkfB:N:=2^48.
Definition cut_rows_price size:=match Y0T size(2^27)with Some n=>n|None=>0 end.
Lemma YkfC:(Y0T 20(2^27)=Some(cut_rows_price 20) /\cut_rows_price 20<=YkfB) /\ Y0T 52(2^27)=Some(cut_rows_price 52) /\cut_rows_price 52<=YkfB.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma YkfD size a b x y:a<=b ->Y0T size a=Some x ->Y0T size b=Some y ->x<=y.
Proof.
intros L;unfold Y0T;destruct(Y9R _ _)as[p|];[|intro E;discriminate E].
intros E1 E2;change(Some(15+(7+(27+p))*a)=Some x)in E1;change(Some(15+(7+(27+p))*b)=Some y)in E2.
assert(X:x=15+(7+(27+p))*a)by congruence;assert(Y:y=15+(7+(27+p))*b)by congruence;rewrite X,Y.
apply(proj1(N.add_le_mono_l _ _ _));apply N.mul_le_mono_l;exact L.
Qed.
Lemma YkfE {F}(s:state 64 F)hp r saved:mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "n")saved ->YaR s hp r ->Yau r=20 \/Yau r=52 ->Qb4.Ybr s(Yh guestFn_htab_truncate)YkfB.
Proof.
intros M T N Row Size.
assert(Fit:Yau r+32<dimword 64)by(destruct Size as[-> | ->];vm_compute;reflexivity).
set(d:=w2n(Y8(memory s)(Yq r)24)-w2n saved).
assert(L:d<=2^27)by(pose proof(YkfA s hp r Row);unfold d;lia).
destruct YkfC as((Q1&B1) &Q2&B2).
assert(Q:exists bound,Y0T(Yau r)d=Some bound/\bound<=YkfB).
{ destruct Size as[-> | ->].
- destruct(Y0T 20 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkfD _ _ _ _ _ L X Q1);lia]|].
exfalso;unfold Y0T in X,Q1;destruct(Y9R _ _);discriminate.
- destruct(Y0T 52 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkfD _ _ _ _ _ L X Q2);lia]|].
exfalso;unfold Y0T in X,Q2;destruct(Y9R _ _);discriminate. }
destruct Q as(bound&Q&Le);intros x t k E Ok W.
pose proof(Yd5z s hp r saved bound M T N Row Fit Q x t k E Ok W);lia.
Qed.
Theorem YkfF {F}(start:state 64 F):mapped start ->Yd64 start ->YbY QG.entry_call start(Yh guestFn_htab_truncate)YkfB.
Proof.
intros Map Rows en x t k At _ E Ok W.
destruct(YcPf start en(proj1 Map)At)as(caller&child&ti&ni&Prefix&Here&Ch&_&_&Mem&T&N).
pose proof(path_mapped _ _ _ _ Map At)as Men.
destruct(Yjgs _ _ _ _ At)as(Da&Be);destruct(Yjgs _ _ _ _ Here)as(Da1&Be1).
assert(R:exists hp r,Yq r=Y8(memory caller)child ti/\YaR caller hp r/\(Yau r=20 \/Yau r=52)).
{ destruct Prefix as[(-> & -> &Site)|(-> & -> &s&Site&A)].
- destruct(Rows caller child Site Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
exists hp,account;auto.
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(Yig _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Site C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Site)as M.
destruct(YaC YE(YWp 168 264)s)as(j&J).
destruct(Yd63 s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd5l s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:Y8(memory caller)child 176=Y8(memory s)child 176)by(unfold Y8;f_equal;exact(Write _ Outside)).
exists hp,storage;rewrite Slot;auto. }
destruct R as(hp&r&Addr&Row&Size).
refine(YkfE en hp r(Y8(memory caller)child ni)Men _ N _ Size x t k E Ok W).
- rewrite Addr;exact T.
- exact(Yij caller en hp r Mem(eq_trans Da(eq_sym Da1))(eq_trans Be(eq_sym Be1))Row).
Qed.
Theorem YkfG:Yjy(Yh guestFn_htab_truncate)YkfB.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ykf9)).
intros input ctxt s0 k(D&Rows);unfold start_setup in D;refine(YkfF _ _ Rows).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
Qed.
End Q6q.
Module Q5v.
Import words.
Import lemmas.
Import asm.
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
Import QU Qab QcG QaM QaX QaE QaP Qw8 Qau Qng QaCn ProtectedGlobal QazW QbBw QazV Qap Qaz Qac.
Import QN QT QG QQ QJ Qe4 Qfy QcL Qgf QvS Qy4 QwR QXI.
Open Scope N_scope.
Import QN QT QG QQ QJ Qe4 Qfy QcL QvS Qy4 QwR QXI QdIu QdJ4 QdJ5 Qdk Qgf.
Open Scope N_scope.
Import QbY QdJ4 QdJ6 QdJC Qi2 Qbf FrameIterationWork QG.
Import QU QcG QQ QrJ Qng QbBy QaE QazV QazW QbBw ProtectedGlobal Qbt Qap Qaz QbZ QbQ.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition restore_list:list(mlstring*N):=[(strlit "htab_set",YhwV);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match Ydp(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:Ydp(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=27073245761285128199.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbO.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yi(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yi(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(YkSI++YkSG)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Yds F(listed restore_list).
Proof.
unfold restore_list;refine(YkSK _ _ _ _ _ _ _ set_declared YhwX).
refine(YkSK _ _ _ _ _ _ _ del_declared(YF8 _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed Ydp YhwV YaN.
Theorem set_loop_bound {F} (s t:state 64 F)r k:mapped s ->evaluate(YEF,s)=(r,t) ->r<>Some TimeOut ->source_work YE YEF s=Some k ->k<=4+(4+restore_pass)*YB2 s.
Proof.
intros M E Good W;refine(Yn7 YE journal_guard journal_body(fun st n=>mapped st/\n=YB2 st)restore_pass _(YB2 s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(Yeg _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<YB2 st).
{ destruct(Yaps st v Guard Nz)as(snap&len&S&L&Less);unfold YB2,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiD journal_body eq_refl(dec_clock st)u _ Run).
+exists(YB2 u);split;[exact(Yapt(dec_clock st)u v Map Guard Nz Run)|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:mapped s ->evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*YB2 s.
Proof.
intros M E Good W;change(evaluate(Seq YEF(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YE(Seq YEF(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaS in W;cbn[work_layer]in W;destruct(evaluate(YEF,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-YaS in W;destruct(YaC YE YEF s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*YB2 s);lia.
- rewrite<-YaS in W;destruct(YaC YE YEF s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*YB2 s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbO ->YB2 s<=YbO.
Proof. intros N Le;unfold YB2;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->YbY QG.entry_call start(Yh guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(YeZc before initial Decl)as(Count&Cap).
destruct(YeZX start(proj1 M)Count)with(p:=Yh guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfH9 start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfH1 start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:Yjy(Yh guestFn_state_restore)capped_restore_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.
End Q5v.
