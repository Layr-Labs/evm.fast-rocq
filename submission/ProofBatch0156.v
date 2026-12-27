From Candidate Require Import ProofBatch0008 ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0021 ProofBatch0030 ProofBatch0039 ProofBatch0040 ProofBatch0010 ProofBatch0016 ProofBatch0023 ProofBatch0020 ProofBatch0004 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0005 ProofBatch0066 ProofBatch0011 ProofBatch0001 ProofBatch0009 ProofBatch0029 ProofBatch0018 ProofBatch0013 ProofBatch0043 ProofBatch0060 ProofBatch0067 ProofBatch0068 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0037 ProofBatch0059 ProofBatch0038 ProofBatch0042 ProofBatch0069 ProofBatch0058 ProofBatch0028 ProofBatch0034 ProofBatch0054 ProofBatch0051 ProofBatch0024 ProofBatch0070 ProofBatch0015 ProofBatch0045 ProofBatch0046 ProofBatch0026 ProofBatch0019 ProofBatch0036 ProofBatch0149 ProofBatch0078 ProofBatch0073 ProofBatch0151 ProofBatch0063 ProofBatch0080 ProofBatch0052 ProofBatch0095 ProofBatch0119 ProofBatch0153 ProofBatch0155 ProofBatch0112 ProofBatch0053 ProofBatch0152 ProofBatch0035 ProofBatch0065 ProofBatch0017 ProofBatch0041 ProofBatch0075 ProofBatch0072 ProofBatch0136 ProofBatch0079 ProofBatch0137 ProofBatch0133 ProofBatch0114 ProofBatch0129 ProofBatch0076 ProofBatch0094 ProofBatch0125 ProofBatch0126 ProofBatch0104 ProofBatch0130 ProofBatch0103 ProofBatch0084 ProofBatch0061 ProofBatch0120 ProofBatch0124 ProofBatch0093 ProofBatch0062 ProofBatch0077 ProofBatch0105 ProofBatch0138 ProofBatch0132 ProofBatch0074 ProofBatch0146 ProofBatch0106 ProofBatch0025 ProofBatch0089 ProofBatch0150 ProofBatch0081 ProofBatch0087 ProofBatch0147 ProofBatch0088 ProofBatch0139 ProofBatch0056 ProofBatch0118 ProofBatch0082 ProofBatch0096 ProofBatch0102 ProofBatch0097 ProofBatch0091 ProofBatch0131 ProofBatch0123 ProofBatch0127 ProofBatch0116 ProofBatch0134 ProofBatch0140 ProofBatch0086 ProofBatch0111 ProofBatch0049 ProofBatch0064 ProofBatch0027 ProofBatch0099 ProofBatch0090 ProofBatch0083 ProofBatch0033 ProofBatch0092 ProofBatch0100 ProofBatch0101 ProofBatch0122 ProofBatch0098 ProofBatch0031 ProofBatch0032 ProofBatch0117 ProofBatch0121 ProofBatch0128 ProofBatch0135 ProofBatch0050 ProofBatch0141 ProofBatch0142 ProofBatch0144 ProofBatch0148.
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
From InitE.InitE Require SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel Parameters.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From Stdlib Require NArith List Lia Bool Relations ZArith.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.

Module Qawz.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).

 
 
Definition rows_cap:N:=3888119741.
Definition few (n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true (c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n /\w2n n<half.
Proof.
intros C G;apply word_test in G;destruct(N.lt_ge_cases (w2n n) half) as [L|H];[|rewrite signed_negative in G by assumption;discriminate G].
rewrite signed_less in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false (c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply word_test_not in G;destruct(N.lt_ge_cases (w2n n) half) as [L|H];[left|right;exact H].
rewrite signed_less in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step (d k e:word 64):inside d (w2n k*w2n e) ->0<w2n e ->inside (d+k*e)%w (w2n e) ->inside d ((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as [Z|[Lo Hi]].
- assert(Zk:w2n k=0) by nia;assert(Ek:(k*e)%w=n2w 0) by (unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0) in In;rewrite Zk;replace ((0+1)*w2n e) with (w2n e) by lia;exact In.
- destruct(N.eq_dec (w2n k) 0) as [Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0) by (unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0) in In;rewrite Zk;replace ((0+1)*w2n e) with (w2n e) by lia;exact In. }
assert(Ek:w2n (k*e)%w=w2n k*w2n e) by (unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change (dimword 64) with wrap;unfold domain_top,wrap in *;lia).
assert(Ed:w2n (d+k*e)%w=w2n d+w2n k*w2n e) by (rewrite sum_value;rewrite Ek;[reflexivity|unfold domain_top,wrap in *;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=2400*domain_size+10000.
Lemma prefix_price (d k e:word 64):inside d (w2n k*w2n e) ->0<w2n e ->turn_price (copy_steps (w2n e))*w2n k<=2320*domain_size /\copy_steps (w2n e)<=300+20*domain_size.
Proof.
intros P Pos;apply inside_size in P;unfold turn_price,step_price,copy_steps,gt_steps,domain_size in *.
split;[|lia];assert(w2n k<=w2n k*w2n e) by nia.
assert(20*N.min (w2n e) 31104957928*w2n k<=20*(w2n k*w2n e)) by nia.
nia.
Qed.
 
Definition far_state (base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,
l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base /\
(w2n lo<=w2n i<=w2n mid /\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j /\inside dst (w2n k*w2n e)) /\a<=h+turn_price m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+turn_price m*l+step_price m*(k-l) ->l<=k ->b<=a+m+gt_steps+90 ->b<=h+turn_price m*l+step_price m*(k+1-l).
Proof. intros A L B;replace (k+1-l) with (k-l+1) by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in *;lia. Qed.
Lemma turn_cost m h l a k:a<=h+turn_price m*l+step_price m*(k-l) ->l<=k ->a<=h+turn_price m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=turn_price m*(k-l)) by (apply N.mul_le_mono_r;unfold turn_price;lia).
assert(turn_price m*k=turn_price m*l+turn_price m*(k-l)) by (rewrite <-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+turn_price m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+turn_price m*k.
Proof.
intros A L B Hh;assert(turn_price m*(k-l)=step_price m*(k-l)+200*(k-l)) by (unfold turn_price;lia).
assert(turn_price m*k=turn_price m*l+turn_price m*(k-l)) by (rewrite <-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d (w2n ?k*w2n ?e),Pos:0<w2n ?e |- _=>
let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos) as [U V];
try match goal with Pd:_<=_+turn_price _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in *;unfold far_price,domain_size,gt_steps in *;lia end.
Ltac far_placed:=match goal with |- far_state _ _ ?d ?e _ _ _ _ _ ((_,panSem.Val (Word (?k+_)%w))::(_,panSem.Val (Word ?j'))::(_,panSem.Val (Word ?i'))::_) _ _=>
match goal with P:inside d (w2n k*w2n e),Pos:0<w2n e,In:copied _ _,Ek:w2n k+_=_+_ |- _=>
let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in *;lia));
try match i' with (?c+_)%w=>up1 c end;try match j' with (?c+_)%w=>up1 c end;
exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,gt_steps in *;lia]]]] end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=
apply(open_loop (far_state base m dst e L lo mid right h));
[first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in *;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in *;lia]]]]]
|repeat match goal with H:_<=_+turn_price m*_+step_price m*_ |- _=>clear H end;
let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in
intros ? ? ? (i & j & k & -> & ((? & ?) & (? & ?)) & (? & ?) & Co);unfold pass_env;reduce;split;[far_cost|split]].
Theorem far_goes (n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64) w:w2n n<half ->0<w2n W<=half ->0<w2n e ->
goes sort_table 40 pass_body (pass_env n W src (ValWord dst) (ValWord e) kind) w 0 (fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price /\l=pass_env n (W*n2w 2)%w (ValWord dst) src (ValWord e) kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold pass_env,sort_table;cbv beta iota delta [pass_body guestFn_sort_elems function_body panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(open_loop (fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::pass_env n W src (ValWord dst) (ValWord e) kind /\w2n L<=w2n n /\inside dst (w2n L*w2n e) /\a<=20+turn_price (copy_steps (w2n e))*w2n L)).
- exists (n2w 0);split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a (L & -> & Ln & InL & Co);unfold pass_env;reduce.
split;[far_cost|split;intro G].
+ less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in *;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in *;lia)).
all:try assert(S3:=sum_value (L+W)%w W ltac:(clamps;unfold half,wrap in *;lia)).
all:clamps.
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with (_::_::_::(_,panSem.Val (Word ?right))::(_,panSem.Val (Word ?mid))::_)=>
assert(O1:w2n L<w2n mid) by lia;assert(O2:w2n mid<=w2n right) by lia;assert(O3:w2n right<=w2n n) by lia;
clear S1 S2;try clear S3;far_loop (pass_env n W src (ValWord dst) (ValWord e) kind) (copy_steps (w2n e)) dst e L L mid right (20+60) end end.
all:idtac "A".
all:try(intro G2;apply both_tests in G2;destruct G2 as [G2 G3];rewrite signed_less in G2,G3 by (unfold half in *;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with |- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with (_::_::_::(_,panSem.Val (Word ?right))::(_,panSem.Val (Word ?mid))::_)=>
far_loop (pass_env n W src (ValWord dst) (ValWord e) kind) (copy_steps (w2n e)) dst e L L mid right (20+60+20) end end.
all:lazymatch goal with |- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as [G4|G4];[|exfalso;unfold half in *;lia]|unfold half in *;lia] end.
all:idtac "C".
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with (_::_::_::(_,panSem.Val (Word ?right))::(_,panSem.Val (Word ?mid))::_)=>
far_loop (pass_env n W src (ValWord dst) (ValWord e) kind) (copy_steps (w2n e)) dst e L mid mid right (20+60+20+20) end end.
all:lazymatch goal with |- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as [G4|G4];[|exfalso;unfold half in *;lia]|unfold half in *;lia] end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with |- exists L0:word 64,(_,panSem.Val (Word ?r))::_=_ /\_=>exists r;split;[reflexivity|split;[assumption|]] end;
match goal with Ek:w2n ?k+_=_+_,P:inside ?d (w2n ?k*_) |- inside ?d (w2n ?r*_) /\_=>assert(Er:w2n k=w2n r) by lia;rewrite <-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]] end].
+ walk;first[far_cost|reflexivity].
Qed.
End Qawz.

Module QaPw.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj Qawz Q8a QyE Qux.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Lemma next_prefix (d k e:word 64):inside d (w2n k*w2n e) ->inside (d+k*e)%w (w2n e) ->inside d ((w2n k+1)*w2n e).
Proof.
intros P In;destruct(N.eq_dec (w2n e) 0) as [Z|Z];[left;rewrite Z;lia|].
destruct P as [Zk|[Lo Hi]].
- assert(Z0:w2n k=0) by nia;assert(Ek:(k*e)%w=n2w 0) by (unfold word_mul;rewrite Z0;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0) in In;rewrite Z0;replace ((0+1)*w2n e) with (w2n e) by lia;exact In.
- destruct(N.eq_dec (w2n k) 0) as [Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0) by (unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0) in In;rewrite Zk;replace ((0+1)*w2n e) with (w2n e) by lia;exact In. }
assert(Ek:w2n (k*e)%w=w2n k*w2n e) by (unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change (dimword 64) with wrap;unfold domain_top,wrap in *;lia).
assert(Ed:w2n (d+k*e)%w=w2n d+w2n k*w2n e) by (rewrite sum_value;rewrite Ek;[reflexivity|unfold domain_top,wrap in *;lia]).
destruct In as [Q|[_ In]];[contradiction|];rewrite Ed in In;right;split;[exact Lo|lia].
Qed.
Lemma inside_cell c:ordinaryDomain c ->inside c 8.
Proof. intro H;right;exact(cell_in c H). Qed.
Lemma cell_rows (d c:word 64):inside d (w2n c*w2n (n2w 8:word 64)) ->w2n c<=rows_cap.
Proof. intro P;apply inside_size in P;change (w2n (n2w 8:word 64)) with 8 in P;unfold domain_size,rows_cap in *;lia. Qed.
Definition key_rows (v:panSem.v 64):Prop:=match v with panSem.RStruct [panSem.Val (Word _);panSem.Val (Word n)]=>few n|_=>False end.
Definition keys_price:N:=4000000000000.
Theorem htab_keys_spec F:spec_ok F (strlit "htab_keys") (priced (fun _=>keys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F [(strlit "alloc",_);(strlit "memcpy",_)] 20 _ _ _ (function_body guestFn_htab_keys));[tables;[exact(alloc_spec F)|exact(memcpy_spec F)]|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[t]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_htab_keys;walk;try solve[apply Hx;unfold keys_price;numbers;lia].
match goal with |- goes _ _ (While _ _) (_::(_,panSem.Val (Word ?ord))::(_,panSem.Val (Word ?ks))::(_,panSem.Val (Word ?out))::(_,panSem.Val (Word ?n))::(_,panSem.Val (Word ?st))::_) ?w1 _ _ _ _ _=>
apply(open_loop (fun l _ a=>exists c:word 64,l=[(strlit "i",ValWord c);(strlit "order",ValWord ord);(strlit "keys",ValWord ks);(strlit "out",ValWord out);(strlit "n",ValWord n);(strlit "stride",ValWord st);(strlit "t",ValWord t)] /\
(inside ord (w2n c*w2n (n2w 8:word 64)) /\inside out (w2n c*w2n st)) /\a<=200+(copy_steps (w2n st)+60)*w2n c));
[eexists;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[split;left;reflexivity|unfold after;lia]]|generalize ord ks out n st;clear w H H0 H1 H2 H3;clear dependent w1;intros od kb ou m sd] end.
intros l w2 a (c & -> & (Io & Iu) & Co).
assert(Rc:=cell_rows od c Io).
assert(Cu:(copy_steps (w2n sd)+60)*w2n c<=360*w2n c+20*domain_size).
{ apply inside_size in Iu;unfold copy_steps;assert(N.min (w2n sd) domain_size*w2n c<=w2n c*w2n sd) by nia;nia. }
assert(Cs:copy_steps (w2n sd)<=300+20*domain_size) by (unfold copy_steps;lia).
unfold rows_cap,keys_price,domain_size in *.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
- walk;try solve[apply Hx;unfold after;lia].
match goal with A:ordinaryDomain _,B:copied _ _ |- _=>assert(Io':=next_prefix od c (n2w 8) Io (inside_cell _ A));assert(Iu':=next_prefix ou c sd Iu B) end.
assert(E:=add_one c ltac:(unfold wrap;lia)).
exists (c+n2w 1)%w;split;[reflexivity|rewrite E;split;[split;assumption|]].
rewrite N.mul_add_distr_l,N.mul_1_r;unfold after;lia.
- apply signed_false in G;[|unfold half;lia].
walk;first[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|unfold key_rows,few,rows_cap,half in *;lia]].
Qed.
End QaPw.

Module QaRk.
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
Import QbB Qjt QaO QaF Qhm QT QN.
Import QkT QFo QuS QFB.
Import Qa5q QbJ5 QtU Qxo QafS QbUn Qb0u QbUo Qaw2.
Import QL3 Q5g QacH Qyj QdG QcG Q8M QaKj Q9s QJ QIO QU QaM QbFs Qchh QaB2 QaPG Qhh QgT Qf4 QQ Qb6r Qawz Q8a QaPw.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Section Far.
Context {F:Type}.
Theorem widths_far (s:state 64 F) n x (src dst e:word 64) kind:mapped s ->env_is s (pass_env n (width_word x) (ValWord src) (ValWord dst) (ValWord e) kind) ->w2n n<half ->x<=64 ->0<w2n e ->
Qf4.work_at s (QaB2.sort_loop QaB2.width_parts) (width_price far_price).
Proof.
intros M En Small Ex Pos r t k E Nt K.
set(R:=far_price).
set(inv:=fun (st:state 64 F) d=>mapped st /\exists y (a b:word 64),y<=64 /\env_is st (pass_env n (width_word y) (ValWord a) (ValWord b) (ValWord e) kind) /\d=65-y).
eapply N.le_trans with (m:=QaPG.row_cost QaB2.width_parts R (65-x));[|unfold width_price,QaPG.row_cost;nia].
eapply(ranked_fine_work statement_steps (fst QaB2.width_parts) (snd QaB2.width_parts) inv R);
[|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u (Map & y & a & b & Bound & Env & ->) G Nz Fuel Run Good.
destruct(guard_words _ _ G) as [Dw Dn].
assert(Hw:=env_word st _ (strlit "width") _ Env eq_refl Dw);assert(Hn:=env_word st _ (strlit "n") _ Env eq_refl Dn).
destruct(N.eq_dec y 64) as [->|Ne].
{ change(width_word 64) with (n2w 0:word 64) in Hw.
exfalso;apply Good;exact(active_zero_width (dec_clock st) u n bit res Hw Hn G Nz Run). }
destruct(source_work_total statement_steps (snd QaB2.width_parts) (dec_clock st)) as (h & Hh).
assert(Map':mapped (dec_clock st)) by exact Map.
assert(W0:=world_exists F (dec_clock st)).
pose proof(far_goes n (width_word y) (ValWord a) b e kind {|wm:=memory (dec_clock st);wg:=FLOOKUP (globals (dec_clock st))|} Small (width_value y ltac:(lia)) Pos) as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh) as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as <-;destruct res as [[]|];cbn [outcome] in Out;try exact Out;try contradiction.
+ destruct Out as (l' & w' & _ & _ & Q);exact Q.
+ destruct Out as (w' & _ & Q);exact Q.
+ destruct Out as (l' & w' & _ & _ & Q & _);exact Q.
- destruct res as [[]|];cbn [outcome] in Out;try contradiction;try lia.
destruct Out as (l' & w' & E' & _ & _ & ->).
exists (65-N.succ y);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map')|]].
exists (N.succ y),b,a;split;[lia|split;[rewrite <-next_width_word;exact E'|reflexivity]].
Qed.
End Far.
Lemma far_loop_price n (p src dst e:word 64) kind tmp aux mark w:w2n n<half ->0<w2n e ->
loop_price (fst QaB2.width_parts) (snd QaB2.width_parts)
[(strlit "width",ValWord (n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)] w
(width_price far_price).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s (pass_env n (width_word 0) (ValWord src) (ValWord dst) (ValWord e) kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold pass_env;cbn [assoc].
destruct(name_eqb_spec x (strlit "width")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "n")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "src")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "dst")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "esz")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "kind")) as [->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far (F:=G) s n 0 src dst e kind M En' Small ltac:(discriminate) Pos).
Qed.

Definition far_sort:N:=width_price far_price+copy_steps domain_size+1000.
Definition sort_need (vs:list (panSem.v 64)):Prop:=match vs with [_;_;panSem.Val (Word e);_;_]=>0<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",cost_only 100);(strlit "alloc",cost_only 100);(strlit "heap_release",cost_only 100);(strlit "bal_sort_gt",cost_only gt_steps);
(strlit "memcpy",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>copy_steps (w2n n)|_=>0 end) copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(mark_spec F)|exact(alloc_spec F)|exact(release_spec F)| |exact(memcpy_spec F)].
refine(cost_only_ok F (strlit "bal_sort_gt") _ _ _ _ _ (sort_gt_price (F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env (width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:=
[(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with |- goes _ _ _ (_::_::_::?base) _ _ _ _ _ _=>apply(open_loop (fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i & j & k & ->);reduce;split;[exact I|split;intro]] end.
Theorem sort_spec F:spec_ok F (strlit "sort_elems") (fun vs w kx kr=>sort_need vs /\priced (fun _=>far_sort) (fun _ _=>True) vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _ (function_body guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh [Pos [Hx Hr]].
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind [|tmp [|? ?]]]]]];try discriminate Sh;cbn [sort_need] in Pos.
assert(Fs:exists C,C=width_price far_price) by (eexists;reflexivity);destruct Fs as (C & EC).
assert(Hc:forall c,copy_steps c<=copy_steps domain_size) by (intro c;unfold copy_steps;lia).
unfold far_sort in Hx,Hr;rewrite <-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases (w2n n) half) as [Small|Large].
- apply(open_priced C (fun l _=>exists (x:word 64) y z,l=loop_env (ValWord x) y z (panSem.Val (Word w1)) (panSem.Val (Word w0)) p n e kind tmp)).
+ rewrite EC;apply far_loop_price;assumption.
+ intros h Hk;apply Hx;unfold after in *;lia.
+ eexists _,_,_;reflexivity.
+ intros l w2 b (x & y & z & ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
* walk.
match goal with |- goes _ _ _ (_::?base) _ _ _ _ _ _=>apply(open_loop (fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L & ->);reduce;split;[exact I|split;intro]] end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
* walk;repeat match goal with H:_<=copy_steps ?c |- _=>lazymatch c with domain_size=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
- apply(open_loop (fun l _ a=>l=loop_env (ValWord (n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0) p n e kind tmp /\a<=800)).
+ split;[reflexivity|unfold after;lia].
+ intros l w2 a (-> & Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
* exfalso;apply word_test in G;rewrite signed_negative in G by (assumption||(change (w2n (n2w 1:word 64)) with 1;unfold half;lia));discriminate G.
* walk;repeat match goal with H:_<=copy_steps ?c |- _=>lazymatch c with domain_size=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
Qed.
Definition skeys_price:N:=keys_price+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F (strlit "sorted_keys32") (priced (fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F [(strlit "htab_keys",_);(strlit "sort_elems",_)] 20 _ _ _ (function_body guestFn_sorted_keys32));[tables;[exact(htab_keys_spec F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[t]|?|? ?] [|tmp [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(0?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End QaRk.

Module QaSp.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition with_price (l:decname ->option N) f0 q:decname ->option N:=fun f=>if bool_decide (f=f0) then q else l f.
Definition body_of f:=match FLOOKUP guest_table f with Some (_,(b,_))=>b|None=>panLang.Skip end.
Lemma with_price_sound {F} l f0 q:@normal_env F l ->(forall n,q=Some n ->@fine_budget F statement_steps (body_of f0) n) ->@normal_env F (with_price l f0 q).
Proof.
intros E H f ps p sh n D;unfold with_price;destruct(bool_decide _) eqn:B;[|exact(E _ _ _ _ _ D)].
apply bool_decide_spec in B;subst f;intro Q;pose proof(H n Q) as R;unfold body_of in R;rewrite D in R;exact R.
Qed.
Lemma set_body:body_of (strlit "htab_set")=function_body guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Definition set_literal:N:=51638118288547.
Lemma set_literal_sound {F}:@fine_budget F statement_steps (function_body guestFn_htab_set) set_literal.
Proof. assert(E:htab_set_price=set_literal) by (vm_compute;reflexivity);rewrite <-E;exact htab_set_work. Qed.
Definition table_lookup:=with_price walk_lookup (strlit "htab_set") (Some set_literal).
Lemma table_lookup_sound {F}:@normal_env F table_lookup.
Proof. apply with_price_sound;[exact walk_lookup_sound|intros n [= <-];rewrite set_body;exact set_literal_sound]. Qed.
Definition ensure_price:N:=56906520540301.
Lemma ensure_checked:counted_quote table_lookup 2 (function_body guestFn_bal_ensure_account)=Some ensure_price.
Proof. vm_compute;reflexivity. Qed.
Definition ensure_lookup:=with_price table_lookup (strlit "bal_ensure_account") (Some ensure_price).
Lemma ensure_body:body_of (strlit "bal_ensure_account")=function_body guestFn_bal_ensure_account.
Proof. vm_compute;reflexivity. Qed.
Lemma ensure_lookup_sound {F}:@normal_env F ensure_lookup.
Proof. apply with_price_sound;[exact table_lookup_sound|intros n [= <-];rewrite ensure_body;exact(counted_quote_sound _ 2 table_lookup_sound _ _ ensure_checked)]. Qed.
Lemma counted_spec F f ps body sh k n:FLOOKUP guest_table f=Some (ps,(body,sh)) ->counted_quote ensure_lookup 2 body=Some k ->k<=n ->spec_ok F f (cost_only n).
Proof.
intros D Q L;eapply cost_only_ok;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _ (counted_quote_sound _ 2 ensure_lookup_sound _ _ Q s r t j M E Nt W) L).
Qed.
Ltac counted b:=eapply (counted_spec _ _ _ (function_body b));[found|found|vm_compute;discriminate].
Definition get_price:N:=2000000000000.
Theorem htab_get_spec F:spec_ok F (strlit "htab_get") (cost_only get_price).
Proof. counted guestFn_htab_get. Qed.
Theorem htab_has_spec F:spec_ok F (strlit "htab_has") (cost_only get_price).
Proof. counted guestFn_htab_has. Qed.


Theorem add_read_spec F:spec_ok F (strlit "add_storage_read") (cost_only 200000000000000).
Proof. counted guestFn_add_storage_read. Qed.
Theorem add_touched_spec F:spec_ok F (strlit "add_touched_account") (cost_only 100000000000000).
Proof. counted guestFn_add_touched_account. Qed.
End QaSp.

Module Qa1j.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=5000000000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=8000000000000000000000.
Definition account_cap:N:=account_base+2*account_rate*(domain_top+300).
Definition account_out (d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val (Word c)=>w2n d<domain_top /\1<=w2n c /\w2n d+w2n c<=domain_top+50 /\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=4852995536578124.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_affine n:copy_steps n<=300+20*n.
Proof. unfold copy_steps;lia. Qed.
Lemma string_affine n:string_steps n<=800+20*n.
Proof. unfold string_steps;lia. Qed.
Lemma string_cap n:string_steps n<=800+20*31104957928.
Proof. unfold string_steps,domain_size;lia. Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) string_put);
(strlit "rlp_encode_word",priced (fun _=>380) (fun vs v=>written 1 9 (dst_arg vs) v));
(strlit "rlp_put_u256",priced (fun _=>put_steps) (fun vs v=>written 1 41 (dst_arg vs) v));
(strlit "rlp_list_header_len",priced (fun _=>128) (fun _=>word_in 1 9));
(strlit "rlp_encode_list_header",priced (fun _=>390) (fun vs v=>written 1 9 (dst_arg vs) v));
(strlit "memcpy",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>copy_steps (w2n n)|_=>0 end) copied);
(strlit "heap_mark",cost_only 100);(strlit "heap_release",cost_only 100);
(strlit "sorted_keys32",priced (fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced (fun _=>keys_price) (fun _=>key_rows));
(strlit "htab_get",cost_only get_price);(strlit "htab_has",cost_only get_price);
(strlit "u256_from_be",priced from_be_steps (fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced (fun _=>far_sort) (fun _ _=>True) vs w kx kr)].
Lemma encode_table_ok F:@specs_ok F encode_table.
Proof.
unfold encode_table;tables;[exact(encode_bytes_spec F)|exact(encode_word_spec F)|exact(put_u256_spec F)|exact(list_header_len_spec F)|exact(encode_list_header_spec F)|exact(memcpy_spec F)
|exact(mark_spec F)|exact(release_spec F)|exact(sorted_keys_spec F)|exact(htab_keys_spec F)|exact(htab_get_spec F)|exact(htab_has_spec F)|exact(from_be_spec F)|exact(sort_spec F)].
Qed.
 
Definition near (x:word 64):Prop:=w2n x<=domain_top+100.
Lemma small_add (x:word 64) k:w2n x<=domain_top+1000 ->k<=1000 ->w2n (x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite literal_value;unfold wrap,domain_top in *;lia. Qed.
Lemma cursor_add (x y:word 64):w2n x<=domain_top+1000 ->w2n y<=domain_top+1000 ->w2n (x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,domain_top in *;lia. Qed.
 
Lemma close_list (b c h:word 64):w2n b<domain_top ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=domain_top+1000 ->
let l:=(c-(b+n2w 9))%w in inside (b+h)%w (w2n l) ->
w2n l=w2n c-w2n b-9 /\w2n (b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n (b+(h+l))%w<=domain_top+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold domain_top in *;lia) ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9) by (unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n (b+h)%w=w2n b+w2n h) by (apply cursor_add;unfold domain_top in *;lia).
assert(Es:w2n (h+l)%w=w2n h+w2n l) by (apply cursor_add;unfold domain_top in *;lia).
assert(Et:w2n (b+(h+l))%w=w2n b+(w2n h+w2n l)) by (rewrite <-Es;apply sum_value;rewrite Es;unfold wrap,domain_top in *;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as [Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape (v:panSem.v 64):shape_of v=Comb [One;One] ->exists a b:word 64,v=panSem.RStruct [panSem.Val (Word a);panSem.Val (Word b)].
Proof.
intro H;destruct v as [?|l|? ?];try discriminate H;cbn [shape_of] in H;injection H as H.
destruct l as [|x [|y [|? ?]]];try discriminate H;cbn [List.map MAP] in H;injection H as Hx Hy.
destruct x as [[a]|?|? ?];try discriminate Hx;destruct y as [[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
| H:shape_of ?v=Comb [One;One] |- _=>is_var v;apply pair_shape in H;destruct H as (? & ? & ->)
| H:key_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as [|?l|];try contradiction
| H:key_rows (panSem.RStruct ?l) |- _=>is_var l;destruct l as [|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change (few b) in H end.
Ltac picked:=match goal with |- context[EL 0 (?x::?l)]=>change (EL 0 (x::l)) with x;cbv beta iota| |- context[EL 1 (?x::?y::?l)]=>change (EL 1 (x::y::l)) with y;cbv beta iota end.
Ltac wstep:=first [exact I|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=4856995536578224.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
| H:written _ _ _ ?v |- _=>is_var v;unfold written,dst_arg in H;destruct H as (? & _)
| H:written _ _ _ _ |- _=>unfold written,dst_arg,word_in,panSem.ValWord in H;destruct H as (? & ? & ?)
| H:word_in _ _ _ |- _=>unfold word_in,panSem.ValWord in H;destruct H as (? & ?)
| H:string_put _ _ |- _=>unfold string_put in H;destruct H as (? & ? & ? & ? & ?)
| H:_<=string_steps ?x |- _=>pose proof(N.le_trans _ _ _ H (string_cap x));apply (fun G=>N.le_trans _ _ _ G (string_affine x)) in H
| H:_<=copy_steps ?x |- _=>apply (fun G=>N.le_trans _ _ _ G (copy_affine x)) in H end.
Ltac numerals:=rewrite ?skeys_literal in *;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,put_steps,get_price,keys_price,far_sort_cost,domain_top in *.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:string_steps (w2n (n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:from_be_steps [x;ValWord (n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles (p:prog 64):list (prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[] end.
Definition loop_at k p:=nth k (whiles p) panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k (function_body guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta [account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account function_body panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n (?x+n2w ?k)%w]=>rewrite (small_add x k) by (sums;unfold domain_top in *;lia)
| |- context[w2n (?x+?y)%w]=>rewrite (cursor_add x y) by (sums;unfold domain_top in *;lia) end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n (?c-(?b+n2w 9))%w |- _=>
let E:=fresh "Lp" in assert(E:w2n (c-(b+n2w 9))%w=w2n c-(w2n b+9)) by (rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with (_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_) by (sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption) ltac:(lia) ltac:(sums;lia) ltac:(sums;unfold domain_top in *;lia) In) as (L1 & L2 & L3);
try match c with (_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_) by (sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
| H:w2n (?x+n2w ?k)%w<_ |- _=>rewrite (small_add x k) in H by (sums;unfold domain_top in *;lia)
| H:w2n (?x+?y)%w<_ |- _=>rewrite (cursor_add x y) in H by (sums;unfold domain_top in *;lia) end.
Ltac norm_sum:=repeat match goal with H:?A<=domain_top+_ |- _=>match A with
| context[w2n (?x+n2w ?k)%w]=>rewrite (small_add x k) in H by (sums;unfold domain_top in *;lia)
| context[w2n (?x+?y)%w]=>rewrite (cursor_add x y) in H by (sums;unfold domain_top in *;lia) end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied [panSem.Val (Word (?b+?h)%w);_;panSem.Val (Word (?c-_)%w)] _ |- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=domain_top+9 |- _=>generalize dependent x;intros end;try payload.
End Qa1j.

Module Qa6x.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition row_read (t o:word 64) (w:world):Prop:=w2n (word_at w (t+n2w 24)%w)<=w2n o \/ordinaryDomain (word_at w (t+n2w 48)+o*n2w 8)%w.
Definition item_result (v:panSem.v 64):Prop:=exists a b c:word 64,v=panSem.RStruct [panSem.Val (Word a);panSem.Val (Word b);panSem.Val (Word c)].
Definition item_spec:spec:=fun vs w kx kr=>(forall k,k<=100 ->kx k) /\forall v k,k<=100 ->item_result v ->(match vs with [panSem.Val (Word t);panSem.Val (Word o)]=>row_read t o w|_=>True end) ->kr v w k.
Theorem item_ok F:spec_ok F (strlit "htab_item") item_spec.
Proof.
eapply(body_ok F [] 20 _ _ _ (function_body guestFn_htab_item));[exact specs_nil|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[t]|?|? ?] [|[[o]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_htab_item;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|eexists _,_,_;reflexivity|].
- left;match goal with H:_<>_ |- _=>apply word_test in H;cbn [word_cmp] in H;rewrite lower_iff in H end.
destruct(N.ltb_spec (w2n o) (w2n (word_at w (t+n2w 24)%w)));[discriminate|assumption].
- right;assumption.
Qed.
 
Definition laid (d:word 64) (k:N):Prop:=k=0 \/domain_low<=w2n d /\w2n d+24*(k-1)+8<=domain_top.
Lemma laid_step (d c:word 64):laid d (w2n c) ->w2n c<1000000000000 ->ordinaryDomain (d+c*n2w 24)%w ->laid d (w2n c+1).
Proof.
intros L Small A;apply cell_in in A.
assert(Ec:w2n (c*n2w 24)%w=w2n c*24) by (unfold word_mul;rewrite w2n_n2w;change (w2n (n2w 24:word 64)) with 24;apply N.mod_small;change (dimword 64) with wrap;unfold wrap;lia).
right;destruct L as [Z|[Lo Hi]].
- assert(E0:(c*n2w 24)%w=n2w 0) by (apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0) in A;rewrite Z;lia.
- assert(Es:w2n (d+c*n2w 24)%w=w2n d+w2n c*24) by (rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,domain_top in *;lia]).
rewrite Es in A;lia.
Qed.
Lemma laid_rows d k:laid d k ->k<=rows_cap.
Proof. unfold laid,domain_low,domain_top,rows_cap;lia. Qed.
End Qa6x.

Module QbcR.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j Qa6x.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out (dst_arg vs) v k ->kr v w' k.
Definition read_cost:N:=200000000000000.
Definition touch_cost:N:=100000000000000.
Definition list_table:specs:=[
(strlit "htab_item",item_spec);(strlit "add_storage_read",cost_only read_cost);(strlit "add_touched_account",cost_only touch_cost);(strlit "alloc",cost_only 100);
(strlit "htab_keys",priced (fun _=>keys_price) (fun _=>key_rows));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced (fun _=>far_sort) (fun _ _=>True) vs w kx kr);
(strlit "htab_get",cost_only get_price);(strlit "bal_encode_account",account_spec);
(strlit "rlp_list_header_len",priced (fun _=>128) (fun _=>word_in 1 9));
(strlit "rlp_encode_list_header",priced (fun _=>390) (fun vs v=>written 1 9 (dst_arg vs) v))].
Definition list_loop k:=loop_at k (function_body guestFn_build_block_access_list_rlp).
Ltac show_list:=cbv beta iota zeta delta [list_loop inner loop_at whiles List.app List.nth guestFn_build_block_access_list_rlp function_body panLang.body].
Ltac titem:=match goal with H:item_result ?v |- _=>is_var v;destruct H as (? & ? & ? & ->) end.
Ltac third:=match goal with |- context[EL 2 (?x::?y::?z::?l)]=>change (EL 2 (x::y::z::l)) with z;cbv beta iota end.
Ltac lwalk:=repeat first [third|match goal with |- item_spec _ _ _ _=>unfold item_spec;cbv beta iota | |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Lemma step_word (c:word 64):w2n c<half ->w2n (c+n2w 1)%w=w2n c+1.
Proof. intro H;apply add_one;unfold half,wrap in *;lia. Qed.
Definition scan_rate:N:=300000000000000.
 




Definition outer_env (addrs tmp ar i cap sr:panSem.v 64):env:=[(strlit "addrs",addrs);(strlit "tmp",tmp);(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)].
 
Theorem slot_sizes n t (ad m:panSem.v 64) total (va vt vr vi vc vs:panSem.v 64) w a (kx:N ->Prop) kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn ((strlit "j",ValWord j)::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs) w k) ->
goes list_table (Nat.add 20 n) (inner 0 (list_loop 2)) ((strlit "j",ValWord (n2w 0))::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::outer_env va vt vr vi vc vs) w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs /\
inside (word_at w (t+n2w 48)%w) (w2n j*w2n (n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0 (-> & j & total' & -> & In & Co);unfold list_table,outer_env;reduce.
pose proof(cell_rows _ _ In) as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(Qawz.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:row_read _ _ _ |- _=>destruct R as [R|R];[exfalso;lia|apply inside_cell in R;pose proof(next_prefix _ _ _ In R) as In'] end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Lemma field_add (d x y:word 64):(d+(x+y))%w=((d+y)+x)%w.
Proof. rewrite (proj1 WORD_ADD_COMM x y)||rewrite (WORD_ADD_COMM x y);rewrite ?WORD_ADD_ASSOC;reflexivity. Qed.
Theorem code_sizes n cp cnt (cl scap sc ad m:panSem.v 64) total j0 (va vt vr vi vc vs:panSem.v 64) w a (kx:N ->Prop) kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs) w' k) ->w2n j0=0 ->
goes list_table (Nat.add 20 n) (inner 1 (list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::outer_env va vt vr vi vc vs) w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs /\
laid (cp+n2w 16)%w (w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0 (j & total' & -> & In & Co);unfold list_table,outer_env;reduce.
pose proof(laid_rows _ _ In) as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(Qawz.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:ordinaryDomain (?c+(_+_))%w |- _=>rewrite field_add in R;pose proof(laid_step _ _ In ltac:(unfold rows_cap in *;lia) R) as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
End QbcR.

Module Qcq0.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition items_env (j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a (kx:N ->Prop) kb kn kr h:w2n r<=domain_top+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(domain_top+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=domain_top+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn (items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (inner 0 (account_loop 0)) (items_env (n2w 0) cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=domain_top+100 /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold domain_top in *;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0 (j & cs & w1 & -> & Fc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold item_rate,domain_top in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied [panSem.Val (Word (?b+?h)%w);_;panSem.Val (Word (?c-_)%w)] _ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qcq0.

Module QcHm.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j Qcq0.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition slots_env (i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 80 n) (account_loop 0) (slots_env (n2w 0) q0 w0 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(0?=40)=Lt) end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a0+4860000000000000) _ _ _ _ _).
* sums;unfold domain_top in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=domain_top+41) by (sums;unfold domain_top in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2 (try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcHm.

Module Qc3R.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j Qcq0 QcHm.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition tail_env (kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a (kx:N ->Prop) kb kn kr h:few cnt ->a<=h ->
(forall k,k<=h+read_rate*(rows_cap+1) ->kx k) ->
(forall i kept w' k,w2n kept<=rows_cap ->k<=h+10+read_rate*rows_cap ->
kn (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots (ValWord sc) mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 1) (tail_env (n2w 0) (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 (n2w 0) q slots (ValWord sc) mark w1 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots (ValWord sc) mark w1 p d ad acc tmp /\w2n kept<=w2n i<=rows_cap /\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;unfold rows_cap;split;lia].
- intros l0 w2 a0 (i & kept & -> & (Ki & Ic) & Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,rows_cap in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word ks);panSem.Val (Word cnt)]) with (panSem.Val (Word cnt)) in G;cbv beta iota in G.
apply signed_true in G;[destruct G as [G1 G2]|unfold rows_cap,half in *;lia].
assert(Ci:w2n i+1<=rows_cap) by (destruct Few;[lia|unfold half in *;lia]).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,get_price,rows_cap in *;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,rows_cap in *;lia));assert(Ek:=add_one kept ltac:(unfold wrap,rows_cap in *;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,get_price in *;split;lia].
+ apply Hn;[lia|unfold after,read_rate,rows_cap in *;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 2) (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold domain_top in *;lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qc3R.

Module QdG9.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j Qcq0 QcHm Qc3R.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)] end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in *;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header (d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<domain_top ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=domain_top+9 ->
inside (d+h)%w (w2n (np-(d+n2w 9))%w) ->
w2n (h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n (h+(np-(d+n2w 9)))%w<=domain_top+9.
Proof.
intros -> D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold domain_top in *;lia) ltac:(lia)).
destruct(close_list d np h D (conj H1 H9) ltac:(lia) ltac:(unfold domain_top in *;lia) In) as (El & Et & Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n (h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n (d+n2w 9)%w)) by (rewrite (cursor_add h (np-(d+n2w 9))%w) by (unfold domain_top in *;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia) ltac:(lia) In) as (E & T);apply Hr;unfold account_out;rewrite E in *.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<domain_top,Ep:w2n (?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied [panSem.Val (Word (?d+?h)%w);_;_] _,H1:1<=w2n ?h,H9:w2n ?h<=9 |- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:is_loop p=false ->goes T (Datatypes.S n) p e0 w a kx kb kn kr ->QuS.vc T (goes T n) p e0 w a kx kb kn kr.
Proof. destruct p;cbn [is_loop];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_ |- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64 |- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=domain_top+9 |- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=domain_top+9) by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9)) by (numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with |- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with (h:=a0) end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops (n:nat) (p:prog 64):prog 64:=match p with
| Seq (While _ _) q=>match n with O=>q|S n=>after_loops n q end
| Seq _ q=>after_loops n q | Dec _ _ _ q=>after_loops n q | DecCall _ _ _ _ q=>after_loops n q | _=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 5 (function_body guestFn_bal_encode_account)) in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 2 (function_body guestFn_bal_encode_account)) in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 1 (function_body guestFn_bal_encode_account)) in exact p).
Ltac joins_with G:=cbn [Nat.add] in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->w2n p+9<=w2n q<=domain_top+50 ->
a<=7776600000000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 60 n) codes_rest ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=domain_top+9 |- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n (np-(d+n2w 9))%w=w2n np-w2n st9) by (apply sub_value;change (w2n st9<=w2n np);lia);rewrite ?Ep in * end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->w2n p+9<=w2n q<=domain_top+50 ->
a<=7776310000000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 170 n) kept_rest (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
stage 7776400000000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7776500000000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7776600000000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof (codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr) as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change (d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdG9.

Module QbZi.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j Qcq0 QcHm Qc3R.
Import QdG9.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->
a<=7776300000000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 180 n) reads_rest (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof (kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr) as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change (d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w (kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200 (function_body guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in *.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w) in *.
match goal with P:string_put _ _ |- goes _ _ _ ((_,_)::(_,panSem.Val (Word (?p+_)%w))::(_,panSem.RStruct [panSem.Val (Word ?ks);panSem.Val (Word ?cnt)])::(_,panSem.Val (Word ?sc))::(_,panSem.Val (Word ?mark))::(_,panSem.Val (Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<domain_top /\w2n st9+1<=w2n p<=domain_top+31) by
(plain;split;[assumption|rewrite cursor_add by (unfold domain_top in *;lia);lia]);
assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9)) by (plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0 (Dt & Pt) Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:key_rows (panSem.RStruct [panSem.Val (Word ?x);panSem.Val (Word ?y)]) |- _=>assert(Few:few y) by exact K;clear K end.
eapply reads_goes with (h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,rows_cap in *;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7776300000000000000000+list_rate*(w2n pA-w2n st9)) by (clear Few;unfold read_rate,rows_cap in *;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof (reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr) as G;cbn [Nat.add] in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QbZi.

Module Qa6y.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j Qa6x QbcR.
Import QaTq QbZi.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)] end.

Definition size_rate:N:=6000000000000.
Theorem sizes_goes n x y total vt vr vc vs w a (kx:N ->Prop) kb kn kr h:few y ->a<=h ->
(forall k,k<=h+size_rate*(rows_cap+1) ->kx k) ->
(forall i total' w' k,k<=h+10+size_rate*rows_cap ->kn ((strlit "total",ValWord total')::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs) w' k) ->
goes list_table (Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord (n2w 0)) vc vs) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs /\w2n i<=rows_cap /\a0<=h+size_rate*w2n i)).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;unfold rows_cap;split;lia].
- intros l0 w2 a0 (i & total' & -> & Ir & Co);unfold list_table,outer_env;reduce.
split;[apply Hx;unfold after,size_rate,rows_cap in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word x);panSem.Val (Word y)]) with (panSem.Val (Word y)) in G;cbv beta iota in G.
destruct(Qawz.signed_true i _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Ir2:w2n i+1<=rows_cap) by (destruct Few;[lia|unfold half in *;lia]).
assert(Ei:=step_word i ltac:(unfold rows_cap,half in *;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes with (h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,size_rate,rows_cap,get_price in *;lia|] end.
intros j t2 k9 Ck;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes with (h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,size_rate,rows_cap,get_price in *;lia| |reflexivity] end.
intros j3 t3 w3 k8 Ck3;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,rows_cap,get_price in *;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,size_rate,get_price,rows_cap in *;split;lia].
+ apply Hn;unfold after,size_rate,rows_cap in *;lia.
Qed.
Definition account_turn:N:=8000000010000000000000.
Definition encode_cap:N:=account_turn*rows_cap+account_rate*(domain_top+100)+2*account_cap.
Definition encode_env (p buf total:word 64) (addrs vt vr vi vc vs:panSem.v 64):env:=(strlit "p",ValWord p)::(strlit "buf",ValWord buf)::(strlit "total",ValWord total)::outer_env addrs vt vr vi vc vs.
Theorem encode_goes n x y total buf p0 vt vr vc vs w a (kx:N ->Prop) kb kn kr h:few y ->a<=h ->
(forall k,k<=h+encode_cap ->kx k) ->
(forall i p w' k,k<=h+encode_cap ->kn (encode_env p buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs) w' k) ->
goes list_table (Nat.add 60 n) (list_loop 3) (encode_env p0 buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord (n2w 0)) vc vs) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i p:word 64,l0=encode_env p buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs /\w2n i<=rows_cap /\
(p=p0 \/w2n p0<=w2n p<=domain_top+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[unfold rows_cap;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0 (i & p & -> & Ir & Pp & Co);unfold list_table,encode_env,outer_env;reduce.
assert(Gap:w2n p-w2n p0<=domain_top+50) by (destruct Pp as [->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*rows_cap) by (apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word x);panSem.Val (Word y)]) with (panSem.Val (Word y)) in G;cbv beta iota in G.
destruct(Qawz.signed_true i _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Ir2:w2n i+1<=rows_cap) by (destruct Few;[lia|unfold half in *;lia]).
assert(Ei:=step_word i ltac:(unfold rows_cap,half in *;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _ |- _=>unfold account_out,dst_arg in O;first[is_var v;destruct v as [[?]|?|? ?];try contradiction|destruct O as (? & ? & ? & ?)] end.
all:try solve[apply Hx;unfold after,encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,domain_top in *;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,domain_top in *;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by (unfold domain_top in *;lia);split;[right;destruct Pp as [->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,domain_top in *;destruct Pp as [->|?];lia.
+ apply Hn;unfold after,encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia.
Qed.
Definition tail_cap:N:=32000000000000000000000000000000.
Ltac small_sums:=unfold encode_cap,after,far_sort_cost,size_rate,rows_cap,get_price,keys_price,encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia.
Definition list_tail:prog 64:=match function_body guestFn_build_block_access_list_rlp with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ t)))))))=>t|_=>panLang.Skip end.
Theorem tail_goes ar i cap sr w (kx:N ->Prop):(forall k,k<=tail_cap ->kx k) ->
goes list_table 150 list_tail [(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intro Hx;unfold tail_cap in Hx;unfold list_table;rewrite far_sort_literal.
cbv beta iota zeta delta [list_tail guestFn_build_block_access_list_rlp function_body panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
all:try needs.
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_goes with (h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;small_sums|] end.
intros iA tA wA kA CA;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_goes with (h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;small_sums|] end.
intros iB pB wB kB CB;unfold encode_env,outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;small_sums].
Qed.
Theorem account_ok F:spec_ok F (strlit "bal_encode_account") account_spec.
Proof.
eapply(body_ok F encode_table 200 _ _ _ (function_body guestFn_bal_encode_account));[exact(encode_table_ok F)|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
Theorem list_table_ok F:@QuS.specs_ok F list_table.
Proof.
unfold list_table;tables.
- exact(item_ok F).
- exact(add_read_spec F).
- exact(add_touched_spec F).
- exact(alloc_spec F).
- exact(htab_keys_spec F).
- exact(sort_spec F).
- exact(htab_get_spec F).
- exact(account_ok F).
- exact(list_header_len_spec F).
- exact(encode_list_header_spec F).
Qed.
Theorem tail_budget F:@fine_budget F statement_steps list_tail tail_cap.
Proof.
refine(abstract_budget list_table 150 _ [strlit "ar";strlit "i";strlit "cap";strlit "sr"] _ (list_table_ok F) _).
intros [|ar [|i [|cap [|sr [|? ?]]]]] w kx L Hx;try discriminate L;exact(tail_goes ar i cap sr w kx Hx).
Qed.
End Qa6y.

Module QbeM.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QZd Qcs QfG Qa0 QXn.
Import QY Qaj Qci QJJ Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpe QaeV.
Import QNY QOe.
Import QN8 Qafu Qo2 QN7.
Import alignment.
Import Qar Qb0 Qog QXS QAy QQP Qh4 QiX Qd1 Qef QaX QAA QfX Qh7.

Import Qfu Qo2 QKd.
Import Qqs QyP Qpe Qtj Qdw Qba QVC Qafd Qadc Qbw.
Import Qe4 Qg5 Qei QcO Qj1 QkP Qi8 QcE Qe7.
Import QwD QcS QaD Qad7 Qaf Qbz QG.
Import Qf1 QhF Qt2 QRc QaeI.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbG QqN QN4 QCn Qcf.
Import QQB QmO Qb9 QmB QNY QaeW QN7 QOe QQF.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN4 QqN.

Import Qei.
Import QaeX.
Import Qko Qg2 QdS QaN QlK Qog.



Import QZJ.

Import QaF QaO QqM Qj2 Qgy QdG Qm4 Qft QfZ QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgZ Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCe QFy Qa1 QgB Q0J QadS Qsk QiU QUv Qaat.
Import QUF Qh9 Qju QTt Qae9 QtQ Qf4 QlC QeN Qab5 QR1 Qrc.
Import QT3 QBq QTL QhM QVe QCz QUY QW8 QW9 QYI.
Import QD7 QTM QjW QRB QRt Q38 QkE Qjj Qadm Qab4 QXR.
Import QB4 Q1P QWy Qafn Qagf Qahb QsL QZl QagC Qahc QagU.
Import QahT Qage Qahg QJ7 QahV Qacl QahW QZS QoY Q2H.
Import QahU QahX QKh QGo QpA QkD QJo QIQ QJv.
Import Qp5 QJB Qtm QFe Qfq Qeb QHr QJk QJG Qn0 QJy QKc.
Import QaH QJ6 QgW Qaw Qa2 QHu QKE QJP QuZ Qabt.
Import QOD Q5L QafW QagE QagF QabR Qacm Qahz QOr QahA QafX.
Import Q47 Q0x QrC QMG QGj QRA QUN.
Import QM1 Qvj Qahh Qey Qjq Qain QahE Q8b QBD QEX.
Import Q7S Q52 QIk QNO Qah8 Qagg QahD QMH QMI.
Import QKT QM0 QNe QM5 Qlw Qwo QNV Qbi Q1B QagZ.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgd QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qkg Qgh QiK QjN Qkh.
Import Qki QjS QcQ QkR Qll Qrb Qbx QjB Qqh Qod.
Import QiS.
Import Q1S QHK.

Import Ql2.

Import QYJ Qajs QakE QCZ.
Import QvD.

Import Base.
Import Qi4 Qhz Qor QDe QHv QLI QLW QIU QcL Qeu QalC QaY.
Import Qcp QJb QLf QKJ QMk QNJ QaiV QI0 QHe Qkc Qgt.
Import QeT QdK Qay Q9J Qan QbX QAh QGf QaZ Qbm.
Import QalF QvD Ql2 Q1S.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qama Qab Qqa QQD Qd4 Qtk QbH Qbo ProtectedGlobal.
Import Qd0 Q4W Qao Qcv Q9p.
Import QaaV QTN Q3n Q82 Qmx Qaja Q0X Qaka Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSw QSF Qbh QuB Qem QaL QaS.
Import QwJ QbL QeC Qjg QlF.
Import QlH Q6O Qh2 QdK Qid.

Import QaeJ Qej.
Import list.

Import QadH.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayr QiB QtW QfF Qcw QG Qeu Qar Qtc Qdf QaDg QaBI QaDh Qse QhU QQ QeT Qd4.

Import Qavm.
Import Q9x QawY Qapz Qawv.
Import QaSn.
Import Qdv QaB QsQ QsB QjS QcQ.
Import Qh2 Q6O.
Import QayX QaTn.
Import QaOA.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZ1 QlH Qrf QvD Qwh Qpe Qfu QyP.
Import Qht QN8 QNY QN7 QOe Ql2 QHK Qam.

Import QaYE QaXh QaZ2 Qa3D Qfx QkK QcR Qat QaM.

Import Qa47 Qa48 Qac QkD QhI QaRv Qe4 Qb9 Qef QkT Qae Qad.


Import Qa6q QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbh.

Import Qbxa Qcg QbR Qcx Qay Qgg QgU QT.


Import QbAF QaOA QbEx QGG Qah QJ Qa6p.



Import QL3 Q5g QacH QaKj Qawz QaPw Q8a QaRk QaSp Qa1j Qa6x QbcR Qa6y.
Import QakD Qxo QtU QcG QaF QaO QgT.

Local Opaque source_work.
Local Abbreviation work_at:=(Qf4.work_at).
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Lemma tail_same:access_tail=list_tail.
Proof. reflexivity. Qed.
 
Definition scan_limit:N:=3932157.
Definition scan_cost:N:=10+scan_rate*(scan_limit+1).
Theorem short_scan n p src name (cap tab:word 64) w (kx:N ->Prop) kn:w2n cap<=scan_limit ->
(forall k,k<=scan_cost ->kx k) ->(forall l w' k,k<=scan_cost ->kn l w' k) ->
(p=list_loop 0 /\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1 /\src=strlit "ar" /\name=strlit "s2") ->
goes list_table (Nat.add 20 n) p [(strlit "i",ValWord (n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)] w 0 kx (fun _ _=>kx) kn (fun _ _=>kx).
Proof.
intros Small Hx Hn [(-> & -> & ->)|(-> & -> & ->)];show_list;cbn [Nat.add].
1:apply(open_loop (fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap /\a0<=scan_rate*w2n i)).
3:apply(open_loop (fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap /\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;lia].
all:intros l0 w2 a0 (i & -> & Ih & Co);unfold list_table;reduce;unfold scan_cost,scan_limit in *.
all:split;[apply Hx;unfold after,scan_rate in *;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in *;lia.
all:destruct(Qawz.signed_true i _ ltac:(unfold half;lia) G) as [G1 G2];assert(Ei:=step_word i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in *;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in *;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F) cap tab src:has_word s (strlit "i") (n2w 0) ->has_word s (strlit "cap") cap ->has_word s src tab ->
QuS.env_is s [(strlit "i",ValWord (n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold has_word in *.
destruct(name_eqb_spec x (strlit "i")) as [->|_];[congruence|destruct(name_eqb_spec x (strlit "cap")) as [->|_];[congruence|destruct(name_eqb_spec x src) as [->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F) cap tab:mapped s ->has_word s (strlit "i") (n2w 0) ->has_word s (strlit "cap") cap ->has_word s (strlit "sr") tab ->
w2n cap<=scan_limit ->work_at s read_loop scan_cost.
Proof.
intros M I C T L;change read_loop with (list_loop 0).
refine(QFB.goes_work F list_table 20 _ s _ _ (list_table_ok F) M (scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _ (strlit "s") cap tab w _ _ L (fun _ H=>H) (fun _ _ _ H=>H) (or_introl (conj eq_refl (conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F) cap tab:mapped s ->has_word s (strlit "i") (n2w 0) ->has_word s (strlit "cap") cap ->has_word s (strlit "ar") tab ->
w2n cap<=scan_limit ->work_at s touched_loop scan_cost.
Proof.
intros M I C T L;change touched_loop with (list_loop 1).
refine(QFB.goes_work F list_table 20 _ s _ _ (list_table_ok F) M (scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _ (strlit "s2") cap tab w _ _ L (fun _ H=>H) (fun _ _ _ H=>H) (or_intror (conj eq_refl (conj eq_refl eq_refl)))).
Qed.
Lemma dec_work {F} k sh e q (s:state 64 F) n:(forall v,eval s e=Some v ->work_at (set_var k v s) q n) ->work_at s (Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(fine_decl_at k sh e q s t r j n (fun v V u o h=>H v V o u h) E Nt W). Qed.
Lemma assign_work {F} k e (s:state 64 F):work_at s (Assign Local k e) (statement_steps (Assign Local k e)).
Proof. intros r t j _ _ W;rewrite source_work_unfold in W;cbn[work_layer] in W;change(Some(statement_steps(Assign Local k e)+0)=Some j) in W;injection W as <-;lia. Qed.
Lemma work_cast {F}(s:state 64 F) p a b:work_at s p a ->a=b ->work_at s p b.
Proof. intros H <-;exact H. Qed.
Local Definition sourceBase:N:=2701131776.
Definition scanned_cap:N:=2*scan_cost+tail_cap+28.
Theorem list_work {F}(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
builder_ready X en hp acc rows R out Q ->with_catalog X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
gas_cell en bs 8=Word(table_address r8) ->gas_cell en bs 24=Word(table_address r24) ->
instance_ready en hp r8 ->instance_ready en hp r24 ->table_bytes r8=20 ->table_bytes r24=52 ->
(forall b n,instance_segments r8 b n ->X b n /\Y b n) ->(forall b n,instance_segments r24 b n ->X b n /\Y b n) ->
gas_cell en (table_address r8) 24=Word c8 ->w2n c8<=scan_limit ->gas_cell en (table_address r24) 24=Word c24 ->w2n c24<=scan_limit ->
work_at en listbody scanned_cap.
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaC5.access_list_shape in *;unfold QaC5.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply work_cast.
apply dec_work;intros sr E1.
pose proof(QaC5.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(table_address r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaC5.one_shape _ _ _ E1)))as At1.
apply dec_work;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaC5.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(gas_cell en(table_address r24)24)=ValWord c24);refine(load_cell _ (strlit "sr") 24 _ _ _ E2);unfold has_word;looks;reflexivity. }
subst cp;apply dec_work;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as <-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(cataloging_frame X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:has_word s3(strlit "sr")(table_address r24))by(unfold s3,has_word;looks;reflexivity).
assert(P3:has_word s3(strlit "cap")c24)by(unfold s3,has_word;looks;reflexivity).
assert(I3:has_word s3(strlit "i")(n2w 0))by(unfold s3,has_word;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply seq_after_work;[exact(read_loop_work s3 c24 _ (proj1 Cat3) I3 P3 L3 L24)|intros s4 Lp1].
pose proof(catalog_read_loop X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(run_keeps_key _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaC5.second_part in *;apply dec_work;intros ar E5.
pose proof(QaC5.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:gas_cell s4 bs 8=gas_cell en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold contained_word.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as (Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(table_address r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaC5.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:gas_cell s4(table_address r8)24=Word c8).
{ rewrite<-V8;assert(Seg:instance_segments r8(table_address r8)88)by(unfold instance_segments,array_segments,table_segment;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold contained_word.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as (Bx & _).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(cataloging_frame X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:has_word s5(strlit "ar")(table_address r8))by(unfold s5,has_word;looks;reflexivity).
assert(H5:gas_cell s5(table_address r8)24=Word c8)by exact Head.
clearbody s5;apply seq_after_work;[apply assign_work|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply seq_after_work;[apply assign_work|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(assign_none _ _ _ _ A6)as(c6 & E6 & ->);destruct(assign_none _ _ _ _ A7)as(c7 & E7 & ->).
pose proof(load_cell _ (strlit "ar") 24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as <-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(cataloging_frame X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:has_word s7(strlit "ar")(table_address r8))by(unfold s7,has_word;looks;exact L5).
assert(P7:has_word s7(strlit "cap")c8)by(unfold s7,has_word;looks;reflexivity).
assert(I7:has_word s7(strlit "i")(n2w 0))by(unfold s7,has_word;looks;reflexivity).
clearbody s7;apply seq_after_work;[exact(touched_loop_work s7 c8 _ (proj1 Cat7) I7 P7 L7 L8)|intros s8 Lp2].
pose proof(catalog_touched_loop X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite tail_same;intros r t k;exact(tail_budget F s8 r t k (proj1 Cat8)).
vm_compute;reflexivity.
Qed.
End QbeM.

Module Qc3S.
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
Import Qf4 QbB Qjt QU Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv Qak3 Qali QawZ QbiG.
Import QaF QaO QJ QgT QaJ QakD Qef Qjd Qa2 QaD Qar QaH QIr QaE Qg2 Qat QY.
Import Qapz Qavm Qaqr Qa6y QbeM.
Import QbZ Qawv QbiC QbW QRs Qad Qav Qa3.


Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation work_at:=(Qf4.work_at).
 




Definition scanned_literal:N:=32000000002359294800000000000048.
End Qc3S.

Module QbAR.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH QdG QcG QyE Qyj QaKj Q8a QaRk Qawz QaPw QaSp Qa1j Qa6x QbcR QaTq.
Import QbbR QJ QdK Q4p.

Import QBv QrX Qsa Qwv.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
 
Definition quiet (n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v k,k<=n ->kr v w k.
Lemma shapes_match (ps:list (mlstring*shape)) (vs:list (panSem.v 64)):List.map snd ps=List.map (shape_of (a:=64)) vs ->LIST_REL (fun p v=>snd p=shape_of v) ps vs.
Proof. revert vs;induction ps as [|p ps IH];intros [|v vs] E;try discriminate E;[constructor|injection E as E1 E2;constructor;[exact E1|exact(IH vs E2)]]. Qed.
Lemma quiet_ok F d f ps body sh n:FLOOKUP guest_table f=Some (ps,(body,sh)) ->ALL_DISTINCT (MAP fst ps)=true ->@fine_budget F statement_steps body n ->returning_frame_reader d f=true ->spec_ok F f (quiet n).
Proof.
intros D Nd B R ps' body' sh' D' s w vs kx kr M W L Sh [Hx Hr] r t k E Nt K;rewrite D in D';injection D' as <- <- <-.
pose proof(B s r t k M E Nt K) as Le;destruct r as [[]|];try exact(Hx k Le).
exists w;split;[|exact(Hr _ _ Le)].
assert(Lk:lookup_code guest_table f vs=Some(body,(FEMPTY |++ ZIP (map fst ps,vs),sh))).
{ unfold lookup_code;rewrite D,Nd;cbn [andb];match goal with |- context[bool_decide ?P]=>rewrite (proj2 (bool_decide_spec P) (shapes_match ps vs Sh)) end;reflexivity. }
pose proof(returning_frame_reader_sound body s (fun u=>memory u=memory s /\globals u=globals s) d (proj1 M) f vs body _ sh R Lk) as Q.
destruct(Q s t _ (reached_root body s) E (conj eq_refl eq_refl)) as [Qm Qg].
destruct W as [Wm Wg];split;[exact(eq_trans Qm Wm)|intro x;etransitivity;[exact(f_equal (fun g=>FLOOKUP g x) Qg)|exact(Wg x)]].
Qed.
Definition has_cost:N:=1255862677188.
Definition divide_cost:N:=2303.
Definition check_table:specs:=[(strlit "htab_item",item_spec);(strlit "htab_has",quiet has_cost);(strlit "udiv",cost_only divide_cost)].
Lemma price_in f n:sharp_listed sharp_rows f=Some n ->List.In (f,n) sharp_rows.
Proof. exact(sharp_listed_in sharp_rows f n). Qed.
Lemma check_table_ok F:@QuS.specs_ok F check_table.
Proof.
unfold check_table;tables.
- exact(item_ok F).
- assert(D:exists ps sh,FLOOKUP guest_table (strlit "htab_has")=Some(ps,(function_body guestFn_htab_has,sh))) by (vm_compute;do 2 eexists;reflexivity).
destruct D as (ps & sh & D);refine(quiet_ok F 8 _ _ _ _ _ D _ _ _);[pose proof D as D2;vm_compute in D2;injection D2 as <- _;reflexivity| |vm_compute;reflexivity].
exact(QacI.sharp_row_sound F _ _ (price_in (strlit "htab_has") has_cost ltac:(vm_compute;reflexivity)) _ _ _ D).
- assert(D:exists ps sh,FLOOKUP guest_table (strlit "udiv")=Some(ps,(function_body guestFn_udiv,sh))) by (vm_compute;do 2 eexists;reflexivity).
destruct D as (ps & sh & D);refine(cost_only_ok F _ _ _ _ _ D _).
exact(QacI.sharp_row_sound F _ _ (price_in (strlit "udiv") divide_cost ltac:(vm_compute;reflexivity)) _ _ _ D).
Qed.
 
Definition rowed (d:word 64) (k:N):Prop:=k=0 \/domain_low<=w2n d /\w2n d+8*(k-1)+8<=domain_top.
Lemma rowed_step (d c:word 64):rowed d (w2n c) ->w2n c<1000000000000 ->ordinaryDomain (d+c*n2w 8)%w ->rowed d (w2n c+1).
Proof.
intros L Small A;apply cell_in in A.
assert(Ec:w2n (c*n2w 8)%w=w2n c*8) by (unfold word_mul;rewrite w2n_n2w;change (w2n (n2w 8:word 64)) with 8;apply N.mod_small;change (dimword 64) with wrap;unfold wrap;lia).
right;destruct L as [Z|[Lo Hi]].
- assert(E0:(c*n2w 8)%w=n2w 0) by (apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0) in A;rewrite Z;lia.
- assert(Es:w2n (d+c*n2w 8)%w=w2n d+w2n c*8) by (rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,domain_top in *;lia]).
rewrite Es in A;lia.
Qed.
Lemma rowed_cap d k:rowed d k ->k<=rows_cap.
Proof. unfold rowed,domain_low,domain_top,rows_cap;lia. Qed.
 
Definition short (lim:N) (n:word 64):Prop:=lim=rows_cap \/w2n n<=lim.
Lemma round_step w t (i:word 64) lim:lim<=rows_cap ->rowed (word_at w (t+n2w 48)%w) (w2n i) ->w2n i<=lim ->short lim (word_at w (t+n2w 24)%w) ->
w2n i<w2n (word_at w (t+n2w 24)%w) ->row_read t i w ->rowed (word_at w (t+n2w 48)%w) (w2n (i+n2w 1)%w) /\w2n (i+n2w 1)%w<=lim /\w2n (i+n2w 1)%w=w2n i+1.
Proof.
intros Cap L Le Sh G [Bad|A];[lia|].
assert(Ei:w2n (i+n2w 1)%w=w2n i+1) by (apply step_word;unfold rows_cap,half in *;lia).
pose proof(rowed_step _ i L ltac:(unfold rows_cap in *;lia) A) as N1;rewrite Ei;split;[exact N1|split;[|reflexivity]].
destruct Sh as [->|Sh];[exact(rowed_cap _ _ N1)|lia].
Qed.
Ltac cwalk:=repeat first [match goal with |- quiet _ _ _ _ _=>unfold quiet;cbv beta iota end|progress lwalk].
Definition check_round:N:=1255862680000.
Definition check_loop k:=loop_at k (function_body guestFn_validate_block_access_list_gas_limit).
Ltac show_check:=cbv beta iota zeta delta [check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit function_body panLang.body].
Definition slot_env (j rcap sr sc ad s i cap items g:panSem.v 64):env:=[(strlit "j",j);(strlit "rcap",rcap);(strlit "sr",sr);(strlit "sc",sc);(strlit "ad",ad);(strlit "s",s);(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Theorem slots_check n lim (sr:word 64) sc ad s i cap (it:word 64) g w a (kx:N ->Prop) kb kn kr h:lim<=rows_cap ->short lim (word_at w (sr+n2w 24)%w) ->a<=h ->
(forall k,k<=h+10+check_round*(lim+1) ->kx k) ->
(forall (j it':word 64) k,k<=h+10+check_round*(lim+1) ->kn (slot_env (ValWord j) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it') g) w k) ->
goes check_table (Nat.add 20 n) (inner 0 (check_loop 0)) (slot_env (ValWord (n2w 0)) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it) g) w a kx kb kn kr.
Proof.
intros Cap Sh Ha Hx Hn;show_check;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists j it':word 64,l0=slot_env (ValWord j) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it') g /\
rowed (word_at w (sr+n2w 48)%w) (w2n j) /\w2n j<=lim /\a0<=h+check_round*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0 (-> & j & it' & -> & Ro & Lj & Co);unfold slot_env,check_table;reduce.
split;[apply Hx;unfold after,check_round in *;lia|split;intro G].
+ destruct(Qawz.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
cwalk;try solve[apply Hx;unfold after,check_round,has_cost in *;lia].
all:try reflexivity.
all:match goal with R:row_read _ _ _ |- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R) as (N1 & N2 & N3) end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,check_round,has_cost in *;lia]]].
+ apply Hn;unfold after,check_round in *;lia.
Qed.

 
Definition account_check (sub:N):N:=200+check_round*(sub+1).
Definition accounts_env (i cap items g:panSem.v 64):env:=[(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Definition reads_short (w:world) (sub:N):Prop:=forall sr,short sub (word_at w (sr+n2w 24)%w).
Theorem accounts_check n lim sub (t:word 64) (it:word 64) g w a (kx:N ->Prop) kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w (strlit "bal_accounts")=Some (ValWord t) ->
short lim (word_at w (t+n2w 24)%w) ->reads_short w sub ->a<=h ->
(forall k,k<=h+10+account_check sub*(lim+1) ->kx k) ->
(forall (i it':word 64) k,k<=h+10+account_check sub*(lim+1) ->kn (accounts_env (ValWord i) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it') g) w k) ->
goes check_table (Nat.add 60 n) (check_loop 0) (accounts_env (ValWord (n2w 0)) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it) g) w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;show_check;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists i it':word 64,l0=accounts_env (ValWord i) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it') g /\
rowed (word_at w (t+n2w 48)%w) (w2n i) /\w2n i<=lim /\a0<=h+account_check sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0 (-> & i & it' & -> & Ro & Li & Co);unfold accounts_env,check_table;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:account_check sub*(lim+1)=account_check sub*lim+account_check sub) by lia.
assert(Mono:account_check sub*w2n i<=account_check sub*lim) by (apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in *;lia|split;intro G].
+ destruct(Qawz.signed_true i _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Mono1:account_check sub*(w2n i+1)<=account_check sub*lim+account_check sub) by lia.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v |- _=>is_var v;injection E as <-;unfold panSem.ValWord in *;cbv beta iota in * end.
all:match goal with R:row_read _ _ _ |- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R) as (N1 & N2 & N3) end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slots_check with (lim:=sub) (h:=a1);[exact CapS|apply ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,account_check in *;lia|] end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
+ apply Hn;unfold after in *;lia.
Qed.
 
Definition check_cap (lim sub:N):N:=5000+account_check sub*(lim+1).
Definition count_short (w:world) (lim:N):Prop:=forall t:word 64,wg w (strlit "bal_accounts")=Some (ValWord t) ->short lim (word_at w (t+n2w 24)%w).
Theorem check_goes lim sub g w (kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->reads_short w sub ->(forall k,k<=check_cap lim sub ->kx k) ->
goes check_table 100 (function_body guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
cwalk.
all:try solve[apply Hx;unfold after,check_cap in *;lia].
match goal with E:wg w _=Some (panSem.Val (Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>
eapply accounts_check with (lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,check_cap in *;lia|] end.
intros i it2 k2 Hk2;unfold accounts_env,check_table;reduce.
cwalk.
all:solve[apply Hx;unfold after,check_cap,divide_cost in *;lia].
Qed.
Definition checked_cap:N:=18985472829246869253435455473400.
Lemma checked_value:check_cap rows_cap rows_cap=checked_cap.
Proof. vm_compute;reflexivity. Qed.
End QbAR.

Module Qa2x.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.

Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Section Paid.
Context {F:Type}(C:N).
Lemma at_dec (s:state 64 F)key sh e q n:mapped s ->
(forall v,eval s e=Some v ->sh=shape_of v ->paid_at C(set_var key v s)q n) ->paid_at C s(Dec key sh e q)(statement_steps(Dec key sh e q)+n).
Proof.
intros M Q r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (key,v)) s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(statement_steps(Dec key sh e q)+j+owed C o z<=statement_steps(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma at_seq (s:state 64 F)p q a b:paid_at C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->paid_at C u q b) ->paid_at C s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C(Some z) u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(X & Y);cbn [owed resumes] in X.
destruct(Q u eq_refl (Y eq_refl) _ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma at_mono (s:state 64 F)p a b:paid_at C s p a ->a<=b ->paid_at C s p b.
Proof. intros P L r t k E Nt W;destruct(P r t k E Nt W)as(X & Y);split;[lia|exact Y]. Qed.
Definition leaf(p:prog 64):bool:=match p with Assign Local _ _|panLang.Return _|panLang.Skip=>true|_=>false end.
Lemma leaf_paid root(start:state 64 F)p:leaf p=true ->returns_paid C root start p(statement_steps p).
Proof.
intro L;apply paid_flat;[destruct p;try discriminate L;[reflexivity|destruct v;[reflexivity|discriminate L]|reflexivity]|].
intros s r t k _ _ _ _ W;rewrite source_work_unfold in W;destruct p;try discriminate L;cbn [work_layer] in W;injection W as <-;lia.
Qed.
Lemma leaf_at (s:state 64 F)p:leaf p=true ->mapped s ->has_heap s ->paid_at C s p(statement_steps p).
Proof. intros L M H;exact(leaf_paid p s p L s(reached_root p s)M H). Qed.
 
Lemma count_rounds root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->
returns_paid C root start body price ->reached root start(While(table_guard i upper)body)s ->mapped s ->has_heap s ->
has_word s i(n2w 0) ->has_word s upper bound ->
paid_at C s(While(table_guard i upper)body)(statement_steps(While(table_guard i upper)body)+(statement_steps(While(table_guard i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,has_word st i v /\has_word st upper bound /\n=signed_index bound-signed_index v).
eapply at_mono;[|apply N.add_le_mono_l,N.mul_le_mono_l,(signed_scan_distance_zero bound)].
refine(paid_rounds C root start(table_guard i upper)body inv price Pay _ _ s Re M H(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl)))).
intros st n v r u Here Map(idx & Idx & Held0 & ->)Test NZ Fuel Run OK.
pose proof(table_guard_order _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(nested_stride_sound _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(nested_stride_sound _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:signed_index(idx+n2w 1)%w=signed_index idx+1).
{ apply(signed_index_step _ 1(signed_index bound));[exact Lt|].
assert(signed_index bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(signed_index bound-signed_index(idx+n2w 1)%w);split;[rewrite Step;lia|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))].
Qed.
 
Definition inner_cost e c:N:=statement_steps builder_storage_scan+(statement_steps(Dec(strlit "j")One(panLang.Const(n2w 0))storage_scan_loop)+
(statement_steps storage_scan_loop+(statement_steps storage_scan_loop+e)*c)).
Lemma inner_paid root(start s:state 64 F)e tab c:returns_paid C root start storage_scan_body e ->reached root start builder_storage_scan s ->mapped s ->has_heap s ->
has_word s(strlit "inner")tab ->leaf_table_slot s tab 24 c ->paid_at C s builder_storage_scan(inner_cost e(w2n c)).
Proof.
intros Pay Re M H Tab Cell;unfold inner_cost;rewrite storage_scan_shape in Re|-*.
apply at_dec;[exact M|];intros v V Sv;pose proof(read_table_count _ _ _ _ _ Tab Cell V)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Sv))as R1.
apply at_dec;[exact M|];intros z Z Sz.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Z Sz))as R2.
cbn [eval] in Z;injection Z as <-.
refine(count_rounds root start _(strlit "j")(strlit "icap")storage_scan_body e c(f_equal(fun x=>fst(fst x))storage_scan_checks)(f_equal(fun x=>snd(fst x))storage_scan_checks)Pay R2 M H _ _).
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
Qed.
 
Definition item_price:N:=Eval vm_compute in match normal_lookup merge_prices(strlit "htab_item")with Some n=>n|None=>0 end.
Lemma item_checked:normal_lookup merge_prices(strlit "htab_item")=Some item_price.
Proof. vm_compute;reflexivity. Qed.
Definition item_floor(d:option(list(varname*shape)*(prog 64*shape))):bool:=match d with Some(_,(b,_))=>floor_ok b|None=>false end.
Lemma item_floor_checked:item_floor(FLOOKUP guest_table(strlit "htab_item"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma item_paid root(start:state 64 F):forall ps body rt,FLOOKUP guest_table(strlit "htab_item")=Some(ps,(body,rt)) ->returns_paid C root start body item_price.
Proof.
intros ps body rt D;pose proof item_floor_checked as Ok;rewrite D in Ok;cbn in Ok.
apply paid_flat;[exact Ok|apply everywhere_reached;exact(merge_prices_sound _ _ _ _ _ D item_checked)].
Qed.
End Paid.
End Qa2x.

Module QbAS.
Import Qaoo QJO QbZ Qho QaP.
Import Qaoa Q3C QEL.
Import Qamt.
Import QadB QVw.
Import Qj5.
Import Qanu Qmm Qln Qbg Qao Qab.
Import QGP QL8.
Import Qrx QBS Qfl QKA.
Import Q7q Qh6 Qag.
Import QQ QQT QQz QOx QaY QnZ Qik.
Import Qsf Qab0 Qanv QO1 Qra.
Import QRi Qalx.
Import QHW QGB QoO Qis Qh5 QuA.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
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









Import QQU.






Import Qiq Qah.
Import Qw4.











Import QPH QRO.
Import QiB.
Import QJc QOP QP2 Qds Qn9 QdI Qdn.






Import QAa Qbj Qcw Qd7 QfF QiP Qdu QrE QpD QCl.







Import QbF Qoa Qdi Qcb Qde QoZ QkB QJu QJs QqC QvN QoA.
Import QRq QIi.
Import Ql2.
Import Qq6.
Import QFY QlV Qua QcA QnI Qrf Qio Qdf QlH QHx Qwh QnG QvD.
Import QQf QO7 Qus QpM Qvh Qhy QyK Qse Qby QHF QbE.
Import QPw Qgz.
Import QRf QRg Qth Qtx QaX Qyl QbW.

Import QGA QNm QOQ.
Import QDU QPW QjX QQH QPn.
Import QLy QLU QPG QMY QOY.

Import Qaw Qmb QMq QCR Qd4 Qas QQS QuI Qid Qbl Qap QBU Qgo Qep Qrt QvJ Qto Qa7 QkA Qai Qzj Qt5 QQ8 QAk QaQ QG Qaz Qp0 QqW Qpp Qsu QdJ.
Import QK9 QE0 QF1 Qa3 Qbe QbK Qar QaJ QaH QU Qad.
Import QO0.
Import QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QY5 QcJ.
Import QN QT Qaf QJ Qbo QbH QaG QaV Qmx QbY Qbz Qau Qaq Qaa.
Import Qac Qdg.
Import Qcz.
Import QvG QeD.
Import Qaoo QJO QbZ Qho QaP.
Import Qaoa Q3C QEL.
Import Qamt.
Import QadB QVw.
Import Qj5.
Import Qanu Qmm Qln Qbg Qao Qab.
Import QGP QL8.
Import Qrx QBS QZ Qfl QKA.
Import Q7q Qh6 Qag.
Import QQ QQT QQz QOx QaY QnZ Qik.
Import Qsf Qab0 Qanv QO1 Qra QgM QoO.
Import QRi Qalx.
Import QHW QGB Qis Qh5 QuA.
Import Qxs.
Import QuF.
Import QwI.
Import Qq9.
Import QY Qam.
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
Import Qaw QcA Qmb QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import QJL QFL QGe QaV Qay QBu QaZ Qab9.
Import extra.
Import QRq.
Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QK9 QPw.
Import QRf QRg QaX QbW.
Import QGA.
Import QO0 QQU.
Import Qiq QPG.
Import Qw4.
Import Qcw QbK.
Import QJc QpD QOP QP2 Qds Qdu Qdn.

Import QAa Qbj QrE Qd7 QiP QCl.
Import QDU QPW QQH QPn.
Import QPH QNm QRO QOQ.
Import QLy Qiz.
Import QLU QMY QOY.
Import QMq QCR QQS QQ8.
Import QF1 Qa3 Qbe QaJ.
Import QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq.
Import QUj.
Import QY5 QcJ.
Import QUt QsY Ql9 Qh6 QpM.
Import QHV Qala Qme Qah Qbc QbN Qaf Qaa.
Import Qac.
Import Qasq QgX QrN QjX Qad.
Import Qbi QiB QX9 QaH Qar QacS Qby.
Import QdI Qn9 QfF Qhi.
Import Quj Qhy Ql2 QnG.
Import QE2.
Import QvG QeD QRj QNn Qae6 Qaa8 QaAd.
Import Qa6c QE0 QSl QFY QJz QaQ QafC.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QqW Qpp Qsu QwR Qid QcfI.
 
Theorem builder_directory_apart packet input ctxt s0 fuel (sys en b first_head z:S) bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first_head ->state_frame first_head=state_frame b ->
evaluate(While outer_guard account_scan_body,first_head)=(None,z) ->lower<=clock z ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
packet_scan_entry packet sys out en b bs pl rows n bo arr) ->
entry_cache start en bs arr ->
reached builder_incorporation_call b storage_outer_tail z ->
exists tx msg fence first h0 outer sources,storage_iterator_directory z tx h0 outer sources /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\forall p k,storage_iterator_segments sources p k ->owns p k) /\
forall inner,reached storage_outer_tail z builder_storage_scan inner ->lower<=clock inner ->
(exists X,storage_iterator_rows inner h0 sources X) /\storage_outer_snapshot z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n sponge_frontier)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(incorporation_after_output start en (proj1 M) R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(entry_scan_seed start en ws bs arr ltac:(lia) ltac:(lia) ltac:(lia) Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:heap_ptr_at b hp)by(change(heap_ptr_at(state_frame b)hp);rewrite Frame;exact PtE).
assert(WC:witness_storage_cache b hp ws item)by(change(witness_storage_cache(state_frame b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(path_clock_bound _ _ _ _ ToEn);pose proof(path_clock_bound _ _ _ _ Build);pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(transaction_setup_tables start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key setup_keys ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(setup_key_frame _ _ _ Code Route key J).
exact(setup_key_frame _ _ _ Code (reached_trans _ _ _ _ _ _ Route ToEn) key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _ (or_introl eq_refl)).
change(FLOOKUP(globals(state_frame en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(prior_directory_frame sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _ (or_introl eq_refl)) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) DirKeep)
as(KeyDir & DirFrame).
destruct(transaction_setup_order start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)builder_key=Some(ValWord buf)).
{ rewrite(Keys _ (or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)builder_key=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf (Limit hcat Hcat)).
pose proof(scan_storage_origin sys b hcat Hcat (StRow hcat Hcat)
(Keys _ (or_intror(or_intror(or_introl eq_refl)))) Header)as Origin.
assert(IndexLow:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->segment_apart c l p k)by(intros c l []).
pose proof(restore_scan_registry sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:storage_key_order bs tx)by(unfold storage_key_order;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:iterator_publication tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(publish_history_iterator tailfin en bs tx msg fence first _ packet (w2n stop-w2n packet)
RunTabs (or_intror(conj eq_refl eq_refl)) Size FitPacket ltac:(lia) SameD SameB Words0 Keys0). }
assert(Bands:forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:segment_apart bs (w2n buf+64-w2n bs) p k).
{ refine(Move v prev w q OldCache Live bs (w2n buf+64-w2n bs) ltac:(lia) ltac:(lia) ltac:(lia) _ p k Seg).
intros a l J;destruct(Buffer a l J);unfold segment_apart;lia. }
unfold segment_apart in Gap;lia. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(scan_storage_protected sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet) msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold heap_ptr_at in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:heap_ptr_at en top).
{ change(heap_ptr_at(state_frame en)top);rewrite <-Frame;exact Htop. }
destruct(scan_directory_transport sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(builder_pair_from_origins sys b
(builder_index_origin_trans sys en b AcOrigin (builder_index_origin_frame en b Frame)) Origin Pair0)as Pair.
destruct(scan_entry_layout sys en b dir tx top accIndex v prev Frame Htop IName IReady (Transfer _ PrevReads) OldCache (fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->history_reads_within b dir (away_from c l))by(intros c l []).
assert(Limit0:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall c k,instance_segments ix c k ->(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0 []. }
pose (Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold heap_ptr_at in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n sponge_frontier)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:live_cache en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(live_cache_same en b w0 i0 Live (f_equal(@memory_globals _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold heap_ptr_at in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:live_cache b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
destruct(history_select_seed item (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n tx)by(intros p k []).
pose proof(set_seed_earlier sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub (proj1(Bands ws item LiveEntry)) ltac:(lia) ltac:(lia) ltac:(lia) TxPacket
(proj1 Cache) Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
assert(Words:forall a,system_early_catalog_cells pl bo a ->index_scan_word region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\contained_word p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n sponge_frontier)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold index_scan_word;rewrite frame_slot_offset by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(registry_rows_at_builder sys b bs tx arr _ Inner Registry ltac:(lia) Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia) PL BO ltac:(lia) Msg Init KB Nib L ltac:(lia) ltac:(lia) Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia) Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia) Words (fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End QbAS.

Module QcHn.
 
Import NArith List Lia Bool.
Import ListNotations.
Open Scope N_scope.
Definition total(l:list(N*N)):N:=fold_right(fun x a=>snd x+a)0 l.
Definition beside(x y:N*N):Prop:=fst x+snd x<=fst y \/fst y+snd y<=fst x.
Lemma total_partition f l:total l=total(List.filter f l)+total(List.filter(fun x=>negb(f x))l).
Proof. induction l as[|x l IH];[reflexivity|]. cbn[List.filter];destruct(f x);cbn[negb total fold_right]in *;unfold total in *;lia. Qed.
Lemma filter_pairs(R:N*N->N*N->Prop)f l:List.ForallOrdPairs R l ->List.ForallOrdPairs R(List.filter f l).
Proof.
induction 1 as[|x l H P IH];[constructor|cbn[List.filter];destruct(f x);[constructor;[|exact IH]|exact IH]].
rewrite List.Forall_forall in H|-*;intros y I;apply List.filter_In in I as(I & _);exact(H y I).
Qed.
Theorem disjoint_total:forall k l lo hi,(length l<=k)%nat ->lo<=hi ->List.ForallOrdPairs beside l ->
(forall x,List.In x l ->0<snd x /\lo<=fst x /\fst x+snd x<=hi) ->total l<=hi-lo.
Proof.
induction k as[|k IH];intros[|(b & n)l]lo hi Len Order Pairs Inside;try(cbn;lia);[cbn in Len;lia|].
inversion Pairs as[|? ? Head Rest];subst.
destruct(Inside(b,n)(or_introl eq_refl))as(P0 & P1 & P2);cbn[fst snd]in P0,P1,P2.
rewrite List.Forall_forall in Head.
set(f:=fun x:N*N=>fst x+snd x<=?b).
assert(A:total(List.filter f l)<=b-lo).
{ apply IH;[pose proof(List.filter_length_le f l);cbn in Len;lia|lia|exact(filter_pairs _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I & F);unfold f in F;apply N.leb_le in F.
destruct(Inside x(or_intror I))as(Q0 & Q1 & Q2);auto. }
assert(B:total(List.filter(fun x=>negb(f x))l)<=hi-(b+n)).
{ apply IH;[pose proof(List.filter_length_le(fun x=>negb(f x))l);cbn in Len;lia|lia|exact(filter_pairs _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I & F);unfold f in F;apply negb_true_iff,N.leb_gt in F.
destruct(Inside x(or_intror I))as(Q0 & Q1 & Q2);destruct(Head x I)as[Q|Q];cbn[fst snd]in Q;[auto|lia]. }
change(n+total l<=hi-lo);rewrite(total_partition f l);lia.
Qed.
End QcHn.

Module QaMk.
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
Import QT QN QJ QEP Qb3 QaO QaF Qag Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import Qah9 Qnw QTW QaY QV7 QbB QaP Qah.
Import QGq QSd QaZ Qbm QkO.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qa5 Qez QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP QcV Qb3 Qqn QlX QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import QhZ QMd QbJ Qas QdH Qez Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qme QcC Qa5 QaL QcI Qao.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qaa8 QZI Qyr QTY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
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
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd QafC.
Import QJz.
Import QwR Qid QHh QagY Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QbAS QavO Q8L.
Open Scope N_scope.
Import QIr Qg5 QaX Qad QcE QaD QcO Qn0 Qef QcHn QOK Qaci.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
 
Definition blocks(r:table_instance):list(N*N):=let a:=table_arrays_at r in
[(w2n(table_address r),88);(w2n(array_keys a),(array_capacity a+1)*table_stride r);(w2n(array_nodes a),(array_capacity a+1)*32);(w2n(array_order a),(array_capacity a+1)*8)].
Lemma block_segment r x:List.In x(blocks r) ->exists b n,instance_segments r b n /\x=(w2n b,n).
Proof.
unfold blocks,instance_segments,array_segments,table_segment;cbv zeta;intros[<-|[<-|[<-|[<-|[]]]]];do 2 eexists;(split;[|reflexivity]);tauto.
Qed.
Lemma ready_blocks {F}(s:state 64 F)hp r:reusable_instance_ready s hp r ->
List.ForallOrdPairs beside(blocks r) /\(forall x,List.In x(blocks r) ->0<snd x /\2701131776<=fst x /\fst x+snd x<=2952790016) /\
exists c,gas_cell s(table_address r)24=panSem.Word c /\memaddrs s(table_address r+n2w 24)%w /\2*w2n c<=array_capacity(table_arrays_at r) /\table_bytes r<=table_stride r /\20<=table_bytes r.
Proof.
intros(Base & Key & Wide & Half1 & _ & _ & _ & End & pos & next & live & slots & Layout & _ & _ & Balance & (_ & Next) & _).
destruct Layout as((A1 & A2 & A3) & K1 & K2 & _ & Width & _ & _ & _ & _ & (D & Cell) & _).
change(2701131776<=w2n(table_address r))in Base;change(w2n heap_limit)with 2952790016 in A3.
unfold blocks;set(a:=table_arrays_at r)in *;cbv zeta in *;set(cap:=array_capacity a)in *.
assert(Pos:0<(cap+1)*table_stride r)by(apply N.mul_pos_pos;lia).
split;[|split].
- repeat constructor;unfold beside;cbn[fst snd];lia.
- intros x[<-|[<-|[<-|[<-|[]]]]];cbn[fst snd];lia.
- exists pos;split;[exact Cell|split;[exact D|split;[|split;[exact Width|]]]].
+ unfold pool_balance in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia].
+ clear -Key;destruct Key as[[->|[->|[-> | ->]]]| ->];lia.
Qed.
Lemma pairs_app(R:N*N->N*N->Prop)l m:List.ForallOrdPairs R l ->List.ForallOrdPairs R m ->(forall x y,List.In x l ->List.In y m ->R x y) ->List.ForallOrdPairs R(l++m).
Proof.
intros P Q J;induction P as[|x l Hx P IH];[exact Q|].
constructor;[apply List.Forall_app;split;[exact Hx|apply List.Forall_forall;intros y I;exact(J x y(or_introl eq_refl)I)]|].
apply IH;intros u y I;exact(J u y(or_intror I)).
Qed.
 
Theorem joint_entries {F}(s u:state 64 F)hp h0 r q:reusable_instance_ready s hp r ->reusable_instance_ready u h0 q ->table_bytes q=32 ->
apart_from(instance_segments q)r ->
exists c d,gas_cell s(table_address r)24=panSem.Word c /\memaddrs s(table_address r+n2w 24)%w /\gas_cell u(table_address q)24=panSem.Word d /\memaddrs u(table_address q+n2w 24)%w /\
120*w2n c+144*w2n d<=251658240.
Proof.
intros R Q W Apart.
destruct(ready_blocks s hp r R)as(Pr & Ir & c & Cc & Dc & Hc & Wc & Kc).
destruct(ready_blocks u h0 q Q)as(Pq & Iq & d & Cn & Dd & Hd & Wd & Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply pairs_app;[exact Pr|exact Pq|].
intros x y I J;destruct(block_segment r x I)as(b & n & Sb & ->);destruct(block_segment q y J)as(e & m & Se & ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(disjoint_total _ _ 2701131776 2952790016 (le_n _) ltac:(clear;lia) Pairs
(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
set(cr:=array_capacity(table_arrays_at r))in *;set(cq:=array_capacity(table_arrays_at q))in *;rewrite W in Wd.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
assert(Mq:(cq+1)*32<=(cq+1)*table_stride q)by(apply N.mul_le_mono_l;exact Wd).
clear -Sum Mr Mq Hc Hd;lia.
Qed.

Lemma single_entries {F}(s:state 64 F)hp r:reusable_instance_ready s hp r ->
exists c,gas_cell s(table_address r)24=panSem.Word c /\memaddrs s(table_address r+n2w 24)%w /\w2n c<=2097152.
Proof.
intro R;destruct(ready_blocks s hp r R)as(Pr & Ir & c & Cc & Dc & Hc & Wc & Kc).
exists c;split;[exact Cc|split;[exact Dc|]].
pose proof(disjoint_total _ _ 2701131776 2952790016 (le_n _) ltac:(clear;lia) Pr Ir)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[total fold_right snd]in Sum.
set(cr:=array_capacity(table_arrays_at r))in *.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
clear -Sum Mr Hc;lia.
Qed.

 
Definition joint_at {F}(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot z tx 32 out /\leaf_table_slot z out 24 c /\
w2n c<=2097152 /\
forall st,reached storage_outer_tail z builder_storage_scan st ->low<=clock st ->exists ptr d,has_word st(strlit "inner")ptr /\leaf_table_slot st ptr 24 d /\120*w2n c+144*w2n d<=251658240.
Definition joint_counts {F}(z:state 64 F):=joint_at 0 z.
Lemma joint_more {F}(c:N)(z:state 64 F):joint_at c(more_clock c z) ->joint_counts z.
Proof.
intros(tx & out & m & Ts & Slot & Cell & Le & All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(more_clock c st)(more_reached c _ _ _ _ At)(N.le_add_l c (clock st))).
Qed.
Lemma joint_from_directory (initial z:S) bs tx msg fence first owns h0 outer sources low:
mapped initial ->reached QG.entry_call initial storage_outer_tail z ->
runtime_tables_owning z bs tx msg fence first owns ->(forall p k,storage_iterator_segments sources p k ->owns p k) ->storage_iterator_directory z tx h0 outer sources ->
(forall st,reached storage_outer_tail z builder_storage_scan st ->low<=clock st ->(exists X,storage_iterator_rows st h0 sources X) /\storage_outer_snapshot z st tx) ->
joint_at low z.
Proof.
intros M Root Tabs Cover Dir All.
pose proof Dir as(Ts & Slot & _).
pose proof Tabs as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fresh & _ & (Rdy & _) & _).
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot z tx 32(table_address r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & Away).
destruct(single_entries z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X & Rows) & Snap).
destruct(scoped_storage_inner_table_from_outer storage_outer_tail initial z st storage_outer_scan_scope (proj1 M) Root At)
as(y & en & done_ & a & ptr0 & _ & _ & Item & _ & Ptr & _).
destruct(item_value_word en done_ _ _ ptr0 Item)as(ptr & ->).
destruct(selected_iterator_row initial z st bs tx msg fence first owns h0 outer sources ptr (proj1 M) Root At Tabs Dir Snap Ptr)as(q & I & Ad & Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:apart_from(instance_segments q)r)by(intros b n e k J Seg;exact(Away b n e k(Cover b n(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(joint_entries z st hp h0 r q Rr Rq Wd Apart)as(c1 & d & C1 & _ & Cn & Dd & Sum).
rewrite Cc in C1;injection C1 as <-;exists ptr,d;rewrite <-Ad in *.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|exact Sum]].
Qed.
End QaMk.

Module QaV8.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.

Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Lemma assigned {F}(s u:state 64 F)k e o:evaluate(Assign Local k e,s)=(o,u) ->o=None ->exists v,eval s e=Some v /\u=set_var k v s.
Proof.
intros E ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-;exists v;split;reflexivity.
Qed.
Definition row_cost e c:N:=statement_steps storage_outer_body+(item_price+(1+(statement_steps storage_outer_item_if+N.max(statement_steps storage_outer_item_inner+inner_cost e c)(statement_steps(@panLang.Skip 64))+statement_steps storage_outer_advance))).
Definition outer_loop:prog 64:=While(table_guard(strlit "i")(strlit "cap"))storage_outer_body.
Definition tail_cost e m c:N:=statement_steps storage_outer_tail+(1+(statement_steps set_outer_count+(1+(statement_steps reset_outer_index+(1+((statement_steps outer_loop+(statement_steps outer_loop+row_cost e c)*m)+statement_steps builder_exit)))))).
Section Tail.
Context {F:Type}(C:N).
Lemma inner_mono e c d:c<=d ->inner_cost e c<=inner_cost e d.
Proof. intro L;unfold inner_cost;repeat apply N.add_le_mono_l;apply N.mul_le_mono_l;exact L. Qed.
Lemma row_paid root(z:state 64 F)e c:returns_paid C root z storage_scan_body e ->
(forall st,reached root z builder_storage_scan st ->exists ptr d,has_word st(strlit "inner")ptr /\leaf_table_slot st ptr 24 d /\w2n d<=c) ->
returns_paid C root z storage_outer_body(row_cost e c).
Proof.
intros Pay Counts;unfold row_cost.
assert(Scan:returns_paid C root z builder_storage_scan(inner_cost e c)).
{ intros st At M H;destruct(Counts st At)as(ptr & d & P & Slot & Le).
exact(at_mono C st _ _ _(inner_paid C root z st e ptr d Pay At M H P Slot)(inner_mono e _ _ Le)). }
rewrite storage_outer_body_shape;apply paid_bind;[intros ps body rt D;exact(item_paid C root z ps body rt D)|].
rewrite storage_outer_item_seq_shape;apply paid_seq;[|apply leaf_paid;vm_compute;reflexivity].
rewrite storage_outer_item_if_shape;apply paid_if;[|apply leaf_paid;reflexivity].
rewrite storage_outer_item_inner_shape;apply paid_dec;exact Scan.
Qed.
Theorem tail_paid(z:state 64 F)e tx out m c:mapped z ->has_heap z ->returns_paid C storage_outer_tail z storage_scan_body e ->
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot z tx 32 out ->leaf_table_slot z out 24 m ->
(forall st,reached storage_outer_tail z builder_storage_scan st ->exists ptr d,has_word st(strlit "inner")ptr /\leaf_table_slot st ptr 24 d /\w2n d<=c) ->
paid_at C z storage_outer_tail(tail_cost e(w2n m)c).
Proof.
intros M H Pay Ts Slot Cell Counts;pose proof(row_paid storage_outer_tail z e c Pay Counts)as Row.
assert(R0:reached storage_outer_tail z(Dec(strlit "outer")One outer_table_arg prep_storage_scan)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold tail_cost;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold outer_table_arg in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds & Gs);cbn in V;destruct(classical_dec _) in V;[|discriminate V];unfold gas_cell in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as <-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in *.
assert(Oy:has_word y(strlit "outer")out)by(unfold has_word;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:leaf_table_slot y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply leaf_at;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w & Ew & ->).
pose proof(read_table_count y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply leaf_at;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x & Ex & ->).
cbn[eval]in Ex;injection Ex as <-.
unfold outer_scan_end in R3|-*;change(While outer_guard storage_outer_body)with outer_loop in *.
apply at_seq;[|intros p Ep Hp;apply leaf_at;[reflexivity| |exact Hp]].
- refine(count_rounds C storage_outer_tail z _(strlit "i")(strlit "cap")storage_outer_body _ m
(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _ (reached_root(Seq outer_loop builder_exit)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
End Tail.

Definition joint_product:N:=916259689813.
Lemma joint_bound m c:120*m+144*c<=251658240 ->m*c<=joint_product.
Proof.
intro J;unfold joint_product.
assert(Sq:forall a b,4*(a*b)<=(a+b)*(a+b)).
{ intros a b;destruct(N.le_ge_cases a b)as[L|L];[replace b with(a+(b-a))by lia;generalize(b-a)|replace a with(b+(a-b))by lia;generalize(a-b)];intro d;ring_simplify;nia. }
pose proof(Sq(120*m)(144*c))as A;pose proof(N.mul_le_mono _ _ _ _ J J)as B.
replace(4*(120*m*(144*c)))with(69120*(m*c))in A by ring.
pose proof(N.le_trans _ _ _ A B)as D;clear -D;change(251658240*251658240)with 63331869759897600 in D;lia.
Qed.
 
Definition row_fixed:N:=statement_steps storage_outer_body+(item_price+(1+(statement_steps storage_outer_item_if+(statement_steps storage_outer_item_inner+inner_cost 0 0+statement_steps(@panLang.Skip 64))+statement_steps storage_outer_advance))).
Definition tail_joint e:N:=tail_cost 0 0 0+(statement_steps outer_loop+row_fixed)*2097152+(statement_steps storage_scan_loop+e)*joint_product.
Lemma tail_joint_cost e m c:m<=2097152 ->120*m+144*c<=251658240 ->tail_cost e m c<=tail_joint e.
Proof.
intros L J;pose proof(joint_bound m c J)as Pr.
assert(Row:row_cost e c<=row_fixed+(statement_steps storage_scan_loop+e)*c).
{ unfold row_cost,row_fixed,inner_cost;match goal with |- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in * end;
generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(statement_steps outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(statement_steps outer_loop+row_cost e c)(statement_steps outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold tail_joint.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(statement_steps storage_scan_loop+e);intros base row fixed w Row.
generalize(statement_steps outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*2097152)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*joint_product)by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Theorem tail_joint_paid {F}(C:N)(z:state 64 F)e:mapped z ->has_heap z ->joint_counts z ->returns_paid C storage_outer_tail z storage_scan_body e ->
paid_at C z storage_outer_tail(tail_joint e).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)Pay.
set(c:=(251658240-120*w2n m)/144).
assert(J:120*w2n m+144*c<=251658240)by(pose proof(N.Div0.mul_div_le(251658240-120*w2n m)144);unfold c;lia).
refine(at_mono C z _ _ _(tail_paid C z e tx out m c M H Pay Ts Slot Cell _)(tail_joint_cost e(w2n m)c Le J)).
intros st At;destruct(All st At(N.le_0_l _))as(ptr & d & P & Sd & Sum);exists ptr,d;split;[exact P|split;[exact Sd|]].
unfold c;apply N.div_le_lower_bound;lia.
Qed.
End QaV8.

Module QbZj.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QJ QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ Qal2.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

 
Definition strided (p:prog 64):option (mlstring*mlstring*mlstring):=match p with
| Seq (If (Cmp _ (panLang.Load One (Op asm.Add [Var Local x;Panop Mul [Var Local i;Var Local z]])) _) _ _) _=>Some (x,i,z)|_=>None end.
Definition stride_quote (price:renv ->prog 64 ->option N) (l:renv) (e:exp 64) p:option N:=match e,strided p with
| Cmp _ (Var Local i) _,Some (x,i',z)=>let a:=flat (range l (Var Local z)) in let w:=fst a in
if andb (andb (name_eqb i i') (w=?snd a)) (andb (andb (framed x p) (framed z p)) (andb (0<?w) (andb (w<=?2^62) (record_cap w<?dimword 64)))) then
match framed_stride i p,price [(z,a)] p with Some 1,Some n=>Some (statement_steps (While e p)+(statement_steps (While e p)+n)*(record_cap w+1))|_,_=>None end else None
| _,_=>None end.
Section Stride.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition near_at s (x:mlstring) (j:word 64) w:Prop:=exists c,has_word s x c /\byte_near (c+j*n2w w)%w.
Lemma strided_shape p x i z:strided p=Some (x,i,z) ->exists c b A B q,p=Seq (If (Cmp c (panLang.Load One (Op asm.Add [Var Local x;Panop Mul [Var Local i;Var Local z]])) b) A B) q.
Proof.
intro Q;unfold strided in Q;
repeat match type of Q with context[match ?e with _=>_ end]=>is_var e;destruct e;try discriminate Q end.
injection Q as -> -> ->;repeat eexists.
Qed.
Lemma strided_near p x i z s t j w:strided p=Some (x,i,z) ->mapped s ->has_word s i j ->(forall v,FLOOKUP (locals s) z=Some (ValWord v) ->w2n v=w) ->
evaluate(p,s)=(None,t) ->near_at s x j w.
Proof.
intros Q M I Z E;destruct(strided_shape p x i z Q) as (c0 & b & A & B & q & ->).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s)) as [[r|] u] eqn:E1;[discriminate E|].
rewrite evaluate_eqn in E1;cbn [evaluate_body] in E1.
destruct(eval s (panLang.Load One (Op asm.Add [Var Local x;Panop Mul [Var Local i;Var Local z]]))) as [v|] eqn:V.
2:{ cbn [eval] in E1,V;rewrite V in E1;discriminate E1. }
clear E E1;cbn [eval extra.OPT_MMAP] in V;unfold has_word in I;rewrite I in V;unfold near_at,has_word.
destruct(FLOOKUP (locals s) x) as [[[c]|?|? ?]|] eqn:Xw;destruct(FLOOKUP (locals s) z) as [[[d]|?|? ?]|] eqn:Zw;cbn in V;try discriminate V.
exists c;split;[reflexivity|].
replace(n2w w:word 64) with d by (rewrite <-(Z d eq_refl);symmetry;apply n2w_w2n).
set(qq:=(c+j*d)%w).
assert(Y:ordinaryDomain qq);[|exact(cell_near _ Y)].
rewrite ?(proj1 WORD_ADD_0),?n2w_w2n in V;rewrite (proj2 M) in V;unfold mem_load in V;cbn [mem_load_f] in V.
match type of V with context[classical_dec ?D]=>destruct(classical_dec D) as [Y|];[|discriminate V] end.
first[exact Y|unfold qq;revert Y;rewrite <-?word_mul_n2w,?n2w_w2n;exact(fun y=>y)].
Qed.
Theorem stride_loop c e p x i z a price (s:state 64 F):let g:=Cmp c (Var Local i) e in let w:=fst a in
strided p=Some (x,i,z) ->framed x p=true ->framed z p=true ->framed_stride i p=Some 1 ->fst a=snd a ->0<w ->w<=2^62 ->record_cap w<dimword 64 ->
(forall st,mapped st ->knows st [(z,a)] ->forall r t k,evaluate(p,st)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p st=Some k ->k<=price) ->
mapped s ->(forall v,FLOOKUP (locals s) z=Some (ValWord v) ->w2n v=w) ->
forall r t n,evaluate(While g p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps (While g p) s=Some n ->
n<=statement_steps (While g p)+(statement_steps (While g p)+price)*(record_cap w+1).
Proof.
intros g w Sd Fixed Fz Step One_ Pos Small Cap Pay M Zv r t n E Nt W.
assert(Q:(exists j,has_word s i j) \/eval s g=None).
{ unfold has_word,g;cbn [eval];destruct(FLOOKUP (locals s) i) as [[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as [(j0 & I0)|Q].
2:{ rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W;rewrite Q in W;injection W as <-;lia. }
set(near:=fun j:N=>near_at s x (j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<record_cap w).
{ intros m All;destruct(All 0 ltac:(lia)) as (b & A & _).
refine(record_room (b+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J) as (b' & A' & N);unfold has_word in A,A';rewrite A in A';injection A' as <-.
replace(b+j0*n2w w+n2w (j*w))%w with (b+(j0+n2w j)*n2w w)%w;[exact N|exact(record_address b j0 j w)]. }
set(inv:=fun (st:state 64 F) (m:N)=>exists v,has_word st i (j0+n2w v)%w /\v<=record_cap w /\(forall j,j<v ->near j) /\mapped st /\
(FLOOKUP (locals st) x=FLOOKUP (locals s) x /\FLOOKUP (locals st) z=FLOOKUP (locals s) z) /\m=record_cap w+1-v).
refine (ranked_fine_work statement_steps g p inv price _ (record_cap w+1) s r t _ E Nt n W).
2:{ exists 0;split;[rewrite (proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[split;reflexivity|lia]]]]]. }
intros st m y res u (v & Idx & Le & Done & Map & (Dt & Dz) & ->) Test NZ Fuel Run OK.
assert(Zs:forall v0,FLOOKUP (locals (dec_clock st)) z=Some (ValWord v0) ->w2n v0=w) by (intros v0 H;apply Zv;rewrite <-Dz;exact H).
split.
{ intros k0 K0;refine(Pay (dec_clock st) Map _ _ _ _ Run OK K0);intros y0 b0 u0 A H;cbn [rassoc] in A.
destruct(name_eqb_spec y0 z) as [->|_];[injection A as <-|discriminate A].
destruct u0 as [[v0]|?|? ?];try exact I;unfold ranged;apply inside_of;rewrite (Zs v0 H);unfold w in *;lia. }
pose proof(framed_stride_sound _ _ _ Step (dec_clock st) _ Idx) as Next;rewrite Run in Next.
destruct res as [res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(strided_near p x i z (dec_clock st) u _ w Sd Map Idx Zs Run) as (b & Hb & N);exists b;split;[unfold has_word in *;rewrite <-Dt;exact Hb|exact N]. }
assert(Lt:v<record_cap w) by (apply Enough;intros j J;destruct(N.eq_dec j v) as [->|D];[exact Rv|apply Done;lia]).
exists(record_cap w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite record_next;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v) as [->|D];[exact Rv|apply Done;lia]|]].
split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[|reflexivity]].
split;[rewrite <-Dt;exact(framed_sound _ _ Fixed (dec_clock st) u None Run ltac:(cbn;auto))|rewrite <-Dz;exact(framed_sound _ _ Fz (dec_clock st) u None Run ltac:(cbn;auto))].
Qed.
End Stride.
Definition stride_loops (L:list text) m T n (l:renv) e q:option N:=lower (stride_quote (fun l0 b=>option_map rc (cost (known m T) (all_loops L m T n) n b l0)) l e q) (all_loops L m T n l e q).
Lemma stride_loops_ok F L n m T:texts_ok F L ->@normal_env F (normal_lookup m) ->List.Forall (row_fine F) T ->cost_loops (stride_loops L m T n) F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold stride_loops,lower in Q.
pose proof(all_loops_ok F L n m T Ls Env All) as Old.
assert(Sq:forall c0,stride_quote (fun l0 b=>option_map rc (cost (known m T) (all_loops L m T n) n b l0)) l e q=Some c0 ->k<=c0).
{ intros c0 Q0;unfold stride_quote in Q0;destruct e as [ | | | | | | | | | | |f a y| | | |];try discriminate Q0;destruct a as [ |[] i| | | | | | | | | | | | | |];try discriminate Q0.
destruct(strided q) as [[[x i'] z]|] eqn:Sd;[|discriminate Q0];cbv zeta in Q0.
set(a:=flat (range l (Var Local z))) in *;destruct(andb _ _) eqn:Ok in Q0;[|discriminate Q0].
apply andb_true_iff in Ok as [O1 O2];apply andb_true_iff in O1 as [Ni Ew];apply andb_true_iff in O2 as [O3 O4];apply andb_true_iff in O3 as [Fx Fz];apply andb_true_iff in O4 as [P0 O5];apply andb_true_iff in O5 as [P1 P2].
apply N.ltb_lt in P0,P2;apply N.leb_le in P1;apply N.eqb_eq in Ew;destruct(name_eqb_spec i i') as [<-|];[|discriminate Ni].
destruct(framed_stride i q) as [[|[]]|] eqn:St;try discriminate Q0;destruct(cost _ _ _ _ _) as [o|] eqn:B in Q0;[|discriminate Q0];cbn [option_map] in Q0;injection Q0 as <-.
refine(stride_loop f y q x i z a (rc o) s Sd Fx Fz St Ew P0 P1 P2 _ M _ r t k E Nt W).
- intros st Mt Kt r0 t0 k0 E0 N0 W0;exact(proj1 (cost_sound _ _ n q st _ o (known_ok F m T Env All) Old Mt Kt B r0 t0 k0 E0 N0 W0)).
- intros v H;pose proof(range_sound s l K (Var Local z) (ValWord v) H) as R;unfold ranged in R;apply flat_inside in R;fold a in R;lia. }
destruct(stride_quote _ l e q) as [a|];destruct(all_loops L m T n l e q) as [b|] eqn:R;try discriminate Q;injection Q as <-.
- apply N.min_glb;[exact(Sq a eq_refl)|exact(Old l e q b R s r t k K M E Nt W)].
- exact(Sq a eq_refl).
- exact(Old l e q b R s r t k K M E Nt W).
Qed.
 
Definition stride_price (L:list text) (a:state2) n p l:=cost (known (fst a) (snd a)) (stride_loops L (fst a) (snd a) n) n p l.
Definition take_stride (L:list text) (a:state2) (x:step):state2:=match x with
| Sink n f=>match FLOOKUP guest_table (strlit f) with None=>a|Some(ps,(p,_))=>match stride_price L a n p [] with None=>a
| Some o=>match normal_lookup (fst a) (strlit f) with Some old=>if rc o<?old then (fst a |+ (strlit f,rc o),snd a) else a|None=>(fst a |+ (strlit f,rc o),snd a) end end end
| Row n f args=>match FLOOKUP guest_table (strlit f) with None=>a|Some(ps,(p,_))=>match stride_price L a n p (List.combine (List.map fst ps) args) with None=>a
| Some o=>if andb (distinct (List.map fst ps)) (Nat.eqb (List.length ps) (List.length args)) then (fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a) else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma stride_good a x:good F a ->good F (take_stride L a x).
Proof.
intros [Env All];destruct x as [n f|n f args];cbn [take_stride];destruct(FLOOKUP guest_table (strlit f)) as [[ps [p sh]]|] eqn:D;try(split;assumption);
destruct(stride_price _ _ _ _ _) as [o|] eqn:B;try(split;assumption).
- assert(P:@normal_env F (normal_lookup (fst a |+ (strlit f,rc o)))).
{ refine(put_body_bound (fst a) (strlit f) ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1 (cost_sound (known (fst a) (snd a)) _ n p s [] o (known_ok F (fst a) (snd a) Env All) (stride_loops_ok F L n (fst a) (snd a) Ls Env All) M (knows_none F s) B r t k E Nt W)). }
destruct(normal_lookup (fst a) (strlit f)) as [old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _) eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as [Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn [fst snd] in D',V;rewrite D in D';injection D' as <- <- <-.
assert(Kn:knows s (List.combine (List.map fst ps) args)) by (apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound (known (fst a) (snd a)) _ n p s _ o (known_ok F (fst a) (snd a) Env All) (stride_loops_ok F L n (fst a) (snd a) Ls Env All) M Kn B r t k E Nt W) as [Lk Out].
cbn [fst snd];split;[exact Lk|intros v ->;destruct Out as (b & -> & Ra);exact Ra].
Qed.
Theorem stride_plan_good xs a:good F a ->good F (List.fold_left (take_stride L) xs a).
Proof. revert a;induction xs as [|x xs IH];intros a G;[exact G|exact(IH _ (stride_good a x G))]. Qed.
End Sound.
End QbZj.

Module Qa5f.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc QbZj.
Import Qhm.
Open Scope N_scope.

Import QagY Qal2.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Import Qax Qf4 QdG.
Import Q1m.
Import QL4 QbV QrO QgF.
Import QU7 Qaih QtU.
Import Qa2D Qy9.
Import Qa1q.
Import QDm.
Import QzD QakD QaHQ Qasg Qbq2 QaM3 QyE Qd0 QaL QU Qcy QcE QaD QaC QaT.
Import QwR QW0 QJ QaK6 Qbc1.
Import Qid Q4G.
Import QHh QRY.
Open Scope N_scope.
 
Definition account_plan:list step:=[Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left (take_stride trial_text) account_plan (sharp_low,sharp_rows).
Definition row_price:option N:=option_map rc (cost (known (fst accounted) (snd accounted)) (stride_loops trial_text (fst accounted) (snd accounted) 60) 60 account_scan_body []).
Definition account_row_price:N:=2185711910178500.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque account_plan sharp_low sharp_rows cost known stride_loops account_scan_body.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as [n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(stride_plan_good F _ (trial_text_ok F));split;[exact low_env|exact(sharp_rows_ok F)]. Qed.
Theorem account_row_work F:@fine_budget F statement_steps account_scan_body account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _) as [o|] eqn:C;[|discriminate Q];cbn [option_map] in Q;injection Q as <-.
destruct(accounted_good F) as [Env All].
exact(proj1 (cost_sound _ _ 60%nat _ s [] o (known_ok F _ _ Env All) (stride_loops_ok F _ 60%nat _ _ (trial_text_ok F) Env All) M (knows_none F s) C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work storage_outer_tail.
 
Definition account_region_price tail:N:=statement_steps account_scan_region+(statement_steps after_account_count+(1+(outer_scan_cost account_row_price (layout_capacity 24) account_scan_body+tail))).
Theorem account_region_at {F} root (start:state 64 F) tail:builder_counts root start ->contextual_budget (reached_ordered root start) storage_outer_tail tail ->
contextual_budget (reached_ordered root start) account_scan_region (account_region_price tail).
Proof.
intros Tables Tail;
intros s r t k [R A] M;destruct(account_count_bound _ _ Tables _ R M A) as (tab & pos & Aw & Slot & Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply (reached_decl_work _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(read_table_count _ _ _ _ _ Aw Slot V) as ->.
eapply (reached_decl_work _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn [eval] in Z;injection Z as <-.
apply (@scan_then_tail F root start _ account_scan_body storage_outer_tail pos account_row_price tail (layout_capacity 24)).
- exact (f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=statement_steps builder_program+(statement_steps builder_after_index+account_region_price tail).
Theorem builder_at {F} root (start:state 64 F) tail:builder_counts root start ->contextual_budget (reached_ordered root start) storage_outer_tail tail ->
contextual_budget (reached_ordered root start) builder_program (builder_price tail).
Proof.
intros Tables Tail s r t k [R A] M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply (reached_decl_work _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply (reached_decl_work _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact (account_region_at _ _ tail Tables Tail _ exit_ finish h (conj AtAccount A) M).
Qed.
End Qa5f.

Module QaYI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qbz QbY Qpc Qh2 QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import Qaph.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition tail_mark (p:prog 64):bool:=match p with Dec key _ _ q=>bool_decide(key=strlit "outer") &&prep_mark q|_=>false end.
Example tail_scope:
forallb(excluded_entry tail_mark below_prep)(functions guestAst)=true /\
excludes_site tail_mark below_prep account_scan_body=true /\
True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example tail_merge_cut:
forallb(cut_entry merge_mark tail_mark below_prep)(functions guestAst)=true /\
before_cut merge_mark tail_mark below_prep tx_body=true /\
before_cut merge_mark tail_mark below_prep storage_outer_tail=false /\
guest_sites merge_mark tx_body=[system_incorporate_call;system_incorporate_call;system_incorporate_call;system_incorporate_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_incorporation_split:exists q,function_body guestFn_incorporate_tx_into_block=Seq builder_incorporation_call q /\excludes_site tail_mark below_prep q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example tail_marked:tail_mark storage_outer_tail=true.
Proof. reflexivity. Qed.
Example tail_loop_split:exists g1 g2 g3,function_body guestFn_update_builder_from_tx=
Dec (strlit "idx") One g1 (Dec (strlit "aw") One g2 (Dec (strlit "cap") One g3 (Dec (strlit "i") One (panLang.Const(n2w 0))
(Seq (While outer_guard account_scan_body) (Dec (strlit "outer") One outer_table_arg prep_storage_scan))))).
Proof.
do 3 eexists;change(function_body guestFn_update_builder_from_tx)with builder_program;rewrite builder_entry_shape;unfold builder_after_index;
rewrite account_scan_shape;unfold after_account_count;rewrite storage_tail_shape;reflexivity.
Qed.
Example tail_site_marks:merge_mark system_incorporate_call=true /\tail_mark system_incorporate_call=false /\tail_mark builder_incorporation_call=false.
Proof. repeat split;reflexivity. Qed.
Example tail_loop_scope:excludes_site tail_mark below_prep (While outer_guard account_scan_body)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma none_code_tail {F}(p:prog 64)(s t:state 64 F):code s=guest_table ->evaluate(p,s)=(None,t) ->code t=guest_table.
Proof. intros C E;exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq p Skip) s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque storage_outer_tail prep_storage_scan account_scan_body excludes_site.
Lemma no_tail {F}(s u:state 64 F) p:code s=guest_table ->excludes_site tail_mark below_prep p=true ->reached p s storage_outer_tail u ->False.
Proof. intros C E R;pose proof(excluded_reach _ _ (proj1 tail_scope) p s _ u C E R)as Bad;rewrite tail_marked in Bad;discriminate Bad. Qed.
Example prep_unmarked:excludes_site tail_mark below_prep prep_storage_scan=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_self {F}(z st:state 64 F):code z=guest_table ->reached storage_outer_tail z storage_outer_tail st ->st=z.
Proof.
intros C R;pose proof R as R0;rewrite storage_tail_shape in R0 at 1;destruct(dec_head _ _ _ _ _ _ _ R0)as[(_ & E)|(v & V & _ & R1)];[exact E|].
exfalso;exact(no_tail (set_var(strlit "outer")v z) st prep_storage_scan C prep_unmarked R1).
Qed.
Local Ltac dec_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(dec_head _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem tail_origin {F}(sys st:state 64 F):
code sys=guest_table ->reached tx_body sys storage_outer_tail st ->
exists inc b first z,reached tx_body sys system_incorporate_call inc /\reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\reached builder_incorporation_call b (While outer_guard account_scan_body) first /\state_frame first=state_frame b /\
evaluate(While outer_guard account_scan_body,first)=(None,z) /\reached builder_incorporation_call b storage_outer_tail z /\st=z.
Proof.
intros C R;destruct tail_merge_cut as(Closed & Root & Bad & Only);destruct tail_site_marks as(_ & N1 & N2).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_call)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(path_code _ _ C _ _ Seen)as Ci.
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(storage_outer_tail=system_incorporate_call)in E;rewrite <-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct tail_incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_tail t st q (none_code_tail _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(storage_outer_tail=builder_incorporation_call)in E;rewrite <-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=function_body guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached builder_incorporation_call b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:state_frame first=state_frame b)by reflexivity.
assert(Cf:code first=guest_table)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2 (seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(no_tail _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(tail_self z st (none_code_tail _ _ _ Cf Ez) In5).
Qed.
End QaYI.

Module QbTr.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc QbZj QT2 Qa5f.
Import Qhm.
Open Scope N_scope.

Import QagY Qal2.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Import Qax Qf4 QdG.
Import Q1m.
Import QL4 QbV QrO QgF.
Import QU7 Qaih QtU.
Import Qa2D Qy9.
Import Qa1q.
Import QDm.
Import QzD QakD QaHQ Qasg Qbq2 QaM3 QyE Qd0 QaL QU Qcy QcE QaD QaC QaT.
Import QwR QW0 QJ QaK6 Qbc1.
Import Qid Q4G.
Import QHh QRY.
Open Scope N_scope.
Import QIO QwR QE5 QrX Qsa Qwv Q2c QDl.
 
Definition change_names:list string:=["bal_ensure_account";"lst_push";"htab_item";"add_storage_write";"remove_storage_write";"get_pre_tx_account";"idx_start_account"].
Definition changed:state2:=List.fold_left (take_stride trial_text) [Sink 300 "add_storage_write";Sink 300 "remove_storage_write"] accounted.
Definition change_values:list N:=Eval vm_compute in List.map (fun f=>match normal_lookup (fst changed) (strlit f) with Some n=>n|None=>0 end) change_names.
Definition change_prices:list (mlstring*N):=List.combine (List.map strlit change_names) change_values.
Lemma change_computed:List.forallb (priced_in (normal_lookup (fst changed))) change_prices=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque accounted.
Lemma changed_good F:good F changed.
Proof. unfold changed;exact(stride_plan_good F _ (trial_text_ok F) _ _ (accounted_good F)). Qed.
Theorem change_prices_ok F:List.Forall (@priced_name F) change_prices.
Proof.
pose proof(proj1(changed_good F)) as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _) change_computed a Ia) as C;unfold priced_in in C.
destruct(normal_lookup (fst changed) (fst a)) as [n|] eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition with_changes (m:summary_map):summary_map:=List.fold_left (fun m a=>m |+ (fst a,snd a)) change_prices m.
Definition storage_map P:summary_map:=List.fold_left (reached_sink sharp_loops sharp_rows 40) (List.map strlit ["stor_lookup";"record_pre_state_read";"get_pre_tx_storage";"idx_start_storage"]) (with_changes (upper_map P)).
Definition entry_price P:option N:=option_map rc (cost (known (storage_map P) sharp_rows) sharp_loops 40 storage_scan_body []).
Local Opaque sharp_low sharp_rows sharp_loops guest_table normal_lookup.
Section Entry.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma changes_kept m:reached_env root start (normal_lookup m) ->reached_env root start (normal_lookup (with_changes m)).
Proof.
unfold with_changes;generalize (change_prices_ok F);generalize change_prices as l;intros l G;revert m;induction l as [|a l IH];intros m E;[exact E|inversion G as [|? ? Ga Gl];subst;cbn [List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply everywhere_reached;exact(Ga ps p sh D).
Qed.
Lemma storage_env P:List.Forall (given_on root start) P ->reached_env root start (normal_lookup (storage_map P)).
Proof.
intro G;unfold storage_map.
exact(reached_sinks_sound root start sharp_low sharp_loops low_env sharp_loops_ok sharp_rows 40 _ _ (sharp_rows_ok F) (changes_kept _ (upper_env root start P G))).
Qed.


End Entry.
Definition fact0 f n:mlstring*N:=(strlit f,n).
Definition entry_total:N:=8612012019493600307814.
Lemma entry_checked:match entry_price [fact0 "decode_witness_to_mpt" 8612008928130364014798] with Some n=>n=?entry_total|None=>false end=true.
Proof. vm_cast_no_check (eq_refl true). Qed.


 
End QbTr.

Module QaLL.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.

Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

Import Qae.
 
Fixpoint alike (fuel:nat)(x y:exp 64):bool:=match fuel with O=>false|S fuel=>match x,y with
| Var Local v,Var Local w=>bool_decide(v=w) ||(bool_decide(v=strlit "a") &&bool_decide(w=strlit "b"))
| panLang.Const v,panLang.Const w=>w2n v=?w2n w
| panLang.Load One e,panLang.Load One f=>alike fuel e f
| LoadByte e,LoadByte f=>alike fuel e f
| Op asm.Add l,Op asm.Add m=>forallb(fun p=>alike fuel(fst p)(snd p))(List.combine l m) &&Nat.eqb(List.length l)(List.length m)
| _,_=>false end end.
Definition kept_name(k:varname):bool:=negb(bool_decide(k=strlit "a")) &&negb(bool_decide(k=strlit "b")).
Definition unequal(e:exp 64):bool:=match e with Cmp NotEqual x y=>alike 9 x y|_=>false end.
Fixpoint sane(p:prog 64):bool:=match p with
| Dec k _ _ q=>kept_name k &&sane q
| Seq p q=>sane p &&sane q
| If e p q=>sane q &&(unequal e ||sane p)
| While _ q=>sane q
| Assign Local k _=>kept_name k
| panLang.Return(panLang.Const w)=>w2n w=?1
| panLang.Skip=>true
| _=>false end.
Example memeq_sane:sane(function_body guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
Section Self.
Context {F:Type}.
Definition pointers(s:state 64 F)(v:word 64):=FLOOKUP(locals s)(strlit "a")=Some(ValWord v) /\FLOOKUP(locals s)(strlit "b")=Some(ValWord v).
Lemma alike_list(s:state 64 F)fuel:(forall x y,alike fuel x y=true ->eval s x=eval s y) ->forall l m,
forallb(fun p=>alike fuel(fst p)(snd p))(List.combine l m)=true ->List.length l=List.length m ->extra.OPT_MMAP(eval s)l=extra.OPT_MMAP(eval s)m.
Proof.
intros IH;induction l as[|x l Il];intros[|y m]H L;try discriminate L;[reflexivity|].
cbn[List.combine forallb fst snd]in H;apply andb_true_iff in H as(H1 & H2);cbn[extra.OPT_MMAP];rewrite(IH _ _ H1),(Il m H2)by(now injection L);reflexivity.
Qed.
Lemma alike_eval(s:state 64 F)v:pointers s v ->forall fuel x y,alike fuel x y=true ->eval s x=eval s y.
Proof.
intros(A & B);induction fuel as[|fuel IH];intros x y H;[discriminate H|cbn[alike]in H].
destruct x;try discriminate H;destruct y;
repeat match type of H with context[match ?z with _=>_ end]=>is_var z;destruct z;try discriminate H end;try discriminate H.
- apply N.eqb_eq,w2n_11 in H as ->;reflexivity.
- apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H as ->;reflexivity|apply andb_true_iff in H as(H1 & H2)].
apply bool_decide_spec in H1;apply bool_decide_spec in H2;subst;cbn[eval];congruence.
- cbn[eval];rewrite(IH _ _ H);reflexivity.
- cbn[eval];rewrite(IH _ _ H);reflexivity.
- apply andb_true_iff in H as(H & L);apply Nat.eqb_eq in L.
cbn[eval];rewrite(alike_list s fuel IH _ _ H L);reflexivity.
Qed.
Lemma unequal_eval(s:state 64 F)v e w:pointers s v ->unequal e=true ->eval s e=Some(ValWord w) ->w=n2w 0.
Proof.
intros P U E;destruct e;try discriminate U;match goal with c:cmp|-_=>destruct c end;try discriminate U;unfold unequal in U.
cbn[eval]in E;rewrite(alike_eval s v P 9%nat _ _ U)in E.
match type of E with context[eval s ?y]=>destruct(eval s y)as[[[z]| |]|];try discriminate E end.
cbn[word_cmp]in E;rewrite(proj2(bool_decide_spec(z=z))eq_refl)in E;cbn in E;now injection E.
Qed.
Definition answered(v:word 64)(r:option(panSem.result 64))(t:state 64 F):Prop:=match r with
| None|Some panSem.Continue|Some panSem.Break=>pointers t v|Some(panSem.Return w)=>w=ValWord(n2w 1)|_=>True end.
Lemma not_same(k n:varname):negb(bool_decide(k=n))=true ->k<>n.
Proof. intros H ->;rewrite(proj2(bool_decide_spec(n=n))eq_refl)in H;discriminate H. Qed.
Lemma kept_lookup k(l:fmap varname (panSem.v 64))o n:kept_name k=true ->n=strlit "a" \/n=strlit "b" ->FLOOKUP(res_var l(k,o))n=FLOOKUP l n.
Proof.
intros K N0;unfold kept_name in K;apply andb_true_iff in K as(K1 & K2);apply not_same in K1;apply not_same in K2.
destruct o as[o|];cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E|_];try reflexivity;destruct N0;congruence.
Qed.
Theorem self_answers:forall c p(s t:state 64 F)r v,clock s<=c ->sane p=true ->pointers s v ->evaluate(p,s)=(r,t) ->answered v r t.
Proof.
induction c as[c IHc]using(well_founded_induction N.lt_wf_0).
fix IH 1;intros p s t r v Ck Ok P E;rewrite evaluate_eqn in E;destruct p;try discriminate Ok;cbn[sane]in Ok;cbn[evaluate_body]in E.
all:try(match type of E with(None,_)=_=>injection E as <- <-;exact P end).
- apply andb_true_iff in Ok as(K & Ok);destruct(eval s e)as[w|];[|injection E as <- <-;exact I].
destruct(bool_decide _);[|injection E as <- <-;exact I].
match type of E with context[evaluate(p,?u)]=>destruct(evaluate(p,u))as[o z]eqn:B end.
injection E as <- <-;apply(IH p _ _ _ v)in B;[|exact Ck|exact Ok|].
+ assert(Pz:pointers z v ->pointers(set_locals(res_var(locals z)(m,FLOOKUP(locals s)m))z)v).
{ intros(A1 & A2);split;cbn[set_locals locals];rewrite kept_lookup by(auto);assumption. }
destruct o as[[]|];cbn[answered]in*;auto.
+ destruct P as(A1 & A2);unfold kept_name in K;apply andb_true_iff in K as(K1 & K2);apply not_same in K1;apply not_same in K2.
split;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- match goal with k:varkind|-_=>destruct k;[|discriminate Ok] end.
destruct(eval s e)as[w|];[|injection E as <- <-;exact I].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|exact I].
destruct P as(A1 & A2);unfold kept_name in Ok;apply andb_true_iff in Ok as(K1 & K2);apply not_same in K1;apply not_same in K2.
split;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- apply andb_true_iff in Ok as(O1 & O2);rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o z]eqn:B;pose proof(IH p1 _ _ _ v Ck O1 P B)as X.
destruct o as[o|];[injection E as <- <-;exact X|].
exact(IH p2 _ _ _ v(N.le_trans _ _ _(evaluate_clock _ _ _ _ B)Ck)O2 X E).
- apply andb_true_iff in Ok as(O2 & O1);destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;exact I].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;[exact(IH p2 _ _ _ v Ck O2 P E)|].
apply orb_true_iff in O1 as[U|O1];[|exact(IH p1 _ _ _ v Ck O1 P E)].
rewrite(proj2(bool_decide_spec _)(unequal_eval s v e w P U G))in Z;discriminate Z.
- destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;exact I].
destruct(negb _);[|injection E as <- <-;exact P].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact I|apply N.eqb_neq in Z;rewrite fix_clock_evaluate in E].
destruct(evaluate(p,dec_clock s))as[o z]eqn:B.
assert(Cd1:clock(dec_clock s)<=c)by(change(clock s-1<=c);lia).
pose proof(IH p _ _ _ v Cd1 Ok P B)as X.
pose proof(evaluate_clock _ _ _ _ B)as T;change(clock z<=clock s-1)in T.
destruct o as[[]|];try solve[injection E as <- <-;exact X];
refine(IHc(clock z)_(While e p)z t r v(N.le_refl _)Ok X E);lia.
- destruct e;try discriminate Ok;cbn[eval]in E;apply N.eqb_eq in Ok.
destruct(_<=?_)in E;injection E as <- <-;[|exact I].
cbn[answered];f_equal;f_equal;apply w2n_11;rewrite Ok;reflexivity.
Qed.
Theorem memeq_self(s t:state 64 F)v w:pointers s v ->evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return w),t) ->w=ValWord(n2w 1).
Proof. intros P E;exact(self_answers _ _ s t _ v(N.le_refl _)memeq_sane P E). Qed.
End Self.
End QaLL.

Module QaIm.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.

Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Open Scope N_scope.

Import Qae.
Import QbP.
Import QaLL.
Local Opaque evaluate guest_table guestAst.
 
Definition code_of f p:=option_map(fun d=>fst(snd d))(FLOOKUP guest_table(strlit f))=Some p.
Local Ltac decl:=vm_compute;reflexivity.
Lemma optional_code:code_of "ws_get_account_optional"(function_body guestFn_ws_get_account_optional). Proof. decl. Qed.
Lemma alloc_code:code_of "alloc"(function_body guestFn_alloc). Proof. decl. Qed.
Lemma equal_code:code_of "memeq"(function_body guestFn_memeq). Proof. decl. Qed.
Lemma root_code:code_of "ws_storage_root_of"(function_body guestFn_ws_storage_root_of). Proof. decl. Qed.
Section Kept.
Context {F:Type}.
Lemma called_code(s:state 64 F)f args body ls rt p:mapped s ->entry_call s(strlit f)args body ls rt ->code_of f p ->body=p.
Proof.
intros M(vs & _ & L & _)D;unfold code_of in D;unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP guest_table(strlit f))as[[ps [b r]]|];[|discriminate L].
destruct(_ && _)%bool in L;[|discriminate L];cbn in D;congruence.
Qed.
Lemma seq_return p q(s t:state 64 F)v:evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->
evaluate(p,s)=(Some(panSem.Return v),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:B;[left;exact E|right;exists u;auto].
Qed.
Lemma guard_return g e(s t:state 64 F)v:evaluate(If g(panLang.Return e)(panLang.Skip),s)=(Some(panSem.Return v),t) ->eval s e=Some v /\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|discriminate E].
destruct(eval s e)as[x|];[|discriminate E];destruct(_<=?_)in E;[|discriminate E];injection E as <- <-;split;reflexivity.
Qed.
Lemma guard_pass g e(s u:state 64 F):evaluate(If g(panLang.Return e)(panLang.Skip),s)=(None,u) ->u=s /\eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- apply bool_decide_spec in Z as ->;injection E as <-;split;reflexivity.
- destruct(eval s e);[destruct(_<=?_)in E|];discriminate E.
Qed.
Lemma alloc_room(s t:state 64 F)v:mapped s ->has_heap s ->has_word s(strlit "n")(n2w 56) ->evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return v),t) ->room t+56<=room s /\has_heap t.
Proof.
intros M(low & H)N0 E;destruct(room_pointer low s H)as(hp & (hq & Hq & Lo & Hi) & R).
destruct(heap_alloc_return s t(n2w 56)v(proj1 M)N0 E)as(p & P & Up & Top & _ & _ & G).
rewrite Hq in P;injection P as <-;pose proof(Up Hi)as Up'.
assert(P2:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(heap_next hq(n2w 56))))by(rewrite G,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
rewrite(room_at s hq Hq Hi),(room_at t _ P2 Top);change(w2n(n2w 56:word 64))with 56 in Up'.
split;[lia|exists(w2n(heap_next hq(n2w 56)));eexists;split;[exact P2|split;[apply N.le_refl|exact Top]]].
Qed.
Definition optional_rest:=match function_body guestFn_ws_get_account_optional with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition optional_alloc:=match optional_rest with Seq _ q=>q|_=>panLang.Skip end.
Definition optional_fill:=match optional_alloc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma optional_keeps(s t:state 64 F)v:mapped s ->has_heap s ->evaluate(function_body guestFn_ws_get_account_optional,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w 1) \/room t+56<=room s.
Proof.
intros M H E.
match type of E with evaluate(?p,_)=_=>let q:=eval cbn in p in change p with q in E end.
destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & En & B & Q & G).
assert(Fb:floor_ok body=true).
{ destruct En as(vs & _ & L & _);unfold lookup_code in L;rewrite(proj1 M)in L.
assert(X:match FLOOKUP guest_table(strlit "ws_account_leaf")with Some(_,(p,_))=>floor_ok p|None=>false end=true)by decl.
destruct(FLOOKUP guest_table _)as[[ps [b r]]|];[|discriminate X];destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _ _;exact X. }
destruct(floor_room body _ z _ Fb(M:mapped(set_locals ls(dec_clock s)))H B eq_refl)as(R1 & H1).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ B M).
change(room(set_locals ls(dec_clock s)))with(room s)in R1.
destruct(seq_return _ _ _ _ _ Q)as[Q1|(u & Q1 & Q2)].
{ left;destruct(guard_return _ _ _ _ _ Q1)as(V & _);cbn[eval]in V;now injection V. }
right;destruct(guard_pass _ _ _ _ Q1)as(-> & _).
match type of Q2 with evaluate(_,?u)=_=>assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact H1;change(room z)with(room u)in R1;revert Mu Hu R1 Q2;generalize u end.
intros u Mu Hu R1 Q2;destruct(bound_return _ _ _ _ _ _ _ _ Q2)as(b2 & l2 & r2 & w & z2 & y2 & En2 & B2 & Q3 & G2).
pose proof(called_code _ _ _ _ _ _ _ Mu En2 alloc_code)as ->.
assert(Nw:has_word(set_locals l2(dec_clock u))(strlit "n")(n2w 56)).
{ destruct En2 as(vs & A & L & _);cbn[extra.OPT_MMAP eval]in A;injection A as <-;rewrite(proj1 Mu)in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & X & Y & _);injection X as <-;exact Y. }
destruct(alloc_room _ z2 w(Mu:mapped(set_locals l2(dec_clock u)))Hu Nw B2)as(R2 & H2);change(room(set_locals l2(dec_clock u)))with(room u)in R2.
assert(Mz2:mapped z2)by exact(mapped_preserved _ _ _ _ B2 Mu).
assert(Ff:floor_ok optional_fill=true)by decl.
pose proof(proj1(floor_room optional_fill _ y2 _ Ff(Mz2:mapped(set_var(strlit "a")w(set_locals(locals u)z2)))H2 Q3 eq_refl))as R3.
change(room(set_var(strlit "a")w(set_locals(locals u)z2)))with(room z2)in R3.
assert(room t=room y)by(unfold room;rewrite G;reflexivity);assert(room y=room y2)by(unfold room;rewrite G2;reflexivity);lia.
Qed.
Theorem root_keeps(s t:state 64 F)v:mapped s ->has_heap s ->evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
FLOOKUP(globals t)(strlit "empty_trie_root")=Some v \/room t+56<=room s.
Proof.
intros M H E.
match type of E with evaluate(?p,_)=_=>let q:=eval cbn in p in change p with q in E end.
destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & En & B & Q & G).
pose proof(called_code _ _ _ _ _ _ _ M En optional_code)as ->.
destruct(seq_return _ _ _ _ _ Q)as[Q1|(u & Q1 & Q2)].
{ left;destruct(guard_return _ _ _ _ _ Q1)as(V & Gy);cbn[eval]in V;rewrite G,Gy;exact V. }
destruct(guard_pass _ _ _ _ Q1)as(-> & Ne).
destruct(optional_keeps _ z rv(M:mapped(set_locals ls(dec_clock s)))H B)as[->|R].
{ exfalso;cbn[eval set_var set_locals locals]in Ne;rewrite FLOOKUP_UPDATE in Ne;destruct(decide _)as[_|X];[|exact(X eq_refl)].
cbn[word_cmp ValWord]in Ne;match type of Ne with context[bool_decide ?P]=>rewrite(proj2(bool_decide_spec P)eq_refl)in Ne end;cbn in Ne;injection Ne as X;vm_compute in X;discriminate X. }
right;change(room(set_locals ls(dec_clock s)))with(room s)in R.
rewrite evaluate_eqn in Q2;cbn[evaluate_body]in Q2;destruct(eval _ _)in Q2;[|discriminate Q2];destruct(_<=?_)in Q2;[|discriminate Q2];injection Q2 as _ <-.
assert(room t=room z)by(unfold room;rewrite G;reflexivity);lia.
Qed.
End Kept.
End QaIm.

Module Q45.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx QqZ QtE Qd0 Qli.

Import SourceSemantics.
Import QkT QTs QaB.
Import Qgu Qrz.

Import QaM QOp.
Import QZ QRs QcG QaF QaO.
Import string.
Import mlstring.
Import Ast.
Import QRs QcG QaF QaO QZ3 QT Qyi.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import QZC Qd3 QQ QaF QaO QgF QdG Qhm QcG Qbf Qpy Qaa QJ Qbu Qgy QaA Qcy Qa5 Qao Qbs QgT.
Import Qbof Qbog QbAQ QaL Qci QU QW0.
Import QkT Qgu QOp Qd0 Qyi Q2d QaU7.
Import QuS QM4 QaqK Q5H QXQ Qal2 QanA QaV5 QamJ Q37 Qanc QaMj QT2.
Import QE5 QrX Qsa Qwv.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qawx QQN QxF QvP Qat0.
Open Scope N_scope.
Import QgT Q1m QbTr QwR QaDC QaLL QaIm.

Import Q2c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Section From.
Context {F:Type}(C:N).
Definition paid_from R (s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
k+owed C r t<=b+C*R /\(resumes r=true ->has_heap t).
Lemma bind_from R key sh f args q (s:state 64 F)a b:mapped s ->has_heap s ->room s<=R ->
(forall body ls rt,entry_call s f args body ls rt ->floor_ok body=true /\
forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work statement_steps body(set_locals ls(dec_clock s))=Some k ->k<=a) ->
(forall body ls rt v z,entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->
mapped z ->has_heap z ->room z<=room s ->paid_from R(set_var key v(set_locals(locals s)z))q b) ->
paid_from R s(DecCall key sh f args q)(statement_steps(DecCall key sh f args q)+(a+b)).
Proof.
intros M H LR P Q r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
destruct(P _ _ _ En)as(Fl & Bd).
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
pose proof(Bd _ _ _ eq_refl Good J)as X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
assert(Y:resumes o=true ->room z<=room s /\has_heap z) by exact(floor_room body _ z o Fl(M:mapped(set_locals ls(dec_clock s)))H B).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection W as <-;injection E as <- <-;split;[cbn [owed resumes];try change(room(empty_locals z))with(room z);try(pose proof(proj1(Y eq_refl)));nia|try discriminate;intros _;exact(proj2(Y eq_refl))]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;
destruct(Q body ls rt v z En B ltac:(congruence) ltac:(congruence) Mz (proj2(Y eq_refl)) (proj1(Y eq_refl)) o2 y h Qe) as (X2 & Y2);
[injection E as <- _;exact good|exact Hw|] end.
injection E as <- <-;injection W as <-;split;[lazymatch goal with |-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y) end;nia|exact Y2].
Qed.
Lemma kept_from R (s:state 64 F)p n b c:mapped s ->has_heap s ->floor_ok p=true ->room s+c<=R ->
(forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->k<=n) ->n<=b+c*C ->paid_from R s p b.
Proof.
intros M H Fl LR P Le r t k E good W;pose proof(P r t k E good W)as X.
split;[|intro G;exact(proj2(floor_room p s t r Fl M H E G))].
unfold owed;destruct(resumes r)eqn:G;[pose proof(proj1(floor_room p s t r Fl M H E G));nia|nia].
Qed.
Lemma leave_from R (s:state 64 F)g e q w v:has_heap s ->room s<=R ->eval s g=Some(ValWord w) ->w<>n2w 0 ->eval s e=Some v ->size_of_sh_with_ctxt(structs s)(shape_of v)<=?32=true ->
paid_from R s(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)(statement_steps(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)+(statement_steps(If g(panLang.Return e)(@panLang.Skip 64))+statement_steps(panLang.Return e:prog 64))).
Proof.
intros H LR G Nz Ev Sz r t k E _ W.
assert(B:evaluate(If g(panLang.Return e)(@panLang.Skip 64),s)=(Some(panSem.Return v),empty_locals s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbv beta iota delta[ValWord];match goal with |-context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|cbn[negb];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Ev,Sz;reflexivity]. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,B in E;injection E as <- <-.
rewrite source_work_unfold in W;cbn[work_layer]in W;rewrite B,G in W;cbv beta iota delta[ValWord]in W;match type of W with context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|].
split;[|intros _;exact H].
change(owed C(Some(panSem.Return v))(empty_locals s))with(C*room s);cbn[negb prefix_grade option_map]in W.
assert(X:forall a b:N,Some a=Some b ->a=b)by(intros ? ? [=];assumption);apply X in W;clear X;nia.
Qed.
End From.
Definition read_body:=function_body guestFn_ws_get_storage.
Definition read_rest:=match read_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_same:=match read_rest with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_tail:=match read_same with Seq _ q=>q|_=>panLang.Skip end.
Section Read.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Theorem read_paid a n m b:reached_budget root start(function_body guestFn_ws_storage_root_of)a ->reached_budget root start(function_body guestFn_memeq)n ->
reached_budget root start read_rest m ->m<=b+56*C ->
statement_steps read_rest+(n+100)<=b ->
returns_paid C root start read_body(statement_steps read_body+(a+b)).
Proof.
intros A N0 Rest Le Small s Re M H.
change(paid_from C(room s)s(DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]read_rest)(statement_steps read_body+(a+b))).
refine(bind_from C(room s)_ _ _ _ _ s a b M H(N.le_refl _)_ _).
{ intros body ls rt En;pose proof(called_code _ _ _ _ _ _ _ M En root_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(A _ r t k(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ _ _ _ _ En))M E good W)]. }
intros body ls rt v z En B S1 S2 Mz Hz Rz;pose proof(called_code _ _ _ _ _ _ _ M En root_code)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B S1 S2):reached root start read_rest _)as Ru.
set(u:=set_var(strlit "root")v(set_locals(locals s)z))in *.
assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact Hz;change(room z)with(room u)in Rz.
destruct(root_keeps(set_locals ls(dec_clock s))z v M H B)as[Em|Kept].
2:{ change(room z)with(room u)in Kept;change(room(set_locals ls(dec_clock s)))with(room s)in Kept.
refine(kept_from C(room s)u read_rest m b 56 Mu Hu _ Kept _ Le);[vm_compute;reflexivity|intros r t k E good W;exact(Rest u r t k Ru Mu E good W)]. }
assert(Vr:FLOOKUP(locals u)(strlit "root")=Some v)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
change(FLOOKUP(globals u)(strlit "empty_trie_root")=Some v)in Em.
assert(V:exists w,v=ValWord w)by(destruct v as[[w]| |];try discriminate S1;exists w;reflexivity);destruct V as(w & ->).
assert(Args:forall vs,extra.OPT_MMAP(eval u)[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]=Some vs ->vs=[ValWord w;ValWord w;ValWord(n2w 32)]).
{ intros vs X;cbn[extra.OPT_MMAP eval]in X;rewrite Vr,Em in X;now injection X. }
assert(Small':b=statement_steps read_rest+(n+(b-(statement_steps read_rest+n))))by lia;rewrite Small'.
change(paid_from C(room s)u(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]read_same)(statement_steps read_rest+(n+(b-(statement_steps read_rest+n))))).
refine(bind_from C(room s)_ _ _ _ _ u n _ Mu Hu Rz _ _).
{ intros body ls1 rt1 En1;pose proof(called_code _ _ _ _ _ _ _ Mu En1 equal_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(N0 _ r t k(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ _ _ _ _ En1))Mu E good W)]. }
intros body ls1 rt1 v1 z1 En1 B1 _ _ Mz1 Hz1 Rz1;pose proof(called_code _ _ _ _ _ _ _ Mu En1 equal_code)as ->.
assert(Pt:pointers(set_locals ls1(dec_clock u))w).
{ destruct En1 as(vs & X & L & _);apply Args in X;subst vs;unfold lookup_code in L;rewrite(proj1 Mu),QL3.memeq_lookup in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _.
split;reflexivity. }
pose proof(memeq_self _ z1 w v1 Pt B1)as ->.
set(u2:=set_var(strlit "eq")(ValWord(n2w 1))(set_locals(locals u)z1)).
assert(Hu2:has_heap u2)by exact Hz1;change(room z1)with(room u2)in Rz1.
assert(G2:eval u2(Cmp NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ assert(Q:FLOOKUP(locals u2)(strlit "eq")=Some(ValWord(n2w 1)))by(unfold u2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
cbn[eval];rewrite Q;vm_compute;reflexivity. }
assert(Nz:n2w 1<>(n2w 0:word 64)).
{ intro X;pose proof(eq_refl:w2n(n2w 1:word 64)=1)as W1;rewrite X in W1;assert(W0:w2n(n2w 0:word 64)=0)by reflexivity;rewrite W0 in W1;lia. }
set(zero:=panLang.Const(n2w 0):exp 64).
pose proof(leave_from C(room s)u2(Cmp NotEqual(Var Local(strlit "eq"))zero)(panLang.RStruct[zero;zero;zero;zero])read_tail(n2w 1)
(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)])Hu2(N.le_trans _ _ _ Rz1 Rz)G2 Nz eq_refl eq_refl)as X.
intros r t k E good W;destruct(X r t k E good W)as(X1 & X2);split;[|exact X2].
eapply N.le_trans;[exact X1|apply N.add_le_mono_r].
match goal with |-?l<=_=>assert(Lc:l<=100)by(apply N.leb_le;vm_compute;reflexivity) end;lia.
Qed.
End Read.
 
Definition decoder_fact:=fact0 "decode_witness_to_mpt" 8612008928130364014798.
Definition entry_map:=storage_map[decoder_fact].
Definition read_flat:=(plain_at entry_map(function_body guestFn_ws_storage_root_of),normal_lookup entry_map(strlit "memeq"),plain_at entry_map read_rest).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(statement_steps read_rest+(n+100))(m-56*C) in Some(statement_steps read_body+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name) then read_price C else None.
Definition pre_price C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(low_rate C)no_mark 60(function_body guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name) then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(top_rate C)no_mark 60(function_body guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name) then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(full_rate C)no_mark 60 storage_scan_body.
Local Opaque sharp_low sharp_rows sharp_loops paid_quote normal_lookup entry_map.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Dec:given_on root start decoder_fact.
Lemma entry_env:reached_env root start(normal_lookup entry_map).
Proof. exact(storage_env root start[decoder_fact](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->returns_paid C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq (a b:N):Some a=Some b ->a=b.
Proof. intros [=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->returns_paid C root start read_body n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl & Q3);apply pair_equal_spec in Fl as(Q1 & Q2).
refine(read_paid root start C a m r _(plain_at_ok root start entry_map entry_env _ _ Q1)_(plain_at_ok root start entry_map entry_env _ _ Q3)_(N.le_max_l _ _));[|match goal with |-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QL3.memeq_lookup Q2).
Qed.
Lemma code_paid(f:string)p n:code_of f p ->returns_paid C root start p n ->forall ps body rt,FLOOKUP guest_table(strlit f)=Some(ps,(body,rt)) ->returns_paid C root start body n.
Proof. intros D P ps body rt L;unfold code_of in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:code_of "ws_get_storage"read_body. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:code_of "get_pre_tx_storage"(function_body guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:code_of "idx_start_storage"(function_body guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP guest_table f=Some(ps,(body,rt)) ->rate f=Some n ->returns_paid C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(plain_at entry_map)(normal_lookup entry_map)rate no_mark 60 p=Some n ->returns_paid C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(plain_at entry_map)(normal_lookup entry_map)rate no_mark root start(plain_at_ok root start entry_map entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->returns_paid C root start storage_scan_body n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition storage_rate:N:=154000000000000000000.
Definition storage_row_price:N:=2058489716136612.
Lemma storage_row_checked:match entry_rate storage_rate with Some n=>n=?storage_row_price|None=>false end=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma paid_inside {F} C root(start:state 64 F)q z p n:reached root start q z ->returns_paid C root start p n ->returns_paid C q z p n.
Proof. intros At P s Re M H;exact(P s(reached_trans _ _ _ _ _ _ At Re)M H). Qed.
 
Theorem storage_row_rate:covered_starts(fun _ _ s0 k=>returns_paid storage_rate QG.entry_call(set_clock k s0)storage_scan_body storage_row_price).
Proof.
refine(covered_map _ _ _ decoder_capped);intros input ctxt s0 k D.
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)storage_rate _ _ Q).
intros ps p sh E;change(fst decoder_fact)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "decode_witness_to_mpt"))=Some QDl.decoder_body) by (vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Q45.

Module QazJ.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.

Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaV8 Qa5f QbY Qbz QaYI.
Import HostMemory.
Import QBv QrX Qsa Qwv QDl QVR QaCz Qvt QFv Q45.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Definition accounts_at {F}(b:state 64 F):=has_heap b /\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot b tx 16 acc /\leaf_table_slot b acc 24 c /\w2n c<=2097152.
Section Pointwise.
Context {F:Type}.
Variable C:N.
Lemma rate_at (D:N)(s:state 64 F)p b:C<=D ->floor_ok p=true ->mapped s ->has_heap s ->paid_at C s p b ->paid_at D s p b.
Proof.
intros Le Ok M H P r t k E Nt W;destruct(P r t k E Nt W)as(X & Y);split;[|exact Y].
unfold owed in *;destruct(resumes r)eqn:R;[pose proof(proj1(floor_room p s t r Ok M H E R));replace D with(C+(D-C))by lia;nia|nia].
Qed.
End Pointwise.
Definition account_loop:prog 64:=While(table_guard(strlit "i")(strlit "cap"))account_scan_body.
Definition builder_paid_price tail:N:=statement_steps builder_program+(statement_steps builder_after_index+(statement_steps account_scan_region+(statement_steps after_account_count+
(1+((statement_steps account_loop+(statement_steps account_loop+account_row_price)*2097152)+tail))))).
Lemma account_body_floor:floor_ok account_scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma account_loop_split:after_account_count=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq account_loop storage_outer_tail).
Proof. reflexivity. Qed.
Local Opaque account_scan_body storage_outer_tail source_work.
Lemma table_loaded {F}(z:state 64 F)tx acc v:FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot z tx 16 acc ->eval z account_table_arg=Some v ->v=ValWord acc.
Proof.
intros Ts(Ds & Gs)V;unfold account_table_arg in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _) in V;[|discriminate V];unfold gas_cell in Gs.
change(n2w 16+n2w 0)%w with(n2w 16:word 64)in V;rewrite Gs in V;injection V as <-;reflexivity.
Qed.
 
Theorem builder_paid {F}(C:N)(s:state 64 F)tail:mapped s ->accounts_at s ->
(forall z,reached builder_program s storage_outer_tail z ->mapped z ->has_heap z ->paid_at C z storage_outer_tail tail) ->
paid_at C s builder_program(builder_paid_price tail).
Proof.
intros M(H & tx & acc & m & Ts & Slot & Cell & Le)Tail;unfold builder_paid_price.
pose proof(reached_root builder_program s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(statement_steps builder_program)with(statement_steps(Dec(strlit "idx")One(Var Global(strlit "bal_index"))builder_after_index))by(rewrite <-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in *;unfold builder_after_index in *.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(table_loaded y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in *.
assert(Az:has_word z(strlit "aw")acc)by(unfold has_word;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:leaf_table_slot z acc 24 m)by exact Cell.
replace(statement_steps account_scan_region)with(statement_steps(Dec(strlit "cap")One(table_length_arg(strlit "aw"))after_account_count))by(rewrite <-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-* at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(read_table_count z _ acc m c Az Cz Vc)as ->.
rewrite account_loop_split in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as <-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in * end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(at_mono C u _ _ _(count_rounds C builder_program s u(strlit "i")(strlit "cap")account_scan_body account_row_price m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(paid_flat C _ _ _ _ account_body_floor(everywhere_reached _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+ unfold has_word;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold has_word;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+ apply N.add_le_mono_l,N.mul_le_mono_l;exact Le.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop storage_outer_tail)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End QazJ.

Module Qblo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qpc QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import Qaph QavO.
Import Qbz QbY Qh2 Qaq8 QbiF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition top_mark(p:prog 64):bool:=match p with Dec k _ (Var Global g) _=>bool_decide(k=strlit "idx") &&bool_decide(g=strlit "bal_index")|_=>false end.
Example top_scope:
forallb(excluded_entry top_mark below_prep)(functions guestAst)=true /\
match builder_program with Dec _ _ _ q=>excludes_site top_mark below_prep q|_=>false end=true.
Proof. split;vm_compute;reflexivity. Qed.
Example top_merge_cut:
forallb(cut_entry merge_mark top_mark below_prep)(functions guestAst)=true /\
before_cut merge_mark top_mark below_prep tx_body=true /\
before_cut merge_mark top_mark below_prep builder_program=false /\
guest_sites merge_mark tx_body=[system_incorporate_call;system_incorporate_call;system_incorporate_call;system_incorporate_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_cut:
forallb(cut_entry sys_merge_mark top_mark below_prep)(functions guestAst)=true /\
before_cut sys_merge_mark top_mark below_prep sys_body=true /\
before_cut sys_merge_mark top_mark below_prep builder_program=false /\
guest_sites sys_merge_mark sys_body=[system_incorporate_then_mark;system_incorporate_then_mark].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_tail:exists q,system_incorporate_then_mark=Seq system_incorporate_call q /\excludes_site top_mark below_prep q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_incorporation_split:exists q,function_body guestFn_incorporate_tx_into_block=Seq builder_incorporation_call q /\excludes_site top_mark below_prep q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_marked:top_mark builder_program=true.
Proof. vm_compute;reflexivity. Qed.
Example top_site_marks:top_mark system_incorporate_call=false /\top_mark builder_incorporation_call=false /\top_mark system_incorporate_then_mark=false.
Proof. repeat split;reflexivity. Qed.
Example top_decl:FLOOKUP guest_table(strlit "update_builder_from_tx")=Some([],(builder_program,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque builder_program excludes_site system_incorporate_then_mark.
Lemma top_code {F}(p:prog 64)(s t:state 64 F):code s=guest_table ->evaluate(p,s)=(None,t) ->code t=guest_table.
Proof. intros C E;exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq p Skip) s) (seq_right_run _ _ _ _ E))). Qed.
Lemma no_top {F}(s u:state 64 F) p:code s=guest_table ->excludes_site top_mark below_prep p=true ->reached p s builder_program u ->False.
Proof. intros C E R;pose proof(excluded_reach _ _ (proj1 top_scope) p s _ u C E R)as Bad;rewrite top_marked in Bad;discriminate Bad. Qed.
Example top_unfold:exists sh e q,builder_program=Dec(strlit "idx")sh e q /\excludes_site top_mark below_prep q=true.
Proof. do 3 eexists;split;[vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Lemma top_self {F}(z st:state 64 F):code z=guest_table ->reached builder_program z builder_program st ->st=z.
Proof.
intros C R;destruct top_unfold as(sh & e & q & E & X);rewrite E in R at 1;destruct(dec_head _ _ _ _ _ _ _ R)as[(_ & S)|(v & V & _ & R1)];[exact S|].
exfalso;exact(no_top (set_var(strlit "idx")v z) st q C X R1).
Qed.
 
Lemma top_from_call {F}(inc st:state 64 F):code inc=guest_table ->reached system_incorporate_call inc builder_program st ->
exists b,reached system_incorporate_call inc builder_incorporation_call b /\state_frame b=state_frame inc /\state_frame st=state_frame b.
Proof.
intros Ci Path;destruct top_site_marks as(N1 & N2 & _).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(builder_program=system_incorporate_call)in E;rewrite <-E in N1;rewrite top_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct top_incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))as Build.
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q (top_code _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(builder_program=builder_incorporation_call)in E;rewrite <-E in N2;rewrite top_marked in N2;discriminate N2. }
assert(E2:body2=builder_program).
{ unfold lookup_code in L2;rewrite Cb,top_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
subst body2;exists b;split;[exact Build|split;[reflexivity|]].
rewrite(top_self (set_locals ls2(dec_clock b)) st Cb In4);reflexivity.
Qed.
Theorem builder_origin {F}(sys st:state 64 F):code sys=guest_table ->reached tx_body sys builder_program st ->
exists inc b,reached tx_body sys system_incorporate_call inc /\reached system_incorporate_call inc builder_incorporation_call b /\state_frame b=state_frame inc /\state_frame st=state_frame b.
Proof.
intros C R;destruct top_merge_cut as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_call)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(top_from_call inc st(path_code _ _ C _ _ Seen)Path)as(b & A);exists inc,b;exact(conj Seen A).
Qed.
Theorem system_builder_origin {F}(sys st:state 64 F):code sys=guest_table ->reached sys_body sys builder_program st ->
exists inc b,reached sys_body sys system_incorporate_then_mark inc /\reached system_incorporate_call inc builder_incorporation_call b /\state_frame b=state_frame inc /\state_frame st=state_frame b.
Proof.
intros C R;destruct top_sys_cut as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_then_mark)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(path_code _ _ C _ _ Seen)as Ci.
destruct top_sys_tail as(q & Eq & Xq);pose proof(proj2(proj2 top_site_marks))as N3.
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[In1b|(t & Et & Later)]].
{ exfalso;pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q (top_code _ _ _ Ci Et) Xq Later). }
destruct(top_from_call inc st Ci In1b)as(b & A);exists inc,b;exact(conj Seen A).
Qed.
End Qblo.

Module QbeN.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QEP QaO QaF Qag Qf9 Qax Qdy Qce.
Import Qah9 QTW QV7 QbB.
Import QGq QSd QaZ Qbm.
Import Qah0 Q8T Qb7 Qan.
Import Qbc Qcj QcV Qb3 Qqn QtK QEK QmD QdW Qay.
Import QkO QHZ QQj QG3.
Import QMd QbJ Qas QdH Qbx Qat QZR Qcy.
Import QFU QcI.
Import QbN QjK QiQ QSp Qf1 Qih Qfb QG2 Qgd Qdg QSP.
Import Qh2 Qe8 Qcr QcF Qib QZ QS4 Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qyr QTY.
Import Qsm QmJ QT QU QbZ Qap Qso QlX Qp4 Qai QcC QtA QeD Qdh Qi6 Qad Qau.
Import Qrh QK1.
Import Qkt QaD QaX Qam QaG QWQ Qpc Qez Qbu Qjn QaY QbY Qac Qbz Qi3.
Import Qae.
Import Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd.
Import QJz.
Import Qid QHh Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QavO Q8L.
Import QafC Qa7D Qaq8 Qbt3 QaQt Qbxk QqH Qaok Qlw Qvj QXt.
Import QagY QwR QbAS QaYI QaMk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem joint_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
merge_scan_inputs start lower ->
forall sys (z:S),reached QG.entry_call start tx_body sys ->reached tx_body sys storage_outer_tail z ->lower+1<=clock z ->joint_at(lower+1)z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(tail_origin sys z (path_code _ _ (proj1 M) _ _ Root) At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(path_clock_bound _ _ _ _ Visit)as T2;pose proof(path_clock_bound _ _ _ _ Build)as T3;pose proof(path_clock_bound _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(count_initial_order input ctxt s0 k (lower+1) sys bo arr pl rows n bs cell D U P Places Root ltac:(lia) State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:entry_cache start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(incorporation_after_output start inc (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(count_owner_cache start sys o inc inc bs pl rows n bo arr M Root Route (ex_intro _ cell Cat) Cache _).
destruct(packet_scan_entry_from_work out start sys o inc inc bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(builder_directory_apart out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr (lower+1) D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA (ex_intro _ cell Cat))as(tx & msg & fence & first & h0 & outer & sources & Dir & (owns & Tabs & Cover) & All);[|exact Before|exact Tail|].
{ intros o Init To;exact(packet_scan_entry_from_work out start sys o inc b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected
(packet_work_at_builder out sys inc b bs pl rows n bo arr Frame Work)). }
exact(joint_from_directory start z1 bs tx msg fence first owns h0 outer sources (lower+1) M
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Route(reached_trans _ _ _ _ _ _ Build Tail))) Tabs Cover Dir All).
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_joint:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0) tx_body sys ->reached tx_body sys storage_outer_tail z ->joint_counts z).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys z Root At.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(merge_scans_from_history input ctxt s0 (k+1) 0 D Meter Runs (N.le_0_l _) U1 P1)as Scans.
exact(joint_more 1 z(joint_from_scans input ctxt s0 (k+1) 0 D U1 P1 Scans (more_clock 1 sys) (more_clock 1 z)
(more_reached 1 _ _ _ _ Root) (more_reached 1 _ _ _ _ At) (N.le_add_l _ _))).
Qed.
End Facts.
End QbeN.

Module QbiH.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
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
Import QT QN QJ QEP Qb3 QaO QaF Qag Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import Qah9 Qnw QTW QaY QV7 QbB QaP Qah.
Import QGq QSd QaZ Qbm QkO.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qa5 Qez QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP QcV Qb3 Qqn QlX QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import QhZ QMd QbJ Qas QdH Qez Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qme QcC Qa5 QaL QcI Qao.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Import finite_map.
Import panLang.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qaa8 QZI Qyr QTY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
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
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd QafC.
Import QJz.
Import QwR Qid QHh QagY Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QbAS QavO Q8L.
Import QIr.
Import finite_map.
Import panSem panProps.
Import QazJ QaC QaD Qae QbeN QvP QaN.
Open Scope N_scope.
Import QEP QaO QaF Qag Qf9 Qax Qdy Qce.
Import Qah9 QTW QV7 QbB.
Import QGq QSd QaZ Qbm.
Import Qah0 Q8T Qb7 Qan.
Import Qbc Qcj QcV Qb3 Qqn QtK QEK QmD QdW Qay.
Import QkO QHZ QQj QG3.
Import QMd QbJ Qas QdH Qbx Qat QZR Qcy.
Import QFU QcI.
Import QbN QjK QiQ QSp Qf1 Qih Qfb QG2 Qgd Qdg QSP.
Import Qh2 Qe8 Qcr QcF Qib QZ QS4 Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qyr QTY.
Import Qsm QmJ QT QU QbZ Qap Qso QlX Qp4 Qai QcC QtA QeD Qdh Qi6 Qad Qau.
Import Qrh QK1.
Import Qkt QaD QaX Qam QaG QWQ Qpc Qez Qbu Qjn QaY QbY Qac Qbz Qi3.
Import Qae.
Import Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd.
Import QJz.
Import Qid QHh Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QavO Q8L.
Import QafC Qa7D Qaq8 Qbt3 QaQt Qbxk QqH Qaok Qlw Qvj QXt.
Import QagY QwR QbAS QaYI QaMk.
Import finite_map.
Import panSem panProps.
Import QazJ QaC QaD Qae QbeN QvP QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma owned_accounts (b:S)bs tx msg fence first owns:runtime_tables_owning b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp & old & fresh & warm & Hp & _ & Top & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot b tx 16(table_address r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(single_entries b hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Theorem accounts_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in merge_scan_inputs start lower ->
forall sys inc (b:S),reached QG.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->lower+1<=clock inc ->accounts_at b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(incorporation_after_output start inc (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o & Init & To).
destruct(packet_scan_entry_from_work out start sys o inc b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected
(packet_work_at_builder out sys inc b bs pl rows n bo arr Frame Work))
as(tx & log & buf & cell0 & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & hp0 & registry & oldRegions & private & Inner &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Input).
exact(owned_accounts b _ _ _ _ _ _(proj1(proj1 Input))).
Qed.
Lemma accounts_clock {F}(c:N)(b:state 64 F):accounts_at(more_clock c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_accounts:covered_starts(fun _ _ s0 k=>forall sys inc (b:S),reached QG.entry_call(set_clock k s0)tx_body sys ->reached tx_body sys system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->accounts_at b).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys inc b Root Route Build Frame.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(merge_scans_from_history input ctxt s0 (k+1) 0 D Meter Runs (N.le_0_l _) U1 P1)as Scans.
exact(accounts_clock 1 b(accounts_from_scans input ctxt s0 (k+1) 0 D Scans (more_clock 1 sys)(more_clock 1 inc)(more_clock 1 b)
(more_reached 1 _ _ _ _ Root) (more_reached 1 _ _ _ _ Route) (more_reached 1 _ _ _ _ Build) Frame (N.le_add_l _ _))).
Qed.
End Facts.
End QbiH.

Module Qa2y.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.

Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaV8 Qa5f QbY Qbz QaYI.
Import HostMemory.
Import QBv QrX Qsa Qwv QDl QVR QaCz Qvt QFv Q45.

Import Qac QrX Qsa Qvt QVY Qao Qaf QazJ Qblo QbeN QbiH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Lemma accounts_frame {F}(b s:state 64 F):state_frame s=state_frame b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(state_frame s));rewrite E;exact H. Qed.
Definition transaction_rate:N:=200000000000000000000.
Definition builder_literal:N:=Eval vm_compute in builder_paid_price(tail_joint storage_row_price).
Lemma builder_literal_eq:builder_paid_price(tail_joint storage_row_price)=builder_literal.
Proof. vm_cast_no_check(eq_refl builder_literal). Qed.


Example builder_floor:floor_ok builder_program=true.
Proof. vm_compute;reflexivity. Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_paid:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
returns_paid transaction_rate tx_body sys(function_body guestFn_update_builder_from_tx)builder_literal).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)storage_row_rate)))).
intros input ctxt s0 k(Facts & Accounts & Joint & Rate)sys Root s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at transaction_rate s builder_program builder_literal).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at storage_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;apply tail_joint_paid;[exact Mz|exact Hz|exact(Joint sys z Root(reached_trans _ _ _ _ _ _ At Rz))|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qa2y.

Module QdHa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qbz QbY Qpc Qh2 QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import Qmx Qaph QavO Qaq8.
Import QbiF Qbt3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Example sys_seed_cut:
forallb(cut_entry sys_merge_mark seed_mark below_merge)(functions guestAst)=true /\
before_cut sys_merge_mark seed_mark below_merge sys_body=true /\
before_cut sys_merge_mark seed_mark below_merge merge_program=false /\
guest_sites sys_merge_mark sys_body=[system_incorporate_then_mark;system_incorporate_then_mark].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_seed_tail:exists q,system_incorporate_then_mark=Seq system_incorporate_call q /\excludes_site seed_mark below_merge q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example then_mark_unseeded:seed_mark system_incorporate_then_mark=false.
Proof. reflexivity. Qed.
Local Opaque merge_program excludes_site system_incorporate_then_mark.
Lemma merge_from_call {F}(inc s:state 64 F):code inc=guest_table ->reached system_incorporate_call inc merge_program s ->
exists b final,reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\evaluate(builder_incorporation_call,b)=(None,final) /\
reached system_incorporate_call inc merge_program s /\state_frame s=state_frame final /\clock s<=clock final.
Proof.
intros Ci Path;destruct seed_site_marks as(_ & N1 & N2).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(merge_program=system_incorporate_call)in E;rewrite <-E in N1;rewrite merge_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
{ exfalso;pose proof(excluded_reach _ _ (proj1 builder_unmarked) _ b _ s Cb (proj2 builder_unmarked) In3)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
assert(Ct:code t=guest_table)by exact(none_code _ _ _ Cb Et).
pose proof(reached_child _ _ _ _ _ _ Enter (seq_right_run _ _ _ _ Et))as Go.
destruct(seq_head _ _ _ _ _ Later)as[(E & _)|[In4|(y & Ey & Last)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
2:{ exfalso;pose proof(excluded_reach _ _ (proj1 seed_scope) _ y _ s (none_code _ _ _ Ct Ey) (proj2 seed_scope) Last)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
pose proof(reached_child _ _ _ _ _ _ Go (seq_left_run _ _ _))as AtMerge.
pose proof(reached_trans _ _ _ _ _ _ AtMerge In4)as Whole.
destruct(discard_head _ _ _ _ _ In4)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In5)].
{ exfalso;change(merge_program=merge_incorporation_call)in E;rewrite <-E in N2;rewrite merge_marked in N2;discriminate N2. }
assert(E2:body2=merge_program).
{ unfold lookup_code in L2;rewrite Ct,merge_root_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
subst body2.
assert(s=set_locals ls2(dec_clock t))as Es.
{ exact(merge_self (set_locals ls2(dec_clock t)) s Ct In5). }
exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|split;[exact Whole|]]]].
rewrite Es;split;[reflexivity|change(clock t-1<=clock t);lia].
Qed.
Theorem system_merge_origin {F}(sys s:state 64 F):code sys=guest_table ->reached sys_body sys merge_program s ->
exists inc b final,reached sys_body sys system_incorporate_then_mark inc /\reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\evaluate(builder_incorporation_call,b)=(None,final) /\
reached system_incorporate_call inc merge_program s /\state_frame s=state_frame final /\clock s<=clock final.
Proof.
intros C R;destruct sys_seed_cut as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_then_mark)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(path_code _ _ C _ _ Seen)as Ci.
destruct sys_seed_tail as(q & Eq & Xq).
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[In1b|(t & Et & Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E,<-Eq,then_mark_unseeded in Bad1;discriminate Bad1. }
2:{ exfalso;assert(Ct:code t=guest_table)by exact(path_code _ _ Ci _ _(reached_child _ _ _ _ _ _(reached_root(Seq system_incorporate_call Skip)inc)(seq_right_run _ _ _ _ Et))).
pose proof(excluded_reach _ _ (proj1 seed_scope) _ t _ s Ct Xq Later)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
destruct(merge_from_call inc s Ci In1b)as(b & final & A);exists inc,b,final;exact(conj Seen A).
Qed.
End QdHa.

Module QdHb.




Import Classical.
Import Ast HostMemory.

Import QFX QAR Qbyc QJH QEP QkO QHm Qr8 Qtg QYL QKM QNt QT8 QFl Quk QVc QmD QVb QVh QBd QWw QM8 QKk QL5 QFi QJd QM7 QLD QNa QNQ QNp Qkm QKy QLV QN9 QLi QJK QKr QNx QNq QOt QPc QOu QNf QLG QM9 Qub QB0 Qxp QR4 QPD QJW QKq QOk QQ7 QRG QRX QI5 QSJ Qmf QsB QJR QTf QVd QDt QFP QRN QRD QQp QVK QlR QIs QRn QT1 QTd Qi3 QU3 QVy QRp QH8 QTn QVL QUV QWW QtY QCy QWv QAj QUR QSi QP9 QAf Qzt QRV QG0 QWG QXy QQy Qtb Qhu QT9 QMM QtX QYF QXX QHd QEN QYX QHE QsX QUK QLY QSj QIu Qpr QE2 QHD QYY QYs Qke QJ0 QYZ QXk QYG QY0 ReceiptHistoryRelocationStep QWk ReceiptHistoryCoveredDestroy QO3 QFJ QPu Qye QOG QXi QQJ QRw QWF QXv QgL QjH QiF QwX QVO QSK Qw8 QMw QS8 QXU Qq7 QX5 QXM QS2 QU6 QYf QX6 QYg QPx QZu QwM QsN Qw5 QUs QLz QI2 QZc QZi QZa QYU QWl Qxf QYE Qwx QLX QTJ QZb QUm QYz QNW QwB QYV QVi QIb QW7.

Import QZF QZ2 QJ8 QXe QzQ Qzu QAg Qp1 Q0g QZf QYT QND QM2 QKn QY8 QxQ QIM QPE QIx Qrl QJr QMW QRy QNc Qwa QGz QGV Qlh QXN QNl Qhv QMb QNu QKF QLr QE4 QSu QFK QAr QoJ Qu3 QZj QUb QEF QY1 QUc QOX QOU QWJ Q1F QEW QZB QarJ.
Import SourceSemantics.
Import finite_map.
Import QmB QZd QXn QJJ QyP Qpe QaeV QNY QN7 QOe QN8 Qafu QXS QAy QQP QqN QAA QKd Qqs Qtj QaeI QVC Qafd Qadc QwD QaeW Qad7 Qt2 QRc QN4 QCn QQB QQF QaeX Qko QZJ QqM Qj2 Qm4 Qkl Qpu QqK Qsy QCe QFy Q0J QadS Qsk QUv Qaat QUF QTt Qae9 Qab5 QR1 Qrc QT3 QBq QTL QVe QCz QUY QW8 QW9 QYI QD7 QTM QRB QRt Q38 Qadm Qab4 QXR QB4 Q1P QWy Qafn Qagf Qahb QsL QZl QagC Qahc QagU QahT Qage Qahg QJ7 QahV Qacl QahW QZS QoY Q2H QahU QahX QKh QGo QkD QJo QIQ QJv Qp5 QJB Qtm QFe QHr QJk QJG QJy QKc QJ6 QHu QKE QJP QuZ Qabt QOD Q5L QafW QagE QagF QabR Qacm Qahz QOr QahA QafX Q47 Q0x QrC QMG QGj QRA QUN QM1 Qvj Qahh Qain QahE Q8b QBD QEX Q7S Q52 QIk QNO Qah8 Qagg QahD QMH QMI QKT QM0 QNe QM5 Qwo QNV Q1B QagZ Q5k Q1S QYJ Qajs QakE Qor QDe QHv QLI QLW QIU QalC QJb QLf QKJ QMk QNJ QaiV Q9J QAh QGf QalF Qama QQD Q4W Q9p QaaV QTN Q3n Q82 Qaja Q0X Qaka Q6O QaeJ Q9x QaJO QaJc QaKu QaKr Qarg Qjd QaHj QaCc QUG Qall QasX QaBa QUX Qaw6 QaJQ QaCa QaCb QaBb QaHP Q1R QawJ Qal9 QaAi Qaxt QavV QOj Qgu QOp QkT QLF QGH QZv QanD QUk Qaof Q2V Qaqs Q3b Qagz Qaw1 QZk QSm Qqp Qawc QaC7 QaIt QmF QU8 QWn QVB QRS QWA Q2Y Q1z QaDe QaeH QRI QaGc QaKy QaHO QaJi QaFA QamQ QaKz QafY Q4u QIT QQV QLC Q7e Q7y Q6N QGc QGF QH6 QDu QuX QGX Qak5 Qah6 Q9I QaoP Qao4 QamL Qapm QapD Qasm QapV QarD Qapl QasF QasR QaoA QamM QasU Q1a QasQ QauQ Qavx QarF QatJ QarE Qats Qawh QaDI QaIw QaIx QaIy QafV Qau6 Qaxq Qabs QaIz QaAG QaHN QaKw QaJd Qal6 QL9 QwV QCC QacO Qaqe Qasn Qaf2 Qab8 QaNk QaPQ QaKA QaGd QaFt QaCI QaDc Q1G QamO Qatf QajD Qayt Qamo QaDP QaIB QaHU QaHk QwR QaIC Q8h QaRK QaID QavX.
Import words alignment.
Import Quj QHK QadH QatC QatD Qaza Qaxi Q3C QaKa QakB Q2Q QaJE QaIX.
Import Base.
Import Qa1M QrN QVv QapK Qa8A QbhB Q0B QV2 QbsB Qau9 Qaov QaCe QgX QaSR QaHV Q4L QaXP Qbf2 QauI Qa8C Qbhu QbwD Qay0 QbwE Qbqg Qbte QbD5 Qxq QbAf QbAg QbnC Qbz9 Q0l Q4K Qakh Qaal QY3 QYK QZx Q86 Q2h Qaak Q0A QYv QPJ Q9M Qpj Q6f QaiZ QajE Q7z Qaav Qabu QN5 Qaje Qaim Q9N QakL Qajf QajF Qad5 QER Q2K QaiK Q2g Qakf Qai4 Qakl Qakm QadI Q7A Q4w QRK QZ8 Q6v Qact QadZ QadJ Q8z QWK Qaam QtD Q1C Q55 QadK Q06 Q5m QagH QajV Qaju QaiW Q6P QgZ QnC QSw QSF QwJ Qada QUl QR0 Qyr QajT Q1o Q8x Q56 QP5 QagW Qajt QsU QakG Qajc QMp QW1 Q7x Qafb QAn QTX QEk QadF Qaij Qakn QIR QaiY QakM QakN QakO QFp QJa QLs Q7j QaeF QEt Qnt QIt Qahe QagV QGp QadU Qajd Q84 Qaau QabS Qabb Qadp Qs2 Qqk Qahf Q3T QaiI Qad4 QIE Qw0 Qaah QafU QaiX Qake QU9 QakF QXm Qrs QuT Qn2 Qq4 QEB Qy9 QpF QGd QDm QvY QFR QFa QF3 QWM QQi QPZ QCZ QVA QzE QFj Qajw Qakc Qakd QHA QGs QI4 QB9 Qanq Qana QLt QJV QKY Qxc QHn QC0 Qr4 QsV Qvy QvU QqB Qx6 Qanr Qaj7 Qaax Q1j Qalm Qan9 Q34 Qary QkH Qxk Qjn QiI QAi QRH QtC QVX QrP Qh0 QRT Qar9 QarU QarV QasK QUw Qar7 QWB Qapx Qape Qkz QFm Qasx Qasw Qasa QUi QatA QOa QWD QK0 Q1b QjV QJg QJT Qahj QahM QahN Q1Z QY9 Q8I Q1l QXx Q8J Q8q Qag8 Q76 Q7p Qaev Qahr Qag9 Qags Q9n QagS Q9e QagR Q9d QagQ Q6X Qacf Qahs Q3I Q0U Q19 Qadj Qae3 Qaex QaeP QafP Qaew Qac6 Qagt Q3O Q92 QYq QabZ Q4m Qaac Qaht QaaK Qael Qaey Qagu Qac5 Qacg Q4Q Qae4 Qahu Qaek QauL QSt QTz Qadz Q2s Qals Q4l QGS QGm Qu0 QgC QKw QEs Q4P QGU QI8 Q3x Q3Z QYB QhD QSz QH1 Qym Q1i Q29 Qrg Q0k Qhr QUI Qp6 Q3h QOv QQX QKV QWb QQ0 Q6x Q3t Q5O Q5y QUH QSB QN3 Q1D Q6A QEy Q0M QTS Q0C Q3u Q3v Q3w Q3g Q4g QKu Q5B Q5S Q6a Q6l Q6z QFA QXq Qya QT6 QUe QNG Q8C QB6 QCV QHN QFz QCW QJC QWz QYx QNT Q2I QPs QRZ QPz Q62 QTp Q2p Q63 Q6y Q6T QLT Q6U Q64 Q0P Q9T QVU Q3y Q0p Q7l QUp QaaC Qaan Qaao Q9U QyO QaaD QQR QPM QRW QPj QCH Qvn Qn4 QPN Q2O QBO QtR QBN QIz QBz QmH QF4 QGk Q2C QYb QFr QEw Qlk QBk QyT Qm1 QgB QD6 Qhx QtE QqZ Qrz Qvi QvQ QrL QrO QI3 QNX Qvw Q3e QMN Qyn Q3V QIP QZm Q5N Q5p Q5w Q5x QZy QuC Qkf Qhf Qrr QrD Qlm Qr2 QuK Qti Qu7 Qvv QvI Qqe Qu8 Qtn Qt1 Qw6 Qwd Qvr Qqw QqE Qvl Qv6 Qv1 Qef Qyo Qt3 Qy5 Qzy Qzq QrT Qzr QmY Qjp Qur Qp7 QmM Qxn Qre Qxd QwA QEC QJl QGY QIc QXc QJp QxJ QS9 Qxl QE5 QzH QKQ QGQ QwY QEJ QtO QWx QJw QHX QrV Qr3 QHY QuY QAX QXD QRY QSn QzD Qpc QYH Qyj QZw Q0h QJA QPy QgF QZC Q0I QOz QIO QdG QfG QMc Qf4 Qxo QIj QtU Q0i Q8v QOd Q1A Qhz QoE Qfn Qvx QxS MessageFields QF2 QOL QFL QGe QJL QOl QGE QPR QPX Q8P QSe QLm QXL QB7 QLn QLv QGa QEm QMh QJi QAb QKv QIA QFF QEx Q9b QE1 QMV QNj Q9V Q2l Q2m QG7 Q2z QJ3 QNI Q5M Q5v QpZ Q9m QJS QiN Qq8 QDW QD1 QDn QE7 QET Qj7 QPY QSc QSy Q87 QLd Quq QOR Qxv QaaE Qabi QxP Qabz QabX QacX Qacy QacY QacZ Qac0 QQb QyC QCm QLp QE6 Q4c QacQ QadG Q9k Qab7 Q9G QI7 QOi QNA QAv Qqj QHs QBf QFM Qaee QNC Qaef QNw Qabr QR3 QP6 Qk1 QJj Qzo QSX QUn QSa QI0 QT4 QHe QUQ QTj QQh QP7 QvA QrM Qpo QsZ QB3 Qqz QpO QvV QvW QzN QBl Qoc Qtz QBM QDN Qvd QsO QoB QrK Qof Qx8 QRQ QFs QTV QCa QCP QUA QLa Qkc QVj QQu QU2 Qsz QRF QVx QQk QFD QLO Qwk QFH QTm QIF QKi QmQ QMS QNb QKs QNg QKl QuQ Qv7 QqU QwF QvL Q0w QIy QnN QPd QQn Quz Qnx Q0q QabF Qakb QRE QNF QaaX QLR Q2o QMU Qqa Qs5 Qafw Qagp QpX Q43 QajL Q44 QajK QQa QPC QK6 QajM Q1d QakT Qw9 QagJ Qah1 QsS QtT Q41 QJE QTl Qo6 Qqb Q4f QYn Qaiv QEQ QH4 QlL Qwi QOE Qup Q42 QJf Qnp QqJ Q0a Q6D Qsi Qzg QsJ QNL QXu QRv QiE Qql Qt4 QV3 Qts Q1L QVo Qy2 QGJ QYl QRR Qty Qna QpB Qja Q6n Qvm Qtl QxD QhW Qg6 QB1 Qqc QVl Qk6 Qij QpU Qpf Q0T QEz QOw QWh QMy Q1O Q6G Q6W QrG QIa QMB Q0b QwH QSk QM3 QWs Q68 Qaix Q09 QQv Qaiu QacL Qalp QsH QTA QKC QalI QHa QBe QAE QSp QG2 QSP QS4 Qv5 QuB QT5 QeC Qk3 QH7 QFk Qs6 QkX QTY QV8 Qnh QNo QJ2 QNU QN6 QzI Qe2 QzO QSW Q3o QGr Ql6 QOy QQ6 Qo8 QuJ QlC Q4J QNP QmU Qi2 QhG Qul Q3p QafF Q2P QOc Qalv Qaio QalY Qaff Qakv QmZ Q1V QYC QU4 Q70 QadP QabM QabN QpP QEv Qaj5 Qajk Q5U Q1k Q6F QNy Q2B Qip Qmd QED Qafi QIf QafH QMP QalK QalL Qalu Q75 QLb QpV Qr0 QMv Qacd QakU Qajl QalM QajJ QafB Q8G Q0R Q0F Qdd QF6 QakA Qaab Q1s Qaei Q9Z Q3a Qafk QWj QLc QzU Q1e QMg Q1g QZA QZW Qvk QPA Qlj Q3J Q2N QG5 Qft QPI QXb Q2n Q3K Q3L Q3X QXs Q1f QXr Qeq QoP Qlu QBb Qk4 QDJ QDI QsI QZV QAS QKb Qhi Q21 QZe QRL QW4 Q1U QIq Qqo.

Import QIw Q25 Q4i QZK QZq Qvg Q26 QZY Q1I QGD Qmg QK7 Q4j QKB QJm QMC QzM Qwf Ql0 QLq Qyb Qjr QhL QgU QA6 QiH Qcm Qjf Qfd Qim Qea Qir Qii QiR QdN Qhp QpR Qmu QpN RunInvCont QmA QpW Qic Qpa QxO Qu6 Qyt Qgg QAO QwS QAq QAD Qr6 QAG QA5 QsR QrF Qs1 Qe8 Quy Qgt QwW QvR Qwe Qwr Qsh Qp2 QqL Qp9 QpH Qpg Qoi Qtr Qkk Qwg Qxu Qnq Qxb QwE QgH Qq5 Qqv Qwn QAs Qx9 QAx Qpi QsM Qwc Qw2 QxM QzW Qdj QhS Qn7 QlF QlO QkI QnT QtB QqR Qr7 QpQ Qr9 QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QqD Quu QvS QxH Qy0 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7 QyG QzP QyH Qh1 QuD QAp QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 Qik Qeu Qky QzR QxU Qoj QtI QvB Qn6 Qmw QwG Qx1 QnU QnO Qtv Qv0 Qpx Qvc QvF Qrm Qws QAU Qfy QqA QAV Qk9 QAt QqO Qlb QAT QBs QBH QBo QCv QC3 QBZ QCD QCF QC4 QCG QDf QkS QDr QCE QC2 QDb QnL QCs QCr QC1 Qjo QiT QbV Qkq QBn QeU QkU QgP Qhn QjG Qiv Qig Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb Qj6 QiY QlD Qkp QeR QdQ QkV Ql5 Qmv Qd0 Qld QjD Qjh Qer QlZ QlT Qk5 Qmj Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs Qtt Qih Qsd Qsr QgY Qs0 Qsl QtG Quh QuP QBy QBE QBQ QlU QBG QCf QDc QCK QDp QgN QeQ Qcy Qcv QkN Qfe QgO Qlq Qm3 Qnb QhX Qk0 Qjb QoL Qn3 Qu1 QmX QmV Qns Qhk Qrj QrJ Qem Qqd Qpd QDK QDF QCX Qtq Qs9 QDg QDq QCj QBI Qmh QDh Qlx Qsp Qux QDL QCL QCd QBg QA1 QAu Qzp QAL Qo7 Qly Qyz QuR Qut QA0 QsE QCJ Qjt Qli QtQ Qq1 Qvu Qzm QCp QCS QsF Qsv QrQ Qx5 QCI QhN QDM Qrb QjB Qqh Qod Qt7 Qww QwK QwL QwQ Qwq Qwl QDP QsP QrZ Qrv QpC Qy7 QDX QDG Qnd Ql4 QnQ QDs Qyp Qzk QDi QD8 Qr5 QBh Qlv Qwz QyW QzZ QAI QjT QqF QxV QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect QD9 QDY QCB Qlt Qno QqQ Qpl Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR QDS QBP Qqy QAB QDR QtV QDE QDa QEa Qui QD3 QEb QCM QEl Qyd QEp QEc Qo4 QlB Qn0 QjP Qi1 Qmx Quw Qha QcP QlQ QbU QlG QnM QxN QEd QBi QAe Qvo QBJ QBR Qwj Qzx QDj Qzn Qvq Qph Qog Qt6 Qqf QsQ Qxe QxW Qsc QpS Qlr QgW QFG QBc QFb QzJ QCi QB8 QCq QAN Qri QxI Qb0 QEh QCh Qhq QyA QAH Qxh QuG QFc QqG Qwt QE8 Qs3 QzF QsA Qj3 QF0 QyI QGC Qyh QC6 QxA QzS QlK QEY QGu QGO QG4 QDT QBW QAC Qtd QzY QF5 QHk QzL QGL Qjq QFf QGM QHl QBA Qos QGT QiX Qlw Qh4 QH9 QHo QHb QG8 QoH Qpq QId QvM QCN QIv Qv2 Qw7 Qwp QIB QkW QFN QiL Qr1 QLS QZo QKL QKe Qbt QdO QeY Qel QIS Qbk Qf2 QAM Qwm QiD QWC Qiw Qg0 QdV QBt Qb5 Qc7 QhE QhP Qfj Qi4 QaW QgT Q2j Qo3 Qji QG1 QpA QZ5 Qgy QEI Q54 Qpy Q4S Qcs Qci QxB Q27 QNH Q5Q Q5e Qpz SiteEm QnW Qot QiC Qiy QiJ QjU QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF QgS Qe5 QnV QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qmp Qo5 Qjv QhC QoX Qoz QoQ Qkj CoreSites3 QaT Qnc Qdv Qom QkK Qta Qtf QlP Qla Qg9 QsC QvC QmS QiV Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv Q5D Quv QI6 QJQ QqX Qmy Qa9 Q6V QdT Qc0 QRe QDD Q6C Q8m Q7G Q7H Q6B Q7X Q7I QHP Qy8 Q5T Q7Y QAl Qnz Q4A Q4B Qnu QtM QKt Q8n QHC Q5C QAc QDQ QgV QDo Qok Qrk QpI Qks QbX Qck Qtw QKj QKU Qf8 Qu9 QAd QeT Qfb Qob Q1X Qbg QbC QIC QDH QW5 QYp Q8l Q5d Q8W QSH Q8X Q7J Q7Z QTZ QZ6 QyL QcU QHJ QIp Qq0 QKR Qxx Q6e QtJ QpL Ql7 QDA QDv QlS Qru QEr QjK QlA QiQ Qbn QEj Qda QEM QrH Qhb QyZ QGI QbL QlY Qbo QbH Qne Qxm Qj4 QKI QwC Q9O Qsg Qe6 QbQ Qee QmT QiO Qec Qmk Qug QF8 Qa0 QGK Qu4 QC8 QQA Qjg Qm2 Qp8 Qjw QxK Q9t QsD Qaaa QJt QRu Qng QtP QjA QuH QUJ Qq2 Qn8 Q30 Qwy Q3z QUT QKG QC7 QUo Qaed Qh8 QLH Q2a Qalw Qamg Qi0 QrS QhV Qku QalV QcY QGy Qamc QmN Qaq Qnl QhB QalH Q0V Q0t QSC QRM QOf Qca Qd6 Qdb QeX Qfg Qcn Qo9 QsG QpK QxC QMa Qmz QCk QMm QbS Qa4 QcZ Qyc Qd3 QqV QbA Qjx QGZ Qpm Qev QHz QLe QfC QqP Qwb QmR Qco QuN QgK Qrw QHT QsT Qjy QoS QLN QoU Qs8 QSV QQ3 QW6 Q7o Q1N QKf QXw Q3B Q2D QVM Q7O Q73 Q8p QPV QOm QWu QS7 QVW QWr QWV QUD QSh QV5 QHQ QV4 QWU QbO QzB Qdy QGN QFS Qt8 Qeg Qdo Qqt QfH Qrp Qro QBT QuL Qej QlI Qcu QeP Qyx QIW Qv9 QOV QHc QJe QRd QsK QJX QjJ QSg QBX Qc5 Qsx Qv4 QOS Qwu QE3 QiS QVN QFd QD0 QUh QEA QAJ QFI BBPc QPp BBJump BBSwap QP1 QQc QQd QNk QIL QLk QkY Qpk Qqi Q90 Q91 QMt QzV QkG QkF Qxr QzC Qoq QAK QA7 Qag0 QJF QJZ QgQ QvX Qdk QoD Qow Que QAz QlN QAQ Qun QCc QvH Qy3 Qo0 Qzh QqT Q1t QMr Qo1 Qagv QJI QyD QHG Qaky QakX Qale Qae5 QHV QtN QYW QV6 QPg QvK QGi Q6p Qah2 QaiA QajN Qal0 QacC QajO QakC QBL Qaj8 QZ0 Qamu Q1E Q35 QagO Qct QF7 QNv QkC QnJ QtH Qc6 QjL Qd8 QpT QaU Qbf QbM QCx QbB QdL QeI Qjz QjI QhK QUE QZO QDd Qps QPU QKX QZZ Q1Y QrU QeS Qdq QUL Qol QQK QME QOg QOn QoT Q6b Q07 Quc QH2 QQx QmG Q7P QYS Qm0 QiW QjF QgR QiZ QaO Qum Ql3 QcW QbD Qss QaF Qfs Q5X QWI Q2R QR6 Q9C QXO Quf QMs QahL QRx QXj QHU QrR QIN QHq Qg1 QagP Qdm Q74 QSL QY7 Qhl Qvz Qc2 Qqq Qmt Q9B Qsj QOh Qxa Qqu QNz BBCopy QnY QO5 QKo Q1r QNM QCQ QrB Qt9 Qb4 QOb QMA Q4C Q2t Q4n QKp Q12 QO6 QQe Q4R QeE QrA QFn QaaL Q9D Qabl QZg QX7 QXP QXV QBu QatM QYR Q0H QqY Qqm QqS QdB Qkd QJh QaaF Qf9 Qabj QMD QIe.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.

Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qasu QarR QaqX QQ2 Q8o Qaa4 QFV QnZ QrW QFw QarS QV7 QIh Qn1 Qnw QoC QST Qac3 Q6H QL7 Q3i Qafy QY6 QEi Qaid Qm6 Qaiz QhZ QHB QvO Qalf QalZ QSv QdE Q0W Qar8 QOZ QLM QQq Qal1 QZ1 Q1u QJD Qazr QawW Qav5 Qqr Qh2 QyJ QWc QPL QdK QVZ QGt Qqx QVa QWd QNr QWe QIH QSq QWf Qdg QuM QeL Qb8 Qrd Qnj QMO QbG Qhj Qdp QEo Qou QjZ QTH Qlp QPK QTQ Qhw Qb6 Qe3 Qff QSS QT7 QTR Qrn QFZ QV0 Qqg Qag QOH QHh QVD QSr Qxz QP0 QRm Qfp QeA QfV QfN QaL Qdx Qce Qd9 Qeo Qch QcL Qbh Qc8 QcK Qcl ProtectedGlobal Qfa Qbm QbN QeG Qaj QbI Qew Qfc QcI QdX Qbq QaZ Qa5 Qan QbR QcH QdF Qdl QcF Qcr QdP Qb9 QdA Qat QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qax Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs Qga Qfz QgG Qb1 Qgv Qgk QgD QfQ QgE QgI Qgw QeO Qgr QeH Qet Qd2 QdC Qe0 QcO Qey Qgx Qil Qe9 QcB QcX Qia Qi9 Qa8 QfB Qk8 QWm QWX QXA QYr QBB QKP QJ9 Qtc Qpw Qfu QYc QaB Qcc QaM QbP QaC QfZ QeZ QcD QaI Qjc Qf1 Qgd QfE QjC Qj9 Qka QhF Qe7 Qcf QcE QcS QjE Qg4 Qib Qfq QhO Qg3 QeN Qkb Qg2 QdS QjQ Qkg Qeb Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM Qg5 Qll QmO QkP Qj1 Qva Qi8 QtW Qo2 QYA Qht Qba Qbv Qa1 QaV QaA Qcd Qfx QFO QfL QCg QLQ QUC QcR QVI QVs Qn5 QPm QWp QSf QH3 QWq Qpv QV1 QUZ QMJ QWT QRJ QRC QVV QHg QXg QWS Qhe QXJ QS5 QdY QtK Qqn Qb3 Qao Qcj QaP QaY QdW Qdr QnA QMe Qbx Qcz Qbc QdM Qc4 Qkt QaG Qsm QbZ QlX QcC Qdh Qi6 Qau Qys Qcq QbJ QaD Qfw QaE Qb2 QhR QTx Qm8 Qpt Qbw QcJ QGG Qbb QmJ QbT Qbd QhY QtA Qsw QaN Qcx Qso QXK QXW QjM Qbr QWH QdH QoG QK4 QUr QWY Qd1 Qh3 QcM QTr QgA QXG Qfk QLK QMo QXB QRh QKg QLL QVP QZt QZP Q0o QD5 Qrh Q0G QhU Qlg QiM Qp4 Qho QTh Qayk QHp QVu QaS QaK Qs7 Qaq3 QaoF QCO QK5 Qanb Q2S QP4 Qanw QsY Qaa6 QaIh QaAw Qakx QhQ QLh QacA QaLG Q4y.
Import panProps.
Import QQU Qw4 QRO QiB QJc QOP QP2 Qds Qn9 QdI Qdn QAa Qmm Qd7 QfF QiP Qdu QCl QHW QRq Qq6 QlV Qrf Qio Qdf QlH QHx Qwh QvD QQf QO7 Qvh QHF QbE QPw QRf QRg QbW QGB QOQ QDU QPW QjX QQH QPn QLy QLU QPG QMY QOY QMq QCR QQS QQ8 QK9 QF1 Qbe QbK QaH QO0 QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj QX4 QLA QTI QTy QrE Qcw Qaa5 Qac7 QP3 Q3D QEL QamH Qae Qcg Qab Qlf Qaaz QanX Qamh Qaez QUq Qams QanM Qaap Q3A QL8 QpD Qaob QRi QaR QHj QakV Q6o QUg Qln QXT Qafl Qsf Qh6 Qbs QHM QfS Qra Qis QuA Qxs QYD Qbj QIr QID QgM QZ QPF Q0d QuF Q0c QKm QwI QaX Qrx QBS QaQ Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY Qh5 QaJ Qa3 Q0s QxE QeD QFQ QoO Qj5 QIi QPH QGA QNm QvG Qay Qav4.

Import Qtk Qazq QZs Qbgr QaQp QaH4 QajY Qgo QqH Qab0 QaSe Qav QhT QbgA QbgB QasB Qaa8 Qbw5 Qa2v QafC Q0r QabE QUM Qajo Ql9 QaK3 Qsb QOJ QcV Qkv QaJF.
Import Qxg.OpusSystemCutRun.
Import Qxg.OpusSystemCutLate.
Import Qxg.OpusSystemCutExtTarget.
Import Qxg.OpusSystemCutEntry.
Import QZg QX7 QXV QXP QFn QTI QTy QatC Qis QjX Qac7 Qxs QaUU Q1l Q8I Qhy QuA Qgz QaxT QaJ QaVR QXx QbB QZh QaQ Qm0 QcQ Qb4 Qh5 QaQk QaOr Q8J Q8q Q76 Q7p Qab Qajm QgM Qus QY Qt5 Qid Qsf QUg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QbW QHA Q0H QaAY QYR Qaw QcA Qmb Qby Qd4 Qas Qc6 QT QU Qd8 QbZ QcV Qav Qbl Qap QZ QbM QaK Qak QaP QdM Qrt QCO Qcd QQ QcZ QaS Qa7 Qcb QdL QKA Qai QeI QfC Qaf QJ Qac QoC QeD QaMW QaT5 Q0U QFQ QLh Qzj Qsj QxE QhQ Qqm QrU QqS QdB Qcm QdE Qco QeC QeS Qaa QN Qam Qar QG QbD Qaz QabE QoG QOJ Qfl QbY Qakx Qbz Qkv Qdq Qpw Qav4 QZs Qaa6 Q0r Qae QP3 QakB QEL QLA QUq QqC QoZ QkB QvN Qdd QaBT QaOs QaUW Qafz QeE QaPn QaK2 QaGu QaMf QoO Qtx Q2Q Qj5 Qln Qua Qad QaVS QaUX QL8 QBu Qh6 Qgo Qmm QGA Qra Q7q QaJE QaIX QaBV QatX Qav6 Qav7 QaW8 QaVV Qho QnI QfS QID Qyl QaW9 QaZ Qbq QbF Qb1 QbI Qab9 Qkd QkA Qhi QaJC QaXa QaAw QbwN QaIh QaUY Qanb QK5 Qa2v QaJF.
Import Qxg.OpusSystemCutRun.
Import Qxg.OpusSystemCutLate.
Import Qxg.OpusSystemCutBind.
Import Qble.OpusSystemCutAreaPublication.
Import QbtT.OpusSystemCutLaterReady.
Import QaKi.OpusSystemCutHistoryDriverTables.
Import QaKi.OpusSystemCutHistoryLaunchHeap.
Import QaZ.
Import panLang.
Import Q5V QwS Qyl Qd2 QaXP Qbmv Qaf2 Qtx QaX7 Qiz.
Import QaKi.OpusSystemCutFirstScan.
Import QaKi.OpusSystemCutFirstSeed.
Import QaKi.OpusSystemCutFirstMark.
Import Qxg.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qa7P QoA.
Local Definition scratchStart:N:=2952790016.
Theorem first_outer_empty input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret lo0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start beacon_call_site beacon ->has_word beacon(strlit "pl")pl ->
reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction) sys ->
unpaired_releases_from QG.entry_call start high ->saved_pair_words QG.entry_call start high ->lower<=clock fin ->
later_run (function_body guestFn_process_unchecked_system_transaction) sys ret fin ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->w2n cell+8<=w2n bs ->
system_launch_operand sys ->
payment_seeds start high ->linked_block_index sys bs ->
history_read_seed sys (bounded_reads (outside_cache sys)) ->
(forall w q,live_cache sys w q ->forall c l,instance_segments q c l ->w2n c+l<=w2n bs) ->
initial_block_tables sys bs ->sourceBase<=w2n lo0 ->
(forall key,FLOOKUP(globals sys)builder_key=Some(ValWord key) ->initialized_builder_tables sys lo0 key builder_rows) ->
exists en,reached body sys system_incorporate_then_mark en /\QauI.block_outer_empty en bs.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry LowCache InitBlock LoLow Slab0.
assert(BufOrder:forall key,FLOOKUP(globals sys)builder_key=Some(ValWord key) ->forall w q,live_cache sys w q ->cache_buffer_order bs key q).
{ intros key _ w q Live c l Seg;left;exact(LowCache w q Live c l Seg). }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(later_run_clock _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(path_clock_bound _ _ _ _ Hist);lia).
pose proof(beacon_payload_digits input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start output_init out /\has_word out(strlit "pl")pl /\
reached output_init out (function_body guestFn_process_unchecked_system_transaction) sys).
{ destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o & Visit & Path).
exists o;split;[exact Visit|split].
- pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold has_word in *;rewrite <-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _ (route_reaches _ _ _ _ _ Path) Hist). }
destruct ToOut as(out & Out & PLName & To).
destruct(initialized_beacon_spans input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)
as(pl0 & _ & _ & _ & _ & Nib & Sponge & Pl0 & _).
unfold has_word in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as <-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
destruct(history_entry_live start sys bs arr Map (Qav.declaration_base _ _ _ D) Root Cache)as(v & prev & OldCache).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
assert(SpongeBs:w2n sponge_frontier<=w2n bs).
{ pose proof Prior as((_ & _ & PlBound & _) & _);lia. }
destruct(history_driver_tables_later input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)
as(after & launch & launched & child & head & before & mark & reservation & tx & log & buf & dir & floor & msg & fence & first & stop &
Log & Tail & Msg & At & Call & Active & Quiet & Group & Head & Seen & Output & Inc & Geometry & Room & Size & Tables & Catalog & (WarmHead & Reg) & Stack & Empty & Link & Recipient & Links & (ready & AtReady & HeadRows & HeadKeep & Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in *.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(history_launch_heap_later input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,heap_ptr_at sys h ->w2n h<=w2n tx).
{ intros h H;unfold heap_ptr_at in HP,H;rewrite HP in H;injection H as <-;lia. }
destruct(later_ready_links_later input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks & PreparedRows).
destruct(PreparedRows tx HP)as(Seed & PreTargets).
pose proof(account_snapshot_trans sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_ & L1 & L2 & _);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->owns_kept(instance_segments q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L & Size0 & End0).
exact(eq_trans(HeadKeep b len x ltac:(lia) Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns (n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp & os & fs & ws & _ & _ & Cap & _ & _ & _ & Sz & Top & _).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(history_target_seed head bs msg owns Link Recipient Fit Area)as(Query & Initial & Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros x len H;now left).
assert(KeyDir:w2n(block_key_address bs)+52<=w2n dir).
{ pose proof Catalog as(_ & _ & _ & _ & _ & _ & _ & (Low & _) & _).
destruct Geometry;lia. }
assert(ArrDir:w2n arr+128<=w2n dir).
{ pose proof Catalog as(_ & _ & _ & _ & _ & _ & _ & (Low & _) & _).
destruct Geometry;lia. }
pose proof Geometry as Geo.
destruct Geometry as[BufKey [Lo BoundTx] KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs & _ & PL & _) & (idx & h & key & j & block & tab & _ & Sk & J & Cap & _ & KeyEnd & LogEnd & BoArr & _) & _).
destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Addr).
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Addr in Sk;injection Sk as <-.
rewrite Log in J;injection J as <-.
assert(Journal:forall x,reached driver head frame_loop x ->creation_journal_names x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To (reached_trans _ _ _ _ _ _ Tail
(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(fixed_journal_pair start out x sys _ _ (proj1 Map) Out Path To)as(Name & Capacity).
unfold creation_journal_names;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_ & _ & _ & _ & (_ & Name & _) & _).
destruct(later_directory_order input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia) U0 P0
(reached_trans _ _ _ _ _ _ Tail (reached_trans _ _ _ _ _ _ At Head)) Name BufKey)as(DirBuf & IndexBound).
assert(OldIndex:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd & _);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(reusable_segment_above_address sys hp ix b len (fresh_instance_is_reusable sys hp ix I) Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- pose proof(LowCache v prev OldCache c count CacheSeg);lia. }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(block_key_address bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)builder_key=Some(ValWord buf)).
{ rewrite(system_builder_key_frame sys before _ (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Root) Seen);exact BufKey. }
pose proof Cache as(_ & _ & _ & _ & (_ & _ & _ & nib & K & _) & _).
assert(Nibble:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n sponge_frontier)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)reservation stop).
assert(Words:forall a,system_early_catalog_cells pl bo a ->index_scan_word region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & R & W).
assert(Cover:exists p len,region p len /\contained_word p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n sponge_frontier)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold index_scan_word;rewrite frame_slot_offset by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=prior_reservation sys bs tx arr owns).
pose proof(reserve_prior_targets sys head bs tx arr msg fence first owns ltac:(lia) SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(seed_owned_runtime_tables head bs tx msg fence first protected FullGroup)
(proj2 Reg)) Caller) Stack)as FullInit.
assert(Extend:forall q,owned_query 20 owns q ->owned_query 20 protected q).
{ intros q (FitQ & R);split;[exact FitQ|intros a X].
destruct(R a X)as(b & len & O & InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:balance_target_owned protected head).
{ intros ev Act;destruct(Target ev Act)as(pm & tgt & Size0 & L1 & L2 & Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Tail (reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:creation_journal_bounds bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(history_payment_publication_area_later input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low (fun b len R=>or_introl(Sub b len R)) Journal
(fun q Eq=>Extend q(Query q Eq)) Initial Links Empty FullInit (or_introl Own) Room FullTarget AreaEntry BufOrder
(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>
history_handler_sites bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead
(history_tstore_handler bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl (fun b len R=>IncWide b len(or_introl R)) Room JBounds Journal
(history_log_handler bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0
(history_balance_handler bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D
(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))
U0 P0 Nib Sponge Low JBounds eq_refl Room (fun b len R=>IncWide b len(or_introl R))
(extend_root_query head msg owns wide Query (fun b len R=>IncWide b len(or_introl R))))))) KeyEnd Seen Output Size)
as(tailfin & x & TailRun & PrefixX & OnX & TimeX & PastX & _ & _ & (PassX & RootRows & (OldSegment & TxFields) & LiveX & PriorLoop) & Entry & Bands & Move & Fit & Source & Published & Iterator & FinishWarm & PacketBefore & Layout & Limits & AtArea & BuilderBound).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.declaration_base _ _ _ D).
assert(Min:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
assert(Ord:storage_key_order bs tx)by(unfold storage_key_order;lia).
pose proof(account_snapshot_trans sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(publication_account_snapshot tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:high_target_words sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early & SizeC & EndC).
refine(eq_trans _ (eq_trans(OldSegment c len a ltac:(lia) SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_ & _ & _ & Write & _).
apply Write;intros i Off Alias;subst a;unfold contained_word in Inside.
rewrite frame_slot_offset in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
assert(BaseBs:sourceBase<=w2n bs)by lia.
pose proof(path_code _ _ (proj1 Map) _ _ Root)as CodeSys.
pose proof(account_snapshot_trans sys tailfin before bs tx DriverRows Pub)as Whole.
destruct(initial_rows_ready sys bs BaseBs InitBlock)as(old0 & Rows0 & Ready0).
destruct(initial_outer_seed sys bs arr BaseBs InitBlock)as(Based0 & tab0 & (Slot0 & Zero0 & _)).
assert(OuterEmpty:QauI.block_outer_empty before bs).
{ refine(snapshot_outer_empty sys before bs tx _ old0 Rows0 Ready0 Whole _).
intros bw Cw;rewrite Slot0 in Cw;injection Cw as <-;exact Zero0. }
exists before;exact(conj Seen OuterEmpty).
Qed.
End QdHb.

Module QdHc.




Import Classical.
Import Ast HostMemory.

Import QFX QAR Qbyc QJH QEP QkO QHm Qr8 Qtg QYL QKM QNt QT8 QFl Quk QVc QmD QVb QVh QBd QWw QM8 QKk QL5 QFi QJd QM7 QLD QNa QNQ QNp Qkm QKy QLV QN9 QLi QJK QKr QNx QNq QOt QPc QOu QNf QLG QM9 Qub QB0 Qxp QR4 QPD QJW QKq QOk QQ7 QRG QRX QI5 QSJ Qmf QsB QJR QTf QVd QDt QFP QRN QRD QQp QVK QlR QIs QRn QT1 QTd Qi3 QU3 QVy QRp QH8 QTn QVL QUV QWW QtY QCy QWv QAj QUR QSi QP9 QAf Qzt QRV QG0 QWG QXy QQy Qtb Qhu QT9 QMM QtX QYF QXX QHd QEN QYX QHE QsX QUK QLY QSj QIu Qpr QE2 QHD QYY QYs Qke QJ0 QYZ QXk QYG QY0 ReceiptHistoryRelocationStep QWk ReceiptHistoryCoveredDestroy QO3 QFJ QPu Qye QOG QXi QQJ QRw QWF QXv QgL QjH QiF QwX QVO QSK Qw8 QMw QS8 QXU Qq7 QX5 QXM QS2 QU6 QYf QX6 QYg QPx QZu QwM QsN Qw5 QUs QLz QI2 QZc QZi QZa QYU QWl Qxf QYE Qwx QLX QTJ QZb QUm QYz QNW QwB QYV QVi QIb QW7.

Import QZF QZ2 QJ8 QXe QzQ Qzu QAg Qp1 Q0g QZf QYT QND QM2 QKn QY8 QxQ QIM QPE QIx Qrl QJr QMW QRy QNc Qwa QGz QGV Qlh QXN QNl Qhv QMb QNu QKF QLr QE4 QSu QFK QAr QoJ Qu3 QZj QUb QEF QY1 QUc QOX QOU QWJ Q1F QEW QZB QarJ.
Import SourceSemantics.
Import finite_map.
Import QmB QZd QXn QJJ QyP Qpe QaeV QNY QN7 QOe QN8 Qafu QXS QAy QQP QqN QAA QKd Qqs Qtj QaeI QVC Qafd Qadc QwD QaeW Qad7 Qt2 QRc QN4 QCn QQB QQF QaeX Qko QZJ QqM Qj2 Qm4 Qkl Qpu QqK Qsy QCe QFy Q0J QadS Qsk QUv Qaat QUF QTt Qae9 Qab5 QR1 Qrc QT3 QBq QTL QVe QCz QUY QW8 QW9 QYI QD7 QTM QRB QRt Q38 Qadm Qab4 QXR QB4 Q1P QWy Qafn Qagf Qahb QsL QZl QagC Qahc QagU QahT Qage Qahg QJ7 QahV Qacl QahW QZS QoY Q2H QahU QahX QKh QGo QkD QJo QIQ QJv Qp5 QJB Qtm QFe QHr QJk QJG QJy QKc QJ6 QHu QKE QJP QuZ Qabt QOD Q5L QafW QagE QagF QabR Qacm Qahz QOr QahA QafX Q47 Q0x QrC QMG QGj QRA QUN QM1 Qvj Qahh Qain QahE Q8b QBD QEX Q7S Q52 QIk QNO Qah8 Qagg QahD QMH QMI QKT QM0 QNe QM5 Qwo QNV Q1B QagZ Q5k Q1S QYJ Qajs QakE Qor QDe QHv QLI QLW QIU QalC QJb QLf QKJ QMk QNJ QaiV Q9J QAh QGf QalF Qama QQD Q4W Q9p QaaV QTN Q3n Q82 Qaja Q0X Qaka Q6O QaeJ Q9x QaJO QaJc QaKu QaKr Qarg Qjd QaHj QaCc QUG Qall QasX QaBa QUX Qaw6 QaJQ QaCa QaCb QaBb QaHP Q1R QawJ Qal9 QaAi Qaxt QavV QOj Qgu QOp QkT QLF QGH QZv QanD QUk Qaof Q2V Qaqs Q3b Qagz Qaw1 QZk QSm Qqp Qawc QaC7 QaIt QmF QU8 QWn QVB QRS QWA Q2Y Q1z QaDe QaeH QRI QaGc QaKy QaHO QaJi QaFA QamQ QaKz QafY Q4u QIT QQV QLC Q7e Q7y Q6N QGc QGF QH6 QDu QuX QGX Qak5 Qah6 Q9I QaoP Qao4 QamL Qapm QapD Qasm QapV QarD Qapl QasF QasR QaoA QamM QasU Q1a QasQ QauQ Qavx QarF QatJ QarE Qats Qawh QaDI QaIw QaIx QaIy QafV Qau6 Qaxq Qabs QaIz QaAG QaHN QaKw QaJd Qal6 QL9 QwV QCC QacO Qaqe Qasn Qaf2 Qab8 QaNk QaPQ QaKA QaGd QaFt QaCI QaDc Q1G QamO Qatf QajD Qayt Qamo QaDP QaIB QaHU QaHk QwR QaIC Q8h QaRK QaID QavX.
Import words alignment.
Import Quj QHK QadH QatC QatD Qaza Qaxi Q3C QaKa QakB Q2Q QaJE QaIX.
Import Base.
Import Qa1M QrN QVv QapK Qa8A QbhB Q0B QV2 QbsB Qau9 Qaov QaCe QgX QaSR QaHV Q4L QaXP Qbf2 QauI Qa8C Qbhu QbwD Qay0 QbwE Qbqg Qbte QbD5 Qxq QbAf QbAg QbnC Qbz9 Q0l Q4K Qakh Qaal QY3 QYK QZx Q86 Q2h Qaak Q0A QYv QPJ Q9M Qpj Q6f QaiZ QajE Q7z Qaav Qabu QN5 Qaje Qaim Q9N QakL Qajf QajF Qad5 QER Q2K QaiK Q2g Qakf Qai4 Qakl Qakm QadI Q7A Q4w QRK QZ8 Q6v Qact QadZ QadJ Q8z QWK Qaam QtD Q1C Q55 QadK Q06 Q5m QagH QajV Qaju QaiW Q6P QgZ QnC QSw QSF QwJ Qada QUl QR0 Qyr QajT Q1o Q8x Q56 QP5 QagW Qajt QsU QakG Qajc QMp QW1 Q7x Qafb QAn QTX QEk QadF Qaij Qakn QIR QaiY QakM QakN QakO QFp QJa QLs Q7j QaeF QEt Qnt QIt Qahe QagV QGp QadU Qajd Q84 Qaau QabS Qabb Qadp Qs2 Qqk Qahf Q3T QaiI Qad4 QIE Qw0 Qaah QafU QaiX Qake QU9 QakF QXm Qrs QuT Qn2 Qq4 QEB Qy9 QpF QGd QDm QvY QFR QFa QF3 QWM QQi QPZ QCZ QVA QzE QFj Qajw Qakc Qakd QHA QGs QI4 QB9 Qanq Qana QLt QJV QKY Qxc QHn QC0 Qr4 QsV Qvy QvU QqB Qx6 Qanr Qaj7 Qaax Q1j Qalm Qan9 Q34 Qary QkH Qxk Qjn QiI QAi QRH QtC QVX QrP Qh0 QRT Qar9 QarU QarV QasK QUw Qar7 QWB Qapx Qape Qkz QFm Qasx Qasw Qasa QUi QatA QOa QWD QK0 Q1b QjV QJg QJT Qahj QahM QahN Q1Z QY9 Q8I Q1l QXx Q8J Q8q Qag8 Q76 Q7p Qaev Qahr Qag9 Qags Q9n QagS Q9e QagR Q9d QagQ Q6X Qacf Qahs Q3I Q0U Q19 Qadj Qae3 Qaex QaeP QafP Qaew Qac6 Qagt Q3O Q92 QYq QabZ Q4m Qaac Qaht QaaK Qael Qaey Qagu Qac5 Qacg Q4Q Qae4 Qahu Qaek QauL QSt QTz Qadz Q2s Qals Q4l QGS QGm Qu0 QgC QKw QEs Q4P QGU QI8 Q3x Q3Z QYB QhD QSz QH1 Qym Q1i Q29 Qrg Q0k Qhr QUI Qp6 Q3h QOv QQX QKV QWb QQ0 Q6x Q3t Q5O Q5y QUH QSB QN3 Q1D Q6A QEy Q0M QTS Q0C Q3u Q3v Q3w Q3g Q4g QKu Q5B Q5S Q6a Q6l Q6z QFA QXq Qya QT6 QUe QNG Q8C QB6 QCV QHN QFz QCW QJC QWz QYx QNT Q2I QPs QRZ QPz Q62 QTp Q2p Q63 Q6y Q6T QLT Q6U Q64 Q0P Q9T QVU Q3y Q0p Q7l QUp QaaC Qaan Qaao Q9U QyO QaaD QQR QPM QRW QPj QCH Qvn Qn4 QPN Q2O QBO QtR QBN QIz QBz QmH QF4 QGk Q2C QYb QFr QEw Qlk QBk QyT Qm1 QgB QD6 Qhx QtE QqZ Qrz Qvi QvQ QrL QrO QI3 QNX Qvw Q3e QMN Qyn Q3V QIP QZm Q5N Q5p Q5w Q5x QZy QuC Qkf Qhf Qrr QrD Qlm Qr2 QuK Qti Qu7 Qvv QvI Qqe Qu8 Qtn Qt1 Qw6 Qwd Qvr Qqw QqE Qvl Qv6 Qv1 Qef Qyo Qt3 Qy5 Qzy Qzq QrT Qzr QmY Qjp Qur Qp7 QmM Qxn Qre Qxd QwA QEC QJl QGY QIc QXc QJp QxJ QS9 Qxl QE5 QzH QKQ QGQ QwY QEJ QtO QWx QJw QHX QrV Qr3 QHY QuY QAX QXD QRY QSn QzD Qpc QYH Qyj QZw Q0h QJA QPy QgF QZC Q0I QOz QIO QdG QfG QMc Qf4 Qxo QIj QtU Q0i Q8v QOd Q1A Qhz QoE Qfn Qvx QxS MessageFields QF2 QOL QFL QGe QJL QOl QGE QPR QPX Q8P QSe QLm QXL QB7 QLn QLv QGa QEm QMh QJi QAb QKv QIA QFF QEx Q9b QE1 QMV QNj Q9V Q2l Q2m QG7 Q2z QJ3 QNI Q5M Q5v QpZ Q9m QJS QiN Qq8 QDW QD1 QDn QE7 QET Qj7 QPY QSc QSy Q87 QLd Quq QOR Qxv QaaE Qabi QxP Qabz QabX QacX Qacy QacY QacZ Qac0 QQb QyC QCm QLp QE6 Q4c QacQ QadG Q9k Qab7 Q9G QI7 QOi QNA QAv Qqj QHs QBf QFM Qaee QNC Qaef QNw Qabr QR3 QP6 Qk1 QJj Qzo QSX QUn QSa QI0 QT4 QHe QUQ QTj QQh QP7 QvA QrM Qpo QsZ QB3 Qqz QpO QvV QvW QzN QBl Qoc Qtz QBM QDN Qvd QsO QoB QrK Qof Qx8 QRQ QFs QTV QCa QCP QUA QLa Qkc QVj QQu QU2 Qsz QRF QVx QQk QFD QLO Qwk QFH QTm QIF QKi QmQ QMS QNb QKs QNg QKl QuQ Qv7 QqU QwF QvL Q0w QIy QnN QPd QQn Quz Qnx Q0q QabF Qakb QRE QNF QaaX QLR Q2o QMU Qqa Qs5 Qafw Qagp QpX Q43 QajL Q44 QajK QQa QPC QK6 QajM Q1d QakT Qw9 QagJ Qah1 QsS QtT Q41 QJE QTl Qo6 Qqb Q4f QYn Qaiv QEQ QH4 QlL Qwi QOE Qup Q42 QJf Qnp QqJ Q0a Q6D Qsi Qzg QsJ QNL QXu QRv QiE Qql Qt4 QV3 Qts Q1L QVo Qy2 QGJ QYl QRR Qty Qna QpB Qja Q6n Qvm Qtl QxD QhW Qg6 QB1 Qqc QVl Qk6 Qij QpU Qpf Q0T QEz QOw QWh QMy Q1O Q6G Q6W QrG QIa QMB Q0b QwH QSk QM3 QWs Q68 Qaix Q09 QQv Qaiu QacL Qalp QsH QTA QKC QalI QHa QBe QAE QSp QG2 QSP QS4 Qv5 QuB QT5 QeC Qk3 QH7 QFk Qs6 QkX QTY QV8 Qnh QNo QJ2 QNU QN6 QzI Qe2 QzO QSW Q3o QGr Ql6 QOy QQ6 Qo8 QuJ QlC Q4J QNP QmU Qi2 QhG Qul Q3p QafF Q2P QOc Qalv Qaio QalY Qaff Qakv QmZ Q1V QYC QU4 Q70 QadP QabM QabN QpP QEv Qaj5 Qajk Q5U Q1k Q6F QNy Q2B Qip Qmd QED Qafi QIf QafH QMP QalK QalL Qalu Q75 QLb QpV Qr0 QMv Qacd QakU Qajl QalM QajJ QafB Q8G Q0R Q0F Qdd QF6 QakA Qaab Q1s Qaei Q9Z Q3a Qafk QWj QLc QzU Q1e QMg Q1g QZA QZW Qvk QPA Qlj Q3J Q2N QG5 Qft QPI QXb Q2n Q3K Q3L Q3X QXs Q1f QXr Qeq QoP Qlu QBb Qk4 QDJ QDI QsI QZV QAS QKb Qhi Q21 QZe QRL QW4 Q1U QIq Qqo.

Import QIw Q25 Q4i QZK QZq Qvg Q26 QZY Q1I QGD Qmg QK7 Q4j QKB QJm QMC QzM Qwf Ql0 QLq Qyb Qjr QhL QgU QA6 QiH Qcm Qjf Qfd Qim Qea Qir Qii QiR QdN Qhp QpR Qmu QpN RunInvCont QmA QpW Qic Qpa QxO Qu6 Qyt Qgg QAO QwS QAq QAD Qr6 QAG QA5 QsR QrF Qs1 Qe8 Quy Qgt QwW QvR Qwe Qwr Qsh Qp2 QqL Qp9 QpH Qpg Qoi Qtr Qkk Qwg Qxu Qnq Qxb QwE QgH Qq5 Qqv Qwn QAs Qx9 QAx Qpi QsM Qwc Qw2 QxM QzW Qdj QhS Qn7 QlF QlO QkI QnT QtB QqR Qr7 QpQ Qr9 QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QqD Quu QvS QxH Qy0 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7 QyG QzP QyH Qh1 QuD QAp QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 Qik Qeu Qky QzR QxU Qoj QtI QvB Qn6 Qmw QwG Qx1 QnU QnO Qtv Qv0 Qpx Qvc QvF Qrm Qws QAU Qfy QqA QAV Qk9 QAt QqO Qlb QAT QBs QBH QBo QCv QC3 QBZ QCD QCF QC4 QCG QDf QkS QDr QCE QC2 QDb QnL QCs QCr QC1 Qjo QiT QbV Qkq QBn QeU QkU QgP Qhn QjG Qiv Qig Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb Qj6 QiY QlD Qkp QeR QdQ QkV Ql5 Qmv Qd0 Qld QjD Qjh Qer QlZ QlT Qk5 Qmj Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs Qtt Qih Qsd Qsr QgY Qs0 Qsl QtG Quh QuP QBy QBE QBQ QlU QBG QCf QDc QCK QDp QgN QeQ Qcy Qcv QkN Qfe QgO Qlq Qm3 Qnb QhX Qk0 Qjb QoL Qn3 Qu1 QmX QmV Qns Qhk Qrj QrJ Qem Qqd Qpd QDK QDF QCX Qtq Qs9 QDg QDq QCj QBI Qmh QDh Qlx Qsp Qux QDL QCL QCd QBg QA1 QAu Qzp QAL Qo7 Qly Qyz QuR Qut QA0 QsE QCJ Qjt Qli QtQ Qq1 Qvu Qzm QCp QCS QsF Qsv QrQ Qx5 QCI QhN QDM Qrb QjB Qqh Qod Qt7 Qww QwK QwL QwQ Qwq Qwl QDP QsP QrZ Qrv QpC Qy7 QDX QDG Qnd Ql4 QnQ QDs Qyp Qzk QDi QD8 Qr5 QBh Qlv Qwz QyW QzZ QAI QjT QqF QxV QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect QD9 QDY QCB Qlt Qno QqQ Qpl Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR QDS QBP Qqy QAB QDR QtV QDE QDa QEa Qui QD3 QEb QCM QEl Qyd QEp QEc Qo4 QlB Qn0 QjP Qi1 Qmx Quw Qha QcP QlQ QbU QlG QnM QxN QEd QBi QAe Qvo QBJ QBR Qwj Qzx QDj Qzn Qvq Qph Qog Qt6 Qqf QsQ Qxe QxW Qsc QpS Qlr QgW QFG QBc QFb QzJ QCi QB8 QCq QAN Qri QxI Qb0 QEh QCh Qhq QyA QAH Qxh QuG QFc QqG Qwt QE8 Qs3 QzF QsA Qj3 QF0 QyI QGC Qyh QC6 QxA QzS QlK QEY QGu QGO QG4 QDT QBW QAC Qtd QzY QF5 QHk QzL QGL Qjq QFf QGM QHl QBA Qos QGT QiX Qlw Qh4 QH9 QHo QHb QG8 QoH Qpq QId QvM QCN QIv Qv2 Qw7 Qwp QIB QkW QFN QiL Qr1 QLS QZo QKL QKe Qbt QdO QeY Qel QIS Qbk Qf2 QAM Qwm QiD QWC Qiw Qg0 QdV QBt Qb5 Qc7 QhE QhP Qfj Qi4 QaW QgT Q2j Qo3 Qji QG1 QpA QZ5 Qgy QEI Q54 Qpy Q4S Qcs Qci QxB Q27 QNH Q5Q Q5e Qpz SiteEm QnW Qot QiC Qiy QiJ QjU QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF QgS Qe5 QnV QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qmp Qo5 Qjv QhC QoX Qoz QoQ Qkj CoreSites3 QaT Qnc Qdv Qom QkK Qta Qtf QlP Qla Qg9 QsC QvC QmS QiV Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv Q5D Quv QI6 QJQ QqX Qmy Qa9 Q6V QdT Qc0 QRe QDD Q6C Q8m Q7G Q7H Q6B Q7X Q7I QHP Qy8 Q5T Q7Y QAl Qnz Q4A Q4B Qnu QtM QKt Q8n QHC Q5C QAc QDQ QgV QDo Qok Qrk QpI Qks QbX Qck Qtw QKj QKU Qf8 Qu9 QAd QeT Qfb Qob Q1X Qbg QbC QIC QDH QW5 QYp Q8l Q5d Q8W QSH Q8X Q7J Q7Z QTZ QZ6 QyL QcU QHJ QIp Qq0 QKR Qxx Q6e QtJ QpL Ql7 QDA QDv QlS Qru QEr QjK QlA QiQ Qbn QEj Qda QEM QrH Qhb QyZ QGI QbL QlY Qbo QbH Qne Qxm Qj4 QKI QwC Q9O Qsg Qe6 QbQ Qee QmT QiO Qec Qmk Qug QF8 Qa0 QGK Qu4 QC8 QQA Qjg Qm2 Qp8 Qjw QxK Q9t QsD Qaaa QJt QRu Qng QtP QjA QuH QUJ Qq2 Qn8 Q30 Qwy Q3z QUT QKG QC7 QUo Qaed Qh8 QLH Q2a Qalw Qamg Qi0 QrS QhV Qku QalV QcY QGy Qamc QmN Qaq Qnl QhB QalH Q0V Q0t QSC QRM QOf Qca Qd6 Qdb QeX Qfg Qcn Qo9 QsG QpK QxC QMa Qmz QCk QMm QbS Qa4 QcZ Qyc Qd3 QqV QbA Qjx QGZ Qpm Qev QHz QLe QfC QqP Qwb QmR Qco QuN QgK Qrw QHT QsT Qjy QoS QLN QoU Qs8 QSV QQ3 QW6 Q7o Q1N QKf QXw Q3B Q2D QVM Q7O Q73 Q8p QPV QOm QWu QS7 QVW QWr QWV QUD QSh QV5 QHQ QV4 QWU QbO QzB Qdy QGN QFS Qt8 Qeg Qdo Qqt QfH Qrp Qro QBT QuL Qej QlI Qcu QeP Qyx QIW Qv9 QOV QHc QJe QRd QsK QJX QjJ QSg QBX Qc5 Qsx Qv4 QOS Qwu QE3 QiS QVN QFd QD0 QUh QEA QAJ QFI BBPc QPp BBJump BBSwap QP1 QQc QQd QNk QIL QLk QkY Qpk Qqi Q90 Q91 QMt QzV QkG QkF Qxr QzC Qoq QAK QA7 Qag0 QJF QJZ QgQ QvX Qdk QoD Qow Que QAz QlN QAQ Qun QCc QvH Qy3 Qo0 Qzh QqT Q1t QMr Qo1 Qagv QJI QyD QHG Qaky QakX Qale Qae5 QHV QtN QYW QV6 QPg QvK QGi Q6p Qah2 QaiA QajN Qal0 QacC QajO QakC QBL Qaj8 QZ0 Qamu Q1E Q35 QagO Qct QF7 QNv QkC QnJ QtH Qc6 QjL Qd8 QpT QaU Qbf QbM QCx QbB QdL QeI Qjz QjI QhK QUE QZO QDd Qps QPU QKX QZZ Q1Y QrU QeS Qdq QUL Qol QQK QME QOg QOn QoT Q6b Q07 Quc QH2 QQx QmG Q7P QYS Qm0 QiW QjF QgR QiZ QaO Qum Ql3 QcW QbD Qss QaF Qfs Q5X QWI Q2R QR6 Q9C QXO Quf QMs QahL QRx QXj QHU QrR QIN QHq Qg1 QagP Qdm Q74 QSL QY7 Qhl Qvz Qc2 Qqq Qmt Q9B Qsj QOh Qxa Qqu QNz BBCopy QnY QO5 QKo Q1r QNM QCQ QrB Qt9 Qb4 QOb QMA Q4C Q2t Q4n QKp Q12 QO6 QQe Q4R QeE QrA QFn QaaL Q9D Qabl QZg QX7 QXP QXV QBu QatM QYR Q0H QqY Qqm QqS QdB Qkd QJh QaaF Qf9 Qabj QMD QIe.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.

Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qasu QarR QaqX QQ2 Q8o Qaa4 QFV QnZ QrW QFw QarS QV7 QIh Qn1 Qnw QoC QST Qac3 Q6H QL7 Q3i Qafy QY6 QEi Qaid Qm6 Qaiz QhZ QHB QvO Qalf QalZ QSv QdE Q0W Qar8 QOZ QLM QQq Qal1 QZ1 Q1u QJD Qazr QawW Qav5 Qqr Qh2 QyJ QWc QPL QdK QVZ QGt Qqx QVa QWd QNr QWe QIH QSq QWf Qdg QuM QeL Qb8 Qrd Qnj QMO QbG Qhj Qdp QEo Qou QjZ QTH Qlp QPK QTQ Qhw Qb6 Qe3 Qff QSS QT7 QTR Qrn QFZ QV0 Qqg Qag QOH QHh QVD QSr Qxz QP0 QRm Qfp QeA QfV QfN QaL Qdx Qce Qd9 Qeo Qch QcL Qbh Qc8 QcK Qcl ProtectedGlobal Qfa Qbm QbN QeG Qaj QbI Qew Qfc QcI QdX Qbq QaZ Qa5 Qan QbR QcH QdF Qdl QcF Qcr QdP Qb9 QdA Qat QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qax Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs Qga Qfz QgG Qb1 Qgv Qgk QgD QfQ QgE QgI Qgw QeO Qgr QeH Qet Qd2 QdC Qe0 QcO Qey Qgx Qil Qe9 QcB QcX Qia Qi9 Qa8 QfB Qk8 QWm QWX QXA QYr QBB QKP QJ9 Qtc Qpw Qfu QYc QaB Qcc QaM QbP QaC QfZ QeZ QcD QaI Qjc Qf1 Qgd QfE QjC Qj9 Qka QhF Qe7 Qcf QcE QcS QjE Qg4 Qib Qfq QhO Qg3 QeN Qkb Qg2 QdS QjQ Qkg Qeb Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM Qg5 Qll QmO QkP Qj1 Qva Qi8 QtW Qo2 QYA Qht Qba Qbv Qa1 QaV QaA Qcd Qfx QFO QfL QCg QLQ QUC QcR QVI QVs Qn5 QPm QWp QSf QH3 QWq Qpv QV1 QUZ QMJ QWT QRJ QRC QVV QHg QXg QWS Qhe QXJ QS5 QdY QtK Qqn Qb3 Qao Qcj QaP QaY QdW Qdr QnA QMe Qbx Qcz Qbc QdM Qc4 Qkt QaG Qsm QbZ QlX QcC Qdh Qi6 Qau Qys Qcq QbJ QaD Qfw QaE Qb2 QhR QTx Qm8 Qpt Qbw QcJ QGG Qbb QmJ QbT Qbd QhY QtA Qsw QaN Qcx Qso QXK QXW QjM Qbr QWH QdH QoG QK4 QUr QWY Qd1 Qh3 QcM QTr QgA QXG Qfk QLK QMo QXB QRh QKg QLL QVP QZt QZP Q0o QD5 Qrh Q0G QhU Qlg QiM Qp4 Qho QTh Qayk QHp QVu QaS QaK Qs7 Qaq3 QaoF QCO QK5 Qanb Q2S QP4 Qanw QsY Qaa6 QaIh QaAw Qakx QhQ QLh QacA QaLG Q4y.
Import panProps.
Import QQU Qw4 QRO QiB QJc QOP QP2 Qds Qn9 QdI Qdn QAa Qmm Qd7 QfF QiP Qdu QCl QHW QRq Qq6 QlV Qrf Qio Qdf QlH QHx Qwh QvD QQf QO7 Qvh QHF QbE QPw QRf QRg QbW QGB QOQ QDU QPW QjX QQH QPn QLy QLU QPG QMY QOY QMq QCR QQS QQ8 QK9 QF1 Qbe QbK QaH QO0 QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj QX4 QLA QTI QTy QrE Qcw Qaa5 Qac7 QP3 Q3D QEL QamH Qae Qcg Qab Qlf Qaaz QanX Qamh Qaez QUq Qams QanM Qaap Q3A QL8 QpD Qaob QRi QaR QHj QakV Q6o QUg Qln QXT Qafl Qsf Qh6 Qbs QHM QfS Qra Qis QuA Qxs QYD Qbj QIr QID QgM QZ QPF Q0d QuF Q0c QKm QwI QaX Qrx QBS QaQ Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY Qh5 QaJ Qa3 Q0s QxE QeD QFQ QoO Qj5 QIi QPH QGA QNm QvG Qay Qav4.

Import Qtk Qazq QZs Qbgr QaQp QaH4 QajY Qgo QqH Qab0 QaSe Qav QhT QbgA QbgB QasB Qaa8 Qbw5 Qa2v QafC Q0r QabE QUM Qajo Ql9 QaK3 Qsb QOJ QcV Qkv QaJF.
Import Qxg.OpusSystemCutRun.
Import Qxg.OpusSystemCutLate.
Import Qxg.OpusSystemCutExtTarget.
Import Qxg.OpusSystemCutEntry.
Import QZg QX7 QXV QXP QFn QTI QTy QatC Qis QjX Qac7 Qxs QaUU Q1l Q8I Qhy QuA Qgz QaxT QaJ QaVR QXx QbB QZh QaQ Qm0 QcQ Qb4 Qh5 QaQk QaOr Q8J Q8q Q76 Q7p Qab Qajm QgM Qus QY Qt5 Qid Qsf QUg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QbW QHA Q0H QaAY QYR Qaw QcA Qmb Qby Qd4 Qas Qc6 QT QU Qd8 QbZ QcV Qav Qbl Qap QZ QbM QaK Qak QaP QdM Qrt QCO Qcd QQ QcZ QaS Qa7 Qcb QdL QKA Qai QeI QfC Qaf QJ Qac QoC QeD QaMW QaT5 Q0U QFQ QLh Qzj Qsj QxE QhQ Qqm QrU QqS QdB Qcm QdE Qco QeC QeS Qaa QN Qam Qar QG QbD Qaz QabE QoG QOJ Qfl QbY Qakx Qbz Qkv Qdq Qpw Qav4 QZs Qaa6 Q0r Qae QP3 QakB QEL QLA QUq QqC QoZ QkB QvN Qdd QaBT QaOs QaUW Qafz QeE QaPn QaK2 QaGu QaMf QoO Qtx Q2Q Qj5 Qln Qua Qad QaVS QaUX QL8 QBu Qh6 Qgo Qmm QGA Qra Q7q QaJE QaIX QaBV QatX Qav6 Qav7 QaW8 QaVV Qho QnI QfS QID Qyl QaW9 QaZ Qbq QbF Qb1 QbI Qab9 Qkd QkA Qhi QaJC QaXa QaAw QbwN QaIh QaUY Qanb QK5 Qa2v QaJF.
Import Qxg.OpusSystemCutRun.
Import Qxg.OpusSystemCutLate.
Import Qxg.OpusSystemCutBind.
Import Qble.OpusSystemCutAreaPublication.
Import QbtT.OpusSystemCutLaterReady.
Import QaKi.OpusSystemCutHistoryDriverTables.
Import QaKi.OpusSystemCutHistoryLaunchHeap.
Import QaZ.
Import panLang.
Import Q5V QwS Qyl Qd2 QaXP Qbmv Qaf2 Qtx QaX7 Qiz.
Import QaKi.OpusSystemCutFirstScan.
Import QaKi.OpusSystemCutFirstSeed.
Import QaKi.OpusSystemCutFirstMark.
Import Qxg.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qa2v Qa7P Qc3G Qc3H QdHb.
 
Lemma later_merge_archive input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->later_transaction_returns start(lower+1+1) ->lower+1+1<=clock inc ->later_call_merge start inc ->
exists sys out packet bs pl rows n bo arr,reached QG.entry_call start output_init out /\reached output_init out body sys /\
reached body sys system_incorporate_then_mark inc /\Qa2v.system_scan_facts start sys out inc inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b & first & sys & Rb & First & After & Rs & Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_clock_bound _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2 & P2).
assert(Late:later_run body sys (ValWord(n2w 0)) inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,has_word sys(strlit "target")target)by exact(returning_system_target_local_later sys inc _(proj1 Ms)Late).
destruct(later_call_requests input ctxt s0 k(lower+1)D U2 P2(system_returns_hold input ctxt s0 k(lower+1)D U P Seeds)Txs
sys b first Rs ltac:(lia)Rb First After Target)as(bo & arr & pl & rows & n & bs & cell & Places & State).
destruct Places as(b1 & Rb1 & Pl & _ & _ & _ & Low & _ & KeyLo & _).
pose proof(unique_beacon_call_state start b b1(proj1 M)Rb Rb1)as <-.
pose proof State as((Cat & Cache & Link & Seed & Order) & Arch & Addr).
assert(Hist:reached beacon_call_site b body sys).
{ destruct Target as(target & Target);destruct(system_beacon_operand input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2 & B2 & Path & _).
pose proof(unique_beacon_call_state start b b2(proj1 M)Rb B2)as <-;exact Path. }
destruct(history_entry_live start sys bs arr M(declaration_base _ _ _ D)Rs Cache)as(v & prev & hp & H & Al & _).
pose proof(Arch hp H Al)as Archive.
assert(Miss:system_launch_operand sys)
by exact(kept_addresses_launch input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(QaKi.OpusSystemCutFacts.scan_facts_at_merge input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)
as(o & inc2 & packet & Root & To & Seen2 & Name2 & Scan).
pose proof(incorporate_site_unique sys inc inc2(proj1 Ms)Seen Seen2)as <-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma beacon_merge_empty input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->lower+1+1<=clock inc ->beacon_call_merge start inc ->
exists sys out packet bs pl rows n bo arr,reached QG.entry_call start output_init out /\reached output_init out body sys /\
reached body sys system_incorporate_then_mark inc /\open_scan_facts start sys out inc packet bs pl rows n bo arr /\QauI.block_outer_empty inc bs.
Proof.
intros D start U P Seeds Time(b & sys & Rb & Entry & Hist & Rs & Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(path_clock_bound _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:state_frame sys=state_frame b)by(destruct Entry as(vs & bd & ls & rt & _ & _ & ->);reflexivity).
assert(Late:later_run body sys (ValWord(n2w 0)) inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(timed_beacon_witness_catalog input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)
as(bo & arr & pl & rows & n & bs & cell & _ & PlB & _ & CellFit & CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(QbZ.prior_withdrawal_catalog_frame b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:entry_cache start sys bs arr).
{ change(entry_cache start(state_frame sys)bs arr);rewrite Fr.
exact(beacon_entry_cache input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(block_key_address bs)).
{ destruct(initialized_first_system_tables input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2 & f2 & bo2 & B2 & R2 & _ & (bs2 & _ & _ & _ & _ & _ & Bs2 & _ & _ & Lo & _) & _).
pose proof(unique_beacon_call_state start b b2(proj1 M)Rb B2)as <-.
pose proof(reached_keeps_key _ _(proj1 Qdc.block_pointer_after_init)beacon_call_site b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_ & Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as <-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(unique_beacon_call_state start b b2(proj1 M)Rb B2)as <-.
unfold has_word in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(beacon_entry_packet input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_ & Seed & Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:system_launch_operand sys).
{ apply(initialized_system_launch_operand input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(unique_beacon_call_state start b b1(proj1 M)Rb B1)as <-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,live_cache sys w q ->forall c l,instance_segments q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b0 & hp & ws & bs0 & bo0 & item & At0 & _ & H & Hi & Bs0 & Early & Work & CacheB & _).
pose proof(unique_beacon_call_state start b b0(proj1 M)Rb At0)as <-.
rewrite Bs in Bs0;injection Bs0 as <-.
intros w q Live c l Seg;change(live_cache(state_frame sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h & P1 & _ & _ & _ & W & (_ & Ptr) & _ & _ & R).
change(instance_ready b h q)in R.
destruct CacheB as(W0 & (_ & Ptr0) & _ & _ & R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as <-.
assert(Eq:q=item).
{ refine(reusable_address_unique b h hp q item(fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ R0) _).
change(gas_cell b ws 32=Word(table_address q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:initial_block_tables sys bs).
{ destruct(first_beacon_table_groups input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1 & f1 & hdr & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & B1 & _ & F1 & _ & _ & (_ & Bs1 & _) & _ & _ & Init & _).
pose proof(unique_beacon_call_state start b b1(proj1 M)Rb B1)as <-.
rewrite Bs in Bs1;injection Bs1 as <-.
change(initial_block_tables(state_frame sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(initialized_first_slab_layout input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1 & f1 & bs1 & pl1 & rows1 & n1 & bo1 & arr1 & lo & buf & hp & B1 & _ & F1 & _ & _ & _ & _ & _ & _ & Slab & Buf & _ & LoLow & _).
pose proof(unique_beacon_call_state start b b1(proj1 M)Rb B1)as <-.
assert(SlabSys:forall key,FLOOKUP(globals sys)builder_key=Some(ValWord key) ->initialized_builder_tables sys lo key builder_rows).
{ intros key K;change(FLOOKUP(globals(state_frame sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as <-.
change(initialized_builder_tables(state_frame sys)lo buf builder_rows);rewrite Fr,<-F1;exact Slab. }
destruct(open_facts_first input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia) Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(o & inc2 & packet & Ro & To & Seen2 & _ & Scan).
pose proof(incorporate_site_unique sys inc inc2(proj1 Ms)Seen Seen2)as <-.
destruct(first_outer_empty input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia) Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(inc3 & Seen3 & Outer).
pose proof(incorporate_site_unique sys inc inc3(proj1 Ms)Seen Seen3)as <-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen(conj Scan Outer)))).
Qed.
End QdHc.

Module QdHd.
Import QHW QGB QoO Qis Qh5 QuA.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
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









Import QQU.







Import Qw4.











Import QPH QRO.
Import QiB.
Import QJc QOP QP2 Qds Qn9 QdI Qdn.






Import QAa Qmm Qd7 QfF QiP Qdu QCl.
Import QHW.







Import QRq.

Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QPw.
Import QRf QRg QbW.
Import QGB.
Import QOQ.
Import QDU QPW QjX QQH QPn.
Import QLy QLU QPG QMY QOY.

Import QMq QCR QQS QQ8.
Import QK9 QF1 Qbe QbK QaH.
Import QO0.
Import QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QX4.


Import Qis QuA.
Import Qxs.
Import QYD.

Import QIr.
Import QgM QZ.

Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QaJ Qa3.
Import Q0s QxE QeD.
Import QLA QTI QTy Qsf QrE Qcw QMi QPF Qaa5 Qac7 QP3 QID QoO QFQ Q3D QEL Qh5 QqH Qar Qbj.
Import QamH Qae Qcg Qab Qlf Qaaz Qh6 QanX Qamh Qaez QNm Qra QUq Qams QanM Qaap Q3A QL8 QMX QpD.
Import Qaob QRi QaR QHj QakV Q6o QUg Qep QGA Qj5 Qln QXT Qafl.

Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ Qsf Qh6 Qbs QHM QoO QID QfS Qra.

Import QHW QGB QoO Qis Qh5 QuA.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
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









Import QQU.







Import Qw4.











Import QPH QRO.
Import QiB.
Import QJc QOP QP2 Qds Qn9 QdI Qdn.






Import QAa Qmm Qd7 QfF QiP Qdu QCl.
Import QHW.







Import QRq.

Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QPw.
Import QRf QRg QbW.
Import QGB.
Import QOQ.
Import QDU QPW QjX QQH QPn.
Import QLy QLU QPG QMY QOY.

Import QMq QCR QQS QQ8.
Import QK9 QF1 Qbe QbK QaH.
Import QO0.
Import QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QX4.


Import Qis QuA.
Import Qxs.
Import QYD.

Import QIr.
Import QgM QZ.

Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QaJ Qa3.
Import Q0s QxE QeD.
Import QLA QTI QTy Qsf QrE Qcw QMi QPF Qaa5 Qac7 QP3 QID QoO QFQ Q3D QEL Qh5 QqH Qar Qbj.
Import QamH Qae Qcg Qab Qlf Qaaz Qh6 QanX Qamh Qaez QNm Qra QUq Qams QanM Qaap Q3A QL8 QMX QpD.
Import Qaob QRi QaR QHj QakV Q6o QUg Qep QGA Qj5 Qln QXT Qafl.

Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ Qsf Qh6 Qbs QHM QoO QID QfS Qra.

Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QID QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ QoO Qj5 QIi QPH.
Import QGA QNm QvG Qay Qav4 Qazq.

Import Qtk.
Import Qazq QZs Qbgr QaQp QaH4 QajY Qgo QqH.
Import Qab0 QaSe Qav QhT Qaa8 QasB QbgA QbgB QafC.
Import Qa7D QcfM QcqZ.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

 
Theorem system_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v
z0 h0 previous prior oldOwn oldTx:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys system_incorporate_then_mark en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call en (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->entry_cache start sys bs arr ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->
iterator_publication tailfin en tx packet ->
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
let Q:=target_segments z0 h0 bs prior in
top_state z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn (n2w 88:word 64)(w2n bs+80-88) ->
(forall b k,upper_cache bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->
prior_block_inners z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->
account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->owns_kept Q z0 en ->
(forall c l,Q c l ->w2n buf+64<=w2n c /\history_reads_within en dir (away_from c l) /\
forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall p k,instance_segments ix p k ->segment_apart c l p k) ->
(forall b final,reached system_incorporate_call en builder_incorporation_call b ->
state_frame b=state_frame en ->evaluate(builder_incorporation_call,b)=(None,final) ->
rows_at_base b bs arr /\transaction_fields_after_record b tx /\
history_builder_set sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->
(forall b q c len,state_frame b=state_frame en ->target_clear sys bs tx arr q ->instance_segments q c len ->
runtime_tables_owning b bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=len))) ->
exists extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor
Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q
Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys system_incorporate_call en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:witness_cache_after_workspaces start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ Code ltac:(vm_compute;reflexivity) Seen)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
assert(G:globals b=globals en)by exact(f_equal (@globals 64 HostMemory.HostMemory)Frame).
 
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k R Piece);lia. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c /\exists q,target_clear sys bs tx arr q /\instance_segments q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q & Iq & _ & Rq & _ & Seg).
exists q;split;[|exact Seg].
exact(saved_target_clear z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->history_reads_within b dir (away_from c l)).
{ intros c l J;exact(area_reads_same en b dir (away_from c l) Frame (proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat ReadsB). }
destruct(ordinary_set_builder_finished input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G) ltac:(now rewrite G) L F I Before Hi Align Stable U P ltac:(lia) Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia) Published Iterator
OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words QClear ReadsAll
(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece)
(fun c l J=>match QClear c l J with conj _ (ex_intro _ q (conj Cl Seg))=>
prior_scan_seed_apart b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs (Owned0 b q c l Frame Cl Seg)(ReadsB c l J) end))as(Finished0 & _).
pose proof(narrow_finished_scan b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(account_snapshot_frame z0 en b bs tx Frame(account_snapshot_trans z0 sys en bs tx ZSys SysEn)). }
assert(Ks:owns_kept Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
exact(registry_seeded start b final s z0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws (N.max(w2n nib+64)(w2n sponge_frontier))
h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia) ArrFloor Small ltac:(lia) BOend ltac:(lia) ltac:(lia) ArrBuf ltac:(lia) Hi Packet ltac:(lia)
ltac:(change(w2n sponge_frontier)with 2701132496 in *;lia) Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners
(eq_trans(reached_domain _ _ _ _ SysS)Dom0)(eq_trans(QHM.reached_byte_order _ _ _ _ SysS)Byte0)
Fs Ks (fun c l J=>proj1(QSeg c l J))).
Qed.
End QdHd.

Module QdHe.
Import QHW QGB QoO Qis Qh5 QuA.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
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









Import QQU.







Import Qw4.











Import QPH QRO.
Import QiB.
Import QJc QOP QP2 Qds Qn9 QdI Qdn.






Import QAa Qmm Qd7 QfF QiP Qdu QCl.
Import QHW.







Import QRq.

Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QPw.
Import QRf QRg QbW.
Import QGB.
Import QOQ.
Import QDU QPW QjX QQH QPn.
Import QLy QLU QPG QMY QOY.

Import QMq QCR QQS QQ8.
Import QK9 QF1 Qbe QbK QaH.
Import QO0.
Import QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QX4.


Import Qis QuA.
Import Qxs.
Import QYD.

Import QIr.
Import QgM QZ.

Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QaJ Qa3.
Import Q0s QxE QeD.
Import QLA QTI QTy Qsf QrE Qcw QMi QPF Qaa5 Qac7 QP3 QID QoO QFQ Q3D QEL Qh5 QqH Qar Qbj.
Import QamH Qae Qcg Qab Qlf Qaaz Qh6 QanX Qamh Qaez QNm Qra QUq Qams QanM Qaap Q3A QL8 QMX QpD.
Import Qaob QRi QaR QHj QakV Q6o QUg Qep QGA Qj5 Qln QXT Qafl.

Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ Qsf Qh6 Qbs QHM QoO QID QfS Qra.

Import QHW QGB QoO Qis Qh5 QuA.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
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









Import QQU.







Import Qw4.











Import QPH QRO.
Import QiB.
Import QJc QOP QP2 Qds Qn9 QdI Qdn.






Import QAa Qmm Qd7 QfF QiP Qdu QCl.
Import QHW.







Import QRq.

Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QPw.
Import QRf QRg QbW.
Import QGB.
Import QOQ.
Import QDU QPW QjX QQH QPn.
Import QLy QLU QPG QMY QOY.

Import QMq QCR QQS QQ8.
Import QK9 QF1 Qbe QbK QaH.
Import QO0.
Import QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QX4.


Import Qis QuA.
Import Qxs.
Import QYD.

Import QIr.
Import QgM QZ.

Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QaJ Qa3.
Import Q0s QxE QeD.
Import QLA QTI QTy Qsf QrE Qcw QMi QPF Qaa5 Qac7 QP3 QID QoO QFQ Q3D QEL Qh5 QqH Qar Qbj.
Import QamH Qae Qcg Qab Qlf Qaaz Qh6 QanX Qamh Qaez QNm Qra QUq Qams QanM Qaap Q3A QL8 QMX QpD.
Import Qaob QRi QaR QHj QakV Q6o QUg Qep QGA Qj5 Qln QXT Qafl.

Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ Qsf Qh6 Qbs QHM QoO QID QfS Qra.

Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QID QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ QoO Qj5 QIi QPH.
Import QGA QNm QvG Qay Qav4 Qazq.

Import Qtk.
Import Qazq QZs Qbgr QaQp QaH4 QajY Qgo QqH.
Import Qab0 QaSe Qav QhT Qaa8 QasB QbgA QbgB QafC.
Import Qa2v Qa7D QcfM QcqZ.
Import QdHd.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

 
Theorem scan_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init o ->reached output_init o body sys ->
reached body sys system_incorporate_then_mark inc ->system_scan_facts start sys o inc inc packet bs pl rows n bo arr ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call inc (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->
exists tx extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Build Frame Run Late Site Fe.
destruct Facts as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & z0 & h0 & previous & prior & oldOwn & oldTx & Facts).
cbv zeta in Facts.
destruct Facts as(F0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32 & F33 & F34 & F35 & F36 & F37 & F38 & F39 & F40 & F41 & F42 & F43 & F44 & F45 & F46 & F47 & F48 & F49 & F50 & F51 & F52 & F53).
exists tx;refine(system_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx
D (declaration_base _ _ _ D) Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F50 F51 F52 F53).
Qed.
End QdHe.

Module QdHf.
Import Qab0.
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
Import asm.
Import Parameters.
Import Qaw Qiz Qa3 Qas QuI QHA Qbl Qyh QabA Qa2 Qt5 Qvh QdI Qhy QaQ QKm Qaz Qp0 Qth QoA Qad.
Import QMi QazE QaTe QMX QIr QaJ Qam QY Qar QaeZ QqH QaH Qpp QaL7 QoH QbW QbK Qh5 Qzj Qq9 Qac2 QQ QG QJ QqW Qgz Qac QaX QN QT.
Import QaT1 Qarl.
Import HostMemory.
Import QTg Qto Qsu Qag7 QE2 QAk Qayj Qmb QBU Q6o.
Import QOx QUU QFQ Qa5 Qzj Qi3 QG Qaa Qdn Qde Qbz.
Import QO1 QRi Qra Q7q Qsf QnI Qh6 QcA QHM Qt5 Qac Qid.
Import QQr QQL QQM QgX Qiz.
Import QaSe QaMY Qaez QaH4 QajY Qgo QqH QvG Qaz QbY QoA.
Import Qfl.
Import QaUY QZs Qazq QoZ Qtk Qd4 Qlf Qah Qby Qaf Qab Qae.
Import QHW QGB QoO Qis Qh5 QuA.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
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









Import QQU.







Import Qw4.











Import QPH QRO.
Import QiB.
Import QJc QOP QP2 Qds Qn9 QdI Qdn.






Import QAa Qmm Qd7 QfF QiP Qdu QCl.
Import QHW.







Import QRq.

Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QPw.
Import QRf QRg QbW.
Import QGB.
Import QOQ.
Import QDU QPW QjX QQH QPn.
Import QLy QLU QPG QMY QOY.

Import QMq QCR QQS QQ8.
Import QK9 QF1 Qbe QbK QaH.
Import QO0.
Import QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QX4.


Import Qis QuA.
Import Qxs.
Import QYD.

Import QIr.
Import QgM QZ.

Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QaJ Qa3.
Import Q0s QxE QeD.
Import QLA QTI QTy Qsf QrE Qcw QMi QPF Qaa5 Qac7 QP3 QID QoO QFQ Q3D QEL Qh5 QqH Qar Qbj.
Import QamH Qae Qcg Qab Qlf Qaaz Qh6 QanX Qamh Qaez QNm Qra QUq Qams QanM Qaap Q3A QL8 QMX QpD.
Import Qaob QRi QaR QHj QakV Q6o QUg Qep QGA Qj5 Qln QXT Qafl.

Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ Qsf Qh6 Qbs QHM QoO QID QfS Qra.

Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QID QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ QoO Qj5 QIi QPH.
Import QGA QNm QvG Qay Qav4 Qazq.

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
Import asm.
Import Parameters.
Import Qaw Qiz Qa3 Qas QuI QY QT QHA Qbl Qyh QoH QabA QIr QqH Qa2 QbK Qt5 Qvh QdI Qhy QaH QaQ QN QKm Qar Qaz Qp0 Qth Qpp QaeZ QoA Qad Qgz QbW.
Import Qamh Qaez.
Import QbMi QbSy Qcet QcEK.
Import Qac2 Qav2 QauI Qcf QwI QamH.
Open Scope N_scope.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qtk.
Import QZs Qazq Qceu QoZ.
Import QHW QGB QoO Qis Qh5 QuA.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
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









Import QQU.







Import Qw4.











Import QPH QRO.
Import QiB.
Import QJc QOP QP2 Qds Qn9 QdI Qdn.






Import QAa Qmm Qd7 QfF QiP Qdu QCl.
Import QHW.







Import QRq.

Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QPw.
Import QRf QRg QbW.
Import QGB.
Import QOQ.
Import QDU QPW QjX QQH QPn.
Import QLy QLU QPG QMY QOY.

Import QMq QCR QQS QQ8.
Import QK9 QF1 Qbe QbK QaH.
Import QO0.
Import QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QX4.


Import Qis QuA.
Import Qxs.
Import QYD.

Import QIr.
Import QgM QZ.

Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QaJ Qa3.
Import Q0s QxE QeD.
Import QLA QTI QTy Qsf QrE Qcw QMi QPF Qaa5 Qac7 QP3 QID QoO QFQ Q3D QEL Qh5 QqH Qar Qbj.
Import QamH Qae Qcg Qab Qlf Qaaz Qh6 QanX Qamh Qaez QNm Qra QUq Qams QanM Qaap Q3A QL8 QMX QpD.
Import QRi QaR QHj QakV Q6o QUg Qep QGA Qj5 Qln QXT Qafl.

Import QXz.
Import Qaob QoZ Q4Q QlV QHp.
Import Qa7D QbDf Q7q.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem first_scan_seeded (initial b final s:S) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 old:
mapped initial ->reached QG.entry_call initial builder_incorporation_call b ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->
transaction_fields_after_record b tx ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
finished_scan b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo (fun _ _=>False) ->
state_frame s=state_frame final ->
reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
List.Forall2(represents_block_row b bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready b h0 r) ->
QauI.block_outer_empty b bs ->
exists extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf BufTx Fields MsgP PacketStop
(mid & last & rv & hp0 & outer & sources & Rm & Ws & Dir & Floor & Pair & Late & Tail & Exit & _ & KeptQ & Seen & WarmMid & Kept)
En At Rows Ready Empty.
pose proof(eq_trans En Exit)as Fs.
destruct(archive_region_reserved b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo _
Kept WarmMid MsgP PacketStop)
as(X & ws1 & item & hp & origin & registry & regions & parts & records & zones & st & ix & Loop & Work & R & Peers & Heads & WX &
Name1 & Data & Hp & Cat & Group & Accounts & Private & NameS & WidthS & CatS & NameI & ReadyI & RtE & AwayW & ByPacket & LowReads & WReads & Layout &
Protected & Based & TxWords & Stable & KeptW & Snap & HighBuf).
set(E:=archive_region last hp dir registry regions X packet st ix(history_cut arr)item parts zones)in *.
assert(SouE:forall r,List.In r sources ->table_bytes r=32 ->apart_from E r).
{ intros r I Wd c l p k J Seg;apply(AwayW c l J p k);right;exists r;exact(conj I(conj Wd Seg)). }
pose proof Kept as(((X1 & _ & _ & _ & _ & (St & Marks) & _) & _) & _).
assert(Whole:account_snapshot b s bs tx).
{ refine(account_snapshot_frame b last s bs tx Fs(account_snapshot_trans b mid last bs tx Seen _)).
exact(conj(storage_scan_snapshot mid last bs tx sources ltac:(pose proof(w2n_lt arr);lia)St)Marks). }
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(source_forall2_left _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br & Ib & (_ & Field) & _).
destruct(proj1 Whole spec J b h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl))as(Final & KeepBr).
assert(EmptyS:QauI.block_outer_empty s bs).
{ intros bw Cw;change(record_offset spec)with 32 in Final,Field;rewrite Final in Cw;injection Cw as <-.
pose proof(Empty _ Field)as Zero;unfold Qcf.root_known_empty,gas_cell in *.
rewrite(KeepBr(table_address br)88(table_address br+n2w 56)%w);[exact Zero|left;split;reflexivity|].
pose proof(instance_span b h0 br _ _(Ready br Ib)(or_introl(conj eq_refl eq_refl)))as(_ & Top).
pose proof(w2n_lt h0);unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct(history_stable_frame mid last s bs tx sources Fs Stable)as(h1 & os & fs & Bl & Tr & Rd & Ap & _).
pose proof(indexed_storage_loop_frame last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Fs Loop)as Post.
pose proof(proj1(proj1 Post))as(hp2 & os2 & fs2 & warm & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:transaction_fields_after_record s tx).
{ apply(transaction_field_floor_frame b s tx Fields).
intros sp I;pose proof(tx_record_offsets sp I).
transitivity(gas_cell last tx(record_offset sp));[exact(f_equal(fun x=>gas_cell x tx(record_offset sp))Fs)|].
unfold gas_cell;apply TxWords;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
set(none:=fun(_:word 64)(_:N)=>False).
assert(ClearN:group_clear s bs tx none).
{ split;[intros h b0 k _ [] |intros h o f _ _ _ _ r _ b0 k c l []]. }
destruct(cleared_registered_group mid s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X none none
(proj1 Post)(account_workspace_frame last s bs tx buf arr msg owns X Fs Work)
(history_stable_frame mid last s bs tx sources Fs Stable)(builder_storage_peer_frame last s bs bo buf _ Fs Peers)
Order Front Small Before Fit OB OT K L ltac:(lia) (represented_rows_frame last s bs _ Fs Based) FieldsE
(storage_iterator_rows_frame last s hp0 sources X Fs R) Floor Pair ClearN (fun r _ _ c l p k J _=>match J with end)
(fun c l J=>match J with end))as(hpT & oldT & others & Top & Members).
{ intros h o O D r I b0 k c l []. }
assert(Same:(fun c l=>merge_protected bs tx none c l \/none c l)=merge_protected bs tx none).
{ apply functional_extensionality;intro c;apply functional_extensionality;intro l;apply propositional_extensionality;unfold none;tauto. }
rewrite Same in Top.
pose proof Top as(_ & _ & _ & _ & _ & RowsT & _ & ReadyT & _).
destruct(source_forall2_left _ _ _ RowsT spec(in_or_app _ _ _(or_introl J)))as(bt & It & (_ & FieldT) & _).
change(gas_cell s bs 32=panSem.Word(table_address bt))in FieldT.
pose proof(EmptyS _ FieldT)as ZeroT.
exists none,0,none.
refine(seeded_merge_core initial s hpT bs tx arr oldT others hp0 outer sources none 0 none M At Top
(storage_iterator_directory_snapshot mid s tx hp0 outer sources Dir (storage_outer_snapshot_frame mid last s tx Fs Snap) Ts)
Members _ (fun _ _=>N.le_0_l _) _ Floor FieldsE).
- intros bw Cw;rewrite FieldT in Cw;injection Cw as <-;split.
+ exact(proj1(empty_block_registry s hpT bt _ _(ReadyT bt It)ZeroT)).
+ intros r Ir Er;refine(proj2(empty_block_registry s hpT r(n2w 0)(fun _=>True)(ReadyT r Ir) _));rewrite Er;exact ZeroT.
- intros bw Cw;rewrite FieldT in Cw;injection Cw as <-.
exact(proj1(empty_block_registry s hpT bt _ _(ReadyT bt It)ZeroT)).
Qed.
End QdHf.

Module QdHg.
 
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
Import QQU.


Import Qw4.

Import QRO.
Import QiB.
Import QJc QOP QP2 Qds Qn9 QdI Qdn.

Import QAa Qmm Qd7 QfF QiP Qdu QCl.
Import QHW.



Import QRq.

Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QPw.
Import QRf QRg QbW.
Import QGB.
Import QOQ.
Import QDU QPW QjX QQH QPn.
Import QLy QLU QPG QMY QOY.
Import QMq QCR QQS QQ8.
Import QK9 QF1 Qbe QbK QaH.
Import QO0.
Import QSl Qbi Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QX4.


Import QLA QTI QTy QrE Qcw Qaa5 Qac7 QP3 Q3D QEL.
Import QamH Qae Qcg Qab Qlf Qaaz QanX Qamh Qaez QUq Qams QanM Qaap Q3A QL8 QpD.
Import Qaob QRi QaR QHj QakV Q6o QUg Qln QXT Qafl.
Import Qsf Qh6 Qbs QHM QfS Qra.
Import Qis QuA.
Import Qxs.
Import QYD.

Import Qbj QIr.
Import QID QgM QZ.
Import QPF.
Import Q0d.
Import QuF.
Import Q0c QKm.
Import QwI.
Import QaX.

Import Qrx QBS QaQ.
Import Qaw QcA Qmb Qq9 QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qam Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu Qfl QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import Q0e QUU QMi QMX QTg Qiq Qah Qaf Qaa Qak QQ Qa2 QY QqH Qh5 QaJ Qa3.
Import Q0s QxE QeD.
Import QFQ QoO Qj5 QIi QPH.
Import QGA QNm QvG Qay Qav4 Qazq.

Import Qtk.
Import Qazq QZs Qbgr QaQp QaH4 QajY Qgo QqH.
Import Qab0 QaSe QhT Qaa8 QasB QbgA QafC.
Import QbgB Qa7D QdHf Qa7P Qav.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
 
Theorem first_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys system_incorporate_then_mark en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call en (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->entry_cache start sys bs arr ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->
iterator_publication tailfin en tx packet ->
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
let Q:=fun (_:word 64)(_:N)=>False in
QauI.block_outer_empty en bs ->
(forall b final,reached system_incorporate_call en builder_incorporation_call b ->
state_frame b=state_frame en ->evaluate(builder_incorporation_call,b)=(None,final) ->
rows_at_base b bs arr /\transaction_fields_after_record b tx /\
history_builder_set sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->
exists extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor
Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q
OuterEmpty Builder.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys system_incorporate_call en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:witness_cache_after_workspaces start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ Code ltac:(vm_compute;reflexivity) Seen)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
assert(G:globals b=globals en)by exact(f_equal (@globals 64 HostMemory.HostMemory)Frame).
 
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k R Piece);lia. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(ReadsAll:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat (fun c l (J:Q c l)=>match J with end)). }
destruct(ordinary_set_builder_finished input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G) ltac:(now rewrite G) L F I Before Hi Align Stable U P ltac:(lia) Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia) Published Iterator
OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words (fun c l (J:Q c l)=>match J with end) ReadsAll
(fun _ _ _ _ _ _ _ _ p0 k0 (J:Q p0 k0)=>match J with end)
(fun c l (J:Q c l)=>match J with end))as(Finished0 & _).
pose proof(narrow_finished_scan b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(proj1 Ord)as BsKey.
assert(EmptyB:QauI.block_outer_empty b bs)by exact(QauI.block_empty_frame en b bs Frame OuterEmpty).
assert(OldRows:exists h0 old,List.Forall2(represents_block_row b bs)(block_rows++[account_index_table])old /\forall r,List.In r old ->instance_ready b h0 r).
{ pose proof Input as(_ & h0 & _ & _ & _ & old & fresh & _ & _ & _ & BlO & _ & _ & StrongO & _).
exists h0,old;split;[exact BlO|intros r Ir;exact(StrongO r(List.in_or_app _ _ _(or_introl Ir))(or_introl Ir))]. }
destruct OldRows as(h0 & old & RowsO & ReadyO).
exact(first_scan_seeded start b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws (N.max(w2n nib+64)(w2n sponge_frontier)) h0 old
M0 Rb0 ltac:(lia) ArrFloor Small ltac:(lia) BOend ltac:(lia) ltac:(lia) ArrBuf Hi Fields FitPacket Size Finished Fe Rs RowsO ReadyO EmptyB).
Qed.
Theorem open_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init o ->reached output_init o body sys ->
reached body sys system_incorporate_then_mark inc ->open_scan_facts start sys o inc packet bs pl rows n bo arr ->QauI.block_outer_empty inc bs ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call inc (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->
exists tx extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Outer Build Frame Run Late Site Fe.
destruct Facts as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(F0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32 & F33 & F34 & F35 & F36 & F37 & F38 & F39 & F40 & F41).
exists tx;refine(first_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v
D (declaration_base _ _ _ D) Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 Outer (fun b1 _ S1 E1 _=>F41 b1 S1 E1)).
Qed.
End QdHg.

Module QcHo.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QEP QaO QaF Qag Qf9 Qax Qdy Qce.
Import Qah9 QTW QV7 QbB.
Import QGq QSd QaZ Qbm.
Import Qah0 Q8T Qb7 Qan.
Import Qbc Qcj QcV Qb3 Qqn QtK QEK QmD QdW Qay.
Import QkO QHZ QQj QG3.
Import QMd QbJ Qas QdH Qbx Qat QZR Qcy.
Import QFU QcI.
Import QbN QjK QiQ QSp Qf1 Qih Qfb QG2 Qgd Qdg QSP.
Import Qh2 Qe8 Qcr QcF Qib QZ QS4 Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qyr QTY.
Import Qsm QmJ QT QU QbZ Qap Qso QlX Qp4 Qai QcC QtA QeD Qdh Qi6 Qad Qau.
Import Qrh QK1.
Import Qkt QaD QaX Qam QaG QWQ Qpc Qez Qbu Qjn QaY QbY Qac Qbz Qi3.
Import Qae.
Import Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd.
Import QJz.
Import QwR Qid QHh QagY Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QavO Q8L.
Import QafC Qa7D Qaq8 Qbt3 QaQt Qbxk QqH Qaok Qlw Qvj QXt.

Import QhQ Ql9 Qai QdE QbY Qbz QBV Qaf.
Import Qxg.OpusSystemCutLater.
Import Qa3I QdHa QbnY QdHc QdHe QdHg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls merge_program merge_heap_price.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
 
Theorem system_seeded_from input ctxt s0 k lower sys (s:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->later_transaction_returns start(lower+1+1) ->
reached QG.entry_call start sys_body sys ->reached sys_body sys merge_program s ->lower+1+1<=clock s ->
exists bs tx arr extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros D start U P Seeds Txs Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(system_merge_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & final & Seen & Build & Frame & Run & Site & Fe & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(path_clock_bound _ _ _ _ Build)as T3.
assert(Late:lower+1+1<=clock inc)by lia.
destruct(every_merge_is_beacon_or_later input ctxt s0 k(lower+1)inc D U P(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia))as[First|Later].
- destruct(beacon_merge_empty input ctxt s0 k lower inc D U P Seeds Late First)as(sys1 & out & packet & bs & pl & rows & n & bo & arr & Ro & To & Se & Facts & Outer).
destruct(open_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Outer Build Frame Run ltac:(lia)Site Fe)as(tx & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
- destruct(later_merge_archive input ctxt s0 k lower inc D U P Seeds Txs Late Later)as(sys1 & out & packet & bs & pl & rows & n & bo & arr & Ro & To & Se & Facts).
destruct(scan_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Build Frame Run ltac:(lia)Site Fe)as(tx & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem system_merge_seeded:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0) sys_body sys ->reached sys_body sys merge_program s ->
exists bs tx arr extra H Old,seeded_merge s bs tx arr extra H Old).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys s Root At.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+2) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
assert(Seeds:payment_seeds(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts (N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0 (N.le_0_l _) U1 P1)as(Txs & _).
destruct(system_seeded_from input ctxt s0 (k+2) 0 (more_clock 2 sys) (more_clock 2 s) D U1 P1 Seeds Txs
(more_reached 2 _ _ _ _ Root) (more_reached 2 _ _ _ _ At) (N.le_add_l _ _))as(bs & tx & arr & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact(seeded_clock 2 s _ _ _ _ _ _ Seed).
Qed.
Theorem system_merge_work:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0) sys_body sys ->reached sys_body sys merge_program s ->
Qf4.work_at s merge_program merge_heap_price).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts system_merge_seeded)).
intros input ctxt s0 k (Facts & Seeds) sys s Root At.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Seeds sys s Root At)as(bs & tx & arr & extra & H & Old & hp & old & others & Src & bw & ow & T & F & _).
exact(merge_heap_work (set_clock k s0) s hp _ bs tx arr old others Src bw ow M (reached_trans _ _ _ _ _ _ Root At) T F).
Qed.
End Facts.
End QcHo.

Module QbZk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qbz QbY Qpc Qh2 QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import QavO.
Import Qaph.
Import QaYI QbiF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Example sys_tail_cut:
forallb(cut_entry sys_merge_mark tail_mark below_prep)(functions guestAst)=true /\
before_cut sys_merge_mark tail_mark below_prep sys_body=true /\
before_cut sys_merge_mark tail_mark below_prep storage_outer_tail=false /\
guest_sites sys_merge_mark sys_body=[system_incorporate_then_mark;system_incorporate_then_mark].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_tail_rest:exists q,system_incorporate_then_mark=Seq system_incorporate_call q /\excludes_site tail_mark below_prep q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Local Opaque storage_outer_tail prep_storage_scan account_scan_body excludes_site system_incorporate_then_mark.
Local Ltac dec_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(dec_head _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem sys_tail_origin {F}(sys st:state 64 F):
code sys=guest_table ->reached sys_body sys storage_outer_tail st ->
exists inc b first z,reached sys_body sys system_incorporate_then_mark inc /\reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\reached builder_incorporation_call b (While outer_guard account_scan_body) first /\state_frame first=state_frame b /\
evaluate(While outer_guard account_scan_body,first)=(None,z) /\reached builder_incorporation_call b storage_outer_tail z /\st=z.
Proof.
intros C R;destruct sys_tail_cut as(Closed & Root & Bad & Only);destruct tail_site_marks as(_ & N1 & N2).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_then_mark)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(path_code _ _ C _ _ Seen)as Ci.
destruct sys_tail_rest as(q0 & Shape0 & X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[Path1|(t0 & Et0 & Later0)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_tail t0 st q0 (none_code_tail _ _ _ Ci Et0) X0 Later0). }
clear Path;rename Path1 into Path.
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(storage_outer_tail=system_incorporate_call)in E;rewrite <-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct tail_incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_tail t st q (none_code_tail _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(storage_outer_tail=builder_incorporation_call)in E;rewrite <-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=function_body guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached builder_incorporation_call b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:state_frame first=state_frame b)by reflexivity.
assert(Cf:code first=guest_table)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2 (seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(no_tail _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(tail_self z st (none_code_tail _ _ _ Cf Ez) In5).
Qed.
End QbZk.

Module QbI9.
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
Import QT QN QJ QEP Qb3 QaO QaF Qag Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import Qah9 Qnw QTW QaY QV7 QbB QaP Qah.
Import QGq QSd QaZ Qbm QkO.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qa5 Qez QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import Qab Qbc Qcj QaP QcV Qb3 Qqn QlX QbZ QtK QEK QmD QdW Qay.
Import QkO QHZ QQj QG3.
Import QhZ QMd QbJ Qas QdH Qez Qjn Qbx Qat QZR Qcy QaA QaY.
Import QFU Qme QcC Qa5 QaL QcI Qao.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qaa8 QZI Qyr QTY.
Import finite_map alist.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Import HostMemory.
Import Qrh QK1.
Import Qkt QaD QaX Qam QaG QWQ Qpc Qez Qbu Qjn QaY Qac Qi3.
Import Qae.
Import Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd QafC.
Import QJz.
Import QwR Qid QHh QagY Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QIr.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QavO Q8L.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QXY Qaci Qa7P QbqF QbnY QbiF.
Import Basic Ast HostMemory.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Import QaFl.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Import QaV8 Qa5f QbY Qbz QaYI.
Import QBv QrX Qsa Qwv QDl QVR QaCz Qvt QFv Q45.

Import Qac QVY Qao Qaf QbeN.
Import QbZk QazJ Qblo QbiH Qa2y QaV8 Q45 QaPu QaFl QbnY QbqF Qa7P QbiF QOK QXY Qsa QrX QFv Qvt.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
 
Definition outer_ready {F}(z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot z tx 32 out /\leaf_table_slot z out 24 c /\w2n c<=2097152.
Lemma owned_outer (z:S)bs tx msg fence first owns:runtime_tables_owning z bs tx msg fence first owns ->outer_ready z.
Proof.
intros(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot z tx 32(table_address r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(single_entries z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Lemma outer_clock {F}(c:N)(z:state 64 F):outer_ready(more_clock c z) ->outer_ready z.
Proof. exact(fun H=>H). Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from QG.entry_call start(lower+1).
Hypothesis P:saved_pair_words QG.entry_call start(lower+1).
Hypothesis Seeds:payment_seeds start(lower+1).
Hypothesis Txs:later_transaction_returns start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D).
Theorem system_accounts sys0 inc (b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 system_incorporate_then_mark inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(system_merge_facts input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root Route)Time)
as(sys & out & packet & bs & pl & rows & n & bo & arr & _ & _ & _ & (tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts)).
cbv zeta in Facts.
do 41 (let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_ & _ & initialX & _ & _ & _ & _ & _ & _ & Input).
exact(owned_accounts b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem system_outer sys0 (z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 storage_outer_tail z ->lower+1+1<=clock z ->outer_ready z.
Proof.
intros Root0 At Time.
pose proof(declaration_base _ _ _ D)as Base.
destruct(sys_tail_origin sys0 z(path_code _ _(proj1 M)_ _ Root0)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(path_clock_bound _ _ _ _ Visit)as T2;pose proof(path_clock_bound _ _ _ _ Build)as T3.
destruct(system_merge_facts input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))
as(sys & out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys system_incorporate_call inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)
as(tx & msg & fence & first & h0 & outer & sources & _ & (owns & Tabs) & _).
exact(owned_outer z1 bs tx msg fence first owns Tabs).
Qed.
End At.
Theorem system_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
(forall inc (b:S),reached sys_body sys system_incorporate_then_mark inc ->reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->accounts_at b) /\
(forall z,reached sys_body sys storage_outer_tail z ->outer_ready z) /\
(forall st,reached sys_body sys builder_storage_scan st ->bounded_count_at st(strlit "inner")inner_limit)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _(covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order(set_clock(k+2)s0)M B(live_saved_pairs_sound _(proj1 M)Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
assert(Seeds:payment_seeds(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
split;[|split].
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(more_clock 2 sys)(more_clock 2 inc)(more_clock 2 b)
(more_reached 2 _ _ _ _ Root)(more_reached 2 _ _ _ _ Route)(more_reached 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(outer_clock 2 z(system_outer input ctxt s0(k+2)0 D U1 P1 Seeds Txs(more_clock 2 sys)(more_clock 2 z)
(more_reached 2 _ _ _ _ Root)(more_reached 2 _ _ _ _ At)(N.le_add_l _ _))).
- intros st At.
exact(sys_inner_count input ctxt s0(k+2)0 D U1 P1 Seeds Txs(more_clock 2 sys)(more_clock 2 st)
(more_reached 2 _ _ _ _ Root)(more_reached 2 _ _ _ _ At)(N.le_add_l _ _)).
Qed.
Definition system_tail:N:=tail_cost storage_row_price 2097152 inner_limit.
Lemma system_tail_mono m:m<=2097152 ->tail_cost storage_row_price m inner_limit<=system_tail.
Proof. intro L;unfold system_tail,tail_cost;pose proof(N.mul_le_mono_l m 2097152(statement_steps outer_loop+row_cost storage_row_price inner_limit)L);lia. Qed.
Definition system_builder_literal:N:=Eval vm_compute in builder_paid_price system_tail.
Lemma system_builder_literal_eq:builder_paid_price system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->paid_at C s p b ->paid_at C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A & B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
returns_paid storage_rate sys_body sys(function_body guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ system_tables storage_row_rate))).
intros input ctxt s0 k(Facts & Tables & Rate)sys Root s At Ms Hs.
change(reached sys_body sys builder_program s)in At;change(paid_at storage_rate s builder_program system_builder_literal).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer & Inner).
destruct(system_builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
destruct(Outer z Az)as(tx & out & c & Ts & Slot & Cell & Le).
refine(paid_more storage_rate z _ _ _(system_tail_mono(w2n c)Le)_).
refine(tail_paid storage_rate z storage_row_price tx out c inner_limit Mz Hz _ Ts Slot Cell _).
- exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Az)Rate).
- intros st Rs;exact(Inner st(reached_trans _ _ _ _ _ _ Az Rs)).
Qed.
End QbI9.

Module QbNT.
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
Import QT QN QJ QEP Qb3 QaO QaF Qag Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import Qah9 Qnw QTW QaY QV7 QbB QaP Qah.
Import QGq QSd QaZ Qbm QkO.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qa5 Qez QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import Qab Qbc Qcj QaP QcV Qb3 Qqn QlX QbZ QtK QEK QmD QdW Qay.
Import QkO QHZ QQj QG3.
Import QhZ QMd QbJ Qas QdH Qez Qjn Qbx Qat QZR Qcy QaA QaY.
Import QFU Qme QcC Qa5 QaL QcI Qao.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qaa8 QZI Qyr QTY.
Import finite_map alist.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Import HostMemory.
Import Qrh QK1.
Import Qkt QaD QaX Qam QaG QWQ Qpc Qez Qbu Qjn QaY Qac Qi3.
Import Qae.
Import Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd QafC.
Import QJz.
Import QwR Qid QHh QagY Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QavO Q8L.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QXY Qaci Qa7P QbqF QbnY QbiF.
Import Basic Ast HostMemory.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Import QaFl.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Import QaV8 Qa5f QbY Qbz QaYI.
Import QBv QrX Qsa Qwv QDl QVR QaCz Qvt QFv Q45.

Import Qac QVY Qao Qaf QbeN.
Import QbZk QazJ Qblo QbiH Qa2y QaV8 Q45 QaPu QaFl QbnY QbqF Qa7P QbiF QOK QXY Qsa QrX QFv Qvt.
Import QbI9.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Example system_builder_fits:system_builder_literal<=QbeJ.system_builder_flat.
Proof. vm_compute;discriminate. Qed.
Theorem system_builder_paid_holds:QbeJ.system_builder_paid.
Proof.
refine(covered_map _ _ _ system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(rate_at storage_rate QapR.heap_rate s _ _ _ _ Ms Hs(paid_more storage_rate s _ _ _ system_builder_fits(H sys Root s At Ms Hs))).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
End QbNT.

Module QbJa.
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
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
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
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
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
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QaV QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QO8 QaYG QaSo QaV4 QaYH Qa9z QbgK QapR QXZ QYt QaM.
Import QvP QKD QaJJ QaPv QQN QT2 Q4p Qwv QDl Qaq8 QaQt Qa3I Qao Qb3 QdG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaU9 Qdy Qax Qfb QaZ4 Qay.
Import QbeJ Qbln Qa3J.
Import QbeK Qc3P QbTq Qc3Q Qc3S QbAR.
Import Qbf Qajp Qsa Qvt QFv Qa2y QcHo QbNT QBv.
 
Theorem builder_delivered:builder_paid.
Proof. exact(transaction_builder_paid covered_facts covered_histories). Qed.
Theorem system_merge_delivered:system_merge_priced.
Proof.
refine(covered_map _ _ _(system_merge_work covered_facts covered_histories)).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Definition attempt_price:N:=101152278653741003748579600718163.
Definition withdrawals_price:N:=801063258182661370876543165029.
Definition joined_prices (block:N):prices:=
replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced fourth_prices
PayloadTrie trie_price)Header payload_price)Block block)Attempt attempt_price)
AccessList scanned_literal)Withdrawals withdrawals_price)
AccessCheck checked_cap)StateRoot paid_root_price)
SystemCall system_price)Requests requests_price)Transactions transactions_price.


 


Definition value_at (ph:phase):N:=joined_prices 0 ph.






 
End QbJa.

Module QbqG.
Import NArith Lia.
Local Open Scope N_scope.

 
Definition division_prefix (a d base q r:N) :=
r<d /\ a/base = d*q+r.

Lemma division_start a d base hi :
hi < d -> a/base = hi -> division_prefix a d base 0 hi.
Proof. unfold division_prefix. intros;rewrite N.mul_0_r;auto. Qed.

Lemma division_digit a d b radix q r digit k rem :
b<>0 -> radix<>0 ->
division_prefix a d (b*radix) q r ->
digit = (a/b) mod radix ->
radix*r+digit = d*k+rem -> rem < d ->
division_prefix a d b (radix*q+k) rem.
Proof.
intros B R [_ H] -> V L. split;[exact L|].
rewrite <- N.Div0.div_div in H.
pose proof (N.div_mod (a/b) radix R) as D. rewrite H in D. nia.
Qed.

Lemma division_bit a d b q r bit :
b<>0 -> division_prefix a d (b*2) q r -> bit=(a/b) mod 2 ->
let t:=2*r+bit in
if d<=?t then division_prefix a d b (2*q+1) (t-d)
else division_prefix a d b (2*q) t.
Proof.
intros B P E t.
assert (T:t<2*d).
{ unfold t. destruct P. rewrite E. pose proof (N.mod_lt (a/b) 2 ltac:(lia)). lia. }
destruct (d<=?t) eqn:C.
- apply N.leb_le in C. apply (division_digit a d b 2 q r bit _ _ B ltac:(lia) P E);unfold t in *;lia.
- apply N.leb_gt in C. rewrite <- (N.add_0_r (2*q)).
apply (division_digit a d b 2 q r bit _ _ B ltac:(lia) P E);unfold t in *;lia.
Qed.

Lemma division_read a d q r :
division_prefix a d 1 q r -> a/d=q /\ a mod d=r.
Proof.
intros [R H]. rewrite N.div_1_r in H.
split;symmetry;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.

 
Definition estimate (base hi lo top next q r:N) :=
hi = q*top+r /\ hi*base+lo < (q+1)*(top*base+next).

Lemma estimate_seed base hi lo top next q r :
lo<base -> hi=q*top+r -> r<top -> estimate base hi lo top next q r.
Proof.
intros L H R. split;[exact H|].
assert (T:hi+1 <= (q+1)*top) by nia.
pose proof (N.mul_le_mono_r _ _ base T). nia.
Qed.

Lemma estimate_cap base hi lo top next r :
hi=(base-1)*top+r -> hi*base+lo < base*(top*base+next) ->
estimate base hi lo top next (base-1) r.
Proof. unfold estimate. intros. split;[assumption|]. replace (base-1+1) with base by nia. assumption. Qed.

Lemma estimate_decrement base hi lo top next q r :
estimate base hi lo top next q r -> r*base+lo<q*next ->
estimate base hi lo top next (q-1) (r+top).
Proof.
intros [E H] G. assert (0<q) by nia.
split;[nia|]. rewrite N.sub_add by lia. rewrite E. nia.
Qed.

Lemma estimate_done base hi lo top next q r :
next<base -> q<base -> estimate base hi lo top next q r ->
(base<=r \/ q*next<=r*base+lo) ->
(hi*base+lo)/(top*base+next) = q.
Proof.
intros Nxt Q [E H] F.
assert (A:q*next<=r*base+lo) by (destruct F;nia).
assert (B:q*(top*base+next)<=hi*base+lo) by (rewrite E;nia).
symmetry. apply N.div_unique with (r:=hi*base+lo-q*(top*base+next));nia.
Qed.
End QbqG.

Module QbTs.
Import NArith Lia.
Import QbqG.
Local Open Scope N_scope.

 
Definition trial (b hi lo t v q r:N) :=
estimate b hi lo t v q r /\ q<b /\ r<2*b.

Lemma trial_max b hi lo t v :
0<b -> t<b -> v<b -> hi<b*t+v -> lo<b -> b*t<=hi ->
trial b hi lo t v (b-1) (hi-(b-1)*t).
Proof.
intros. split;[apply estimate_cap|split];nia.
Qed.

Lemma trial_div b hi lo t v q r :
t<b -> lo<b -> hi<b*t -> division_prefix hi t 1 q r ->
trial b hi lo t v q r.
Proof.
intros T L H [R E]. rewrite N.div_1_r in E.
split;[apply estimate_seed;nia|split;nia].
Qed.

Lemma trial_step b hi lo t v q r :
t<b -> r<b -> r*b+lo<q*v -> trial b hi lo t v q r ->
q<>0 /\ trial b hi lo t v (q-1) (r+t).
Proof.
intros T R H [E [Q B]]. split;[nia|]. split;[apply estimate_decrement;assumption|split;lia].
Qed.

Lemma trial_correct b hi lo t v q r :
v<b -> trial b hi lo t v q r ->
(b<=r \/ q*v<=r*b+lo) ->
let x:=hi*b+lo in let d:=t*b+v in
division_prefix x d 1 q (x-q*d).
Proof.
intros V [E [Q R]] End x d.
assert (D:0<d) by (unfold d;destruct E;nia).
assert (K:x/d=q) by exact(estimate_done _ _ _ _ _ _ _ V Q E End).
pose proof (N.div_mod x d ltac:(lia)) as A. rewrite K in A.
pose proof (N.mod_lt x d ltac:(lia)).
unfold division_prefix. rewrite N.div_1_r, (N.mul_comm q d). replace (x-d*q) with (x mod d);[auto|]. rewrite A at 2. rewrite N.add_comm,N.add_sub. reflexivity.
Qed.

 
Definition borrow (b u p k out next:N) :=
out<b /\ u+next*b=out+p+k.
Lemma subtract_pair b x y z u v q a c k h :
0<b -> z<b -> u<b -> v<b ->
borrow b x (q*u) 0 a k -> borrow b y (q*v) k c h ->
division_prefix ((z*b+y)*b+x) (v*b+u) 1 q ( (z*b+y)*b+x-q*(v*b+u) ) ->
z=h /\ division_prefix ((z*b+y)*b+x) (v*b+u) 1 q (c*b+a).
Proof.
intros B Z U V [A K] [C H] [R E]. rewrite N.div_1_r in E.
assert (F:(z*b+y)*b+x+h*b*b=q*(v*b+u)+c*b+a+z*b*b).
{ pose proof (f_equal (fun n=>n*b) H) as M. cbv beta in M. nia. }
assert (P:c*b+a<b*b) by nia.
assert (L:h<=z).
{ destruct(N.le_gt_cases h z);[assumption|].
assert ((z+1)*(b*b)<=h*(b*b)) by (apply N.mul_le_mono_r;lia). nia. }
assert (Bound:v*b+u<b*b) by nia.
assert (G:z<=h).
{ destruct(N.le_gt_cases z h);[assumption|].
assert ((h+1)*(b*b)<=z*(b*b)) by (apply N.mul_le_mono_r;lia). nia. }
assert (z=h) by lia. subst z. split;[reflexivity|]. unfold division_prefix. rewrite N.div_1_r. split;nia.
Qed.
End QbTs.

Module Qc3T.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import QayR QbTs.
Open Scope N_scope.

Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Lemma word_hi (w:word 64): w2n w/B < B.
Proof. apply N.Div0.div_lt_upper_bound. exact(w2n_lt w). Qed.
Lemma shr_hi (w:word 64):w2n (word_lsr w 32)=w2n w/B.
Proof.
rewrite word_lsr_n2w_div,w2n_n2w. apply N.mod_small.
change (w2n w/B<W). pose proof (word_hi w). lia.
Qed.
Lemma signed_top (w:word 64):
w2n (word_asr w 32)=
if 9223372036854775808<=?w2n w then (W-B)+w2n w/B else w2n w/B.
Proof.
unfold word_asr. rewrite word_msb_w2n. change (INT_MIN 64) with 9223372036854775808.
destruct (9223372036854775808<=?w2n w);[|apply shr_hi].
unfold word_or. rewrite shr_hi.
change (w2n (n2w (N.lor ((B-1)*2^32) (w2n w/B)):word 64)=(W-B)+w2n w/B).
rewrite N.lor_comm,pack_lanes by apply word_hi.
rewrite w2n_n2w. change (dimword 64) with W. change ((B-1)*2^32) with (W-B).
rewrite N.mod_small;[lia|pose proof(word_hi w);lia].
Qed.
Lemma sub_wrap (x y:word 64):
w2n (x-y)%w+w2n y=w2n x \/ w2n (x-y)%w+w2n y=w2n x+W.
Proof.
assert (A:w2n(x-y)%w<W) by exact(w2n_lt (x-y)%w).
assert (C:w2n y<W) by exact(w2n_lt y).
pose proof (f_equal w2n (WORD_SUB_ADD x y)) as E.
unfold word_add in E. rewrite w2n_n2w in E. change (dimword 64) with W in E.
destruct (N.lt_ge_cases (w2n(x-y)%w+w2n y) W) as [L|L].
- left. rewrite N.mod_small in E by exact L. exact E.
- right. rewrite N.Div0.mod_eq in E.
assert ((w2n(x-y)%w+w2n y)/W=1).
{ symmetry. apply N.div_unique with (r:=w2n(x-y)%w+w2n y-W);lia. }
rewrite H in E. lia.
Qed.
Lemma borrow_digit (x k p y:word 64) q :
w2n x<B -> w2n k<=q -> q<B -> w2n p<=q*(B-1) -> w2n y=w2n p mod B ->
let t:=(x-k-y)%w in let next:=(word_lsr p 32-word_asr t 32)%w in
borrow B (w2n x) (w2n p) (w2n k) (w2n t mod B) (w2n next) /\ w2n next<=q.
Proof.
intros X K Q P Y t next.
assert (T:w2n t<W) by exact(w2n_lt t).
assert (A:w2n(x-k)%w<W) by exact(w2n_lt (x-k)%w).
assert (Nw:w2n next<W) by exact(w2n_lt next).
assert (L:w2n y<B) by (rewrite Y;apply N.mod_lt;lia).
assert (S:w2n t+w2n k+w2n y=w2n x \/ w2n t+w2n k+w2n y=w2n x+W).
{ pose proof (sub_wrap x k). pose proof (sub_wrap (x-k)%w y). unfold t in *. lia. }
pose proof (sub_wrap (word_lsr p 32) (word_asr t 32)) as E.
fold next in E. rewrite shr_hi,signed_top in E.
pose proof (N.div_mod (w2n p) B ltac:(lia)) as DP.
pose proof (N.div_mod (w2n t) B ltac:(lia)) as DT.
pose proof (N.mod_lt (w2n t) B ltac:(lia)) as MT.
pose proof (word_hi p) as HP.
assert (F:w2n x+w2n next*B=w2n t mod B+w2n p+w2n k).
{ destruct (N.leb_spec 9223372036854775808 (w2n t));destruct S;lia. }
unfold borrow. split;[auto|lia].
Qed.
End Qc3T.

Module Qc3U.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import backend_common.
Import panLang.
Import panSem.
Import Ast.
Import Qb14 QaI5 Qc3T.
Open Scope N_scope.
Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Definition lo32 (x:word 64):=(x && n2w 4294967295)%w.
Lemma half_split x:
w2n x=B*w2n (word_lsr x 32)+w2n(lo32 x) /\ w2n(lo32 x)<B /\ w2n(word_lsr x 32)<B.
Proof.
rewrite shr_hi. unfold lo32,word_and. change (w2n(n2w 4294967295:word 64)) with (N.ones 32).
rewrite N.land_ones,w2n_n2w. change (dimword 64) with W. change (2^32) with B.
pose proof(N.mod_lt (w2n x) B ltac:(discriminate)) as L.
rewrite (N.mod_small _ W) by lia. split;[apply N.div_mod;discriminate|split;[exact L|apply word_hi]].
Qed.
Lemma limb_mul (x y:word 64):w2n x<B -> w2n y<B -> w2n(x*y)%w=w2n x*w2n y.
Proof.
intros. unfold word_mul. rewrite w2n_n2w. apply N.mod_small. change (dimword 64) with W. nia.
Qed.
Lemma shift_balance (x:word 64):
w2n(word_lsl x 32)+W*w2n(word_lsr x 32)=B*w2n x.
Proof.
rewrite shr_hi. change (w2n(n2w(w2n x*B):word 64)+W*(w2n x/B)=B*w2n x).
rewrite w2n_n2w. change (dimword 64) with W.
pose proof (N.div_mod (w2n x) B ltac:(discriminate)).
pose proof (N.mod_lt (w2n x) B ltac:(discriminate)).
replace (w2n x*B) with (B*(w2n x mod B)+(w2n x/B)*W) by lia.
rewrite N.Div0.mod_add,N.mod_small by lia. lia.
Qed.
Lemma carry_balance (a b r k:word 64):
word_add_carry a b (n2w 0)=(r,k) ->
w2n k<=1 /\ w2n r+W*w2n k=w2n a+w2n b.
Proof.
intros E. pose proof (add_limb_balance a b (n2w 0) r k ltac:(vm_compute;discriminate) E) as H.
change (w2n(n2w 0:word 64)) with 0 in H. rewrite N.add_0_r in H. exact H.
Qed.
Lemma exact_add (x y:word 64):w2n x+w2n y<W -> w2n(x+y)%w=w2n x+w2n y.
Proof. intros. unfold word_add. rewrite w2n_n2w. apply N.mod_small. assumption. Qed.
Theorem product_exact a b:
w2n(fst(product_words a b))+W*w2n(snd(product_words a b))=w2n a*w2n b.
Proof.
destruct (half_split a) as (A&AL&AH). destruct (half_split b) as (C&BL&BH).
unfold product_words. cbv zeta. fold (lo32 a) (lo32 b).
destruct (word_add_carry (lo32 a*word_lsr b 32)%w (word_lsr a 32*lo32 b)%w (n2w 0)) as [m k] eqn:M. cbv beta iota delta [fst snd].
destruct (word_add_carry (lo32 a*lo32 b)%w (word_lsl m 32) (n2w 0)) as [l e] eqn:L. cbv beta iota delta [fst snd].
destruct (carry_balance _ _ _ _ M) as [K Mid].
destruct (carry_balance _ _ _ _ L) as [E Low].
rewrite (limb_mul _ _ AL BH),(limb_mul _ _ AH BL) in Mid. rewrite (limb_mul _ _ AL BL) in Low.
pose proof (shift_balance m) as P.
assert (Sk:w2n(word_lsl k 32)=w2n k*B).
{ change (w2n(n2w(w2n k*B):word 64)=w2n k*B).
rewrite w2n_n2w,N.mod_small;[reflexivity|change (dimword 64) with W;lia]. }
assert (Val:w2n l+W*(w2n(word_lsr a 32)*w2n(word_lsr b 32)+
(w2n(word_lsr m 32)+(w2n k*B+w2n e)))=w2n a*w2n b).
{ rewrite A,C. nia. }
assert (X:w2n a<W) by exact(w2n_lt a).
assert (Y:w2n b<W) by exact(w2n_lt b).
rewrite (proj1 WORD_ADD_0).
assert (S1:w2n(word_lsl k 32+e)%w=w2n k*B+w2n e).
{ rewrite exact_add,Sk by (rewrite Sk;lia). reflexivity. }
assert (S2:w2n(word_lsr m 32+(word_lsl k 32+e))%w=w2n(word_lsr m 32)+(w2n k*B+w2n e)).
{ rewrite exact_add,S1 by (rewrite S1,shr_hi;pose proof(word_hi m);lia). reflexivity. }
rewrite exact_add;rewrite S2,(limb_mul _ _ AH BH);[exact Val|].
assert (w2n a*w2n b<W*W) by nia. lia.
Qed.
End Qc3U.

Module Qb6x.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx QqZ QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkT QTs QaB.
Import Qgu Qrz.

Import string.
Import mlstring.
Import QN QT Qjt.
Import Ast.

Import QsE Qa1 Qsp Qlk Qm1 QR9 Qhm.
Import QaM Qut QgB.
Import QuR Qa0 QaB.
Import QSW QaT.
Import Qazd Qb14 Qc3U.
Definition prod2 (a b:word 64):=panSem.RStruct [ValWord(fst(product_words a b));ValWord(snd(product_words a b))].
Definition prod4 (a b:word 64):=panSem.RStruct [ValWord(fst(product_words a b));ValWord(snd(product_words a b));zw;zw].
Lemma guest_mul64_exact {F} (s t:state 64 F) pc ls sh a w v :
lookup_code guest_table (strlit "mul64x64") [ValWord a;ValWord w]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=prod2 a w.
Proof.
unfold lookup_code;rewrite mul64_lookup;destruct (_ && _)%bool;[intros [= <- <- <-]|discriminate].
apply (evaluated_product_words _ _ a w);unfold has_word;change (locals (set_locals _ _)) with (FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord w));
repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma multiply_words {F} (s t:state 64 F) a w v :
code s=guest_table -> FLOOKUP (locals s) (strlit "a")=Some(word256 a) ->
FLOOKUP (locals s) (strlit "b")=Some(word256 w) ->
evaluate(function_body guestFn_u256_mul,s)=(Some(panSem.Return v),t) -> v=prod4 a w.
Proof.
intros C A B E;unfold function_body in E;cbn [guestFn_u256_mul body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
match type of E with context [evaluate(If ?g ?p _,_)] =>
assert (G:eval s g=Some(ValWord(n2w 1))) by (cbn [eval extra.OPT_MMAP];rewrite A,B;reflexivity);
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E;
change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true in E;
destruct (evaluate(p,s)) as [[res|] u] eqn:U end.
- injection E as -> _;destruct (returned_bind _ _ _ _ _ _ _ _ U) as (vs & pc & ls & sh & value & z & q & args & L & calc & R).
cbn [extra.OPT_MMAP eval] in args;rewrite A,B in args;injection args as <-.
rewrite C in L;pose proof (guest_mul64_exact (dec_clock s) z _ _ _ a w value L calc) as ->.
apply return_expr in R;cbn [eval extra.OPT_MMAP set_var set_locals locals] in R;rewrite FLOOKUP_UPDATE in R;injection R as <-;reflexivity.
- destruct (normal_bind _ _ _ _ _ _ _ U) as (vs & pc & ls & sh & value & z & q & args & L & calc & R & _).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;match type of R with context [eval ?st ?expr]=>destruct (eval st expr) end;[match type of R with context [if ?c then _ else _]=>destruct c end|];discriminate.
Qed.

Theorem small_product {F} (s t:state 64 F) a b v :
code s=guest_table ->
FLOOKUP (locals s) (strlit "a")=Some(word256 a) ->
FLOOKUP (locals s) (strlit "b")=Some(word256 b) ->
evaluate(function_body guestFn_u256_mul,s)=(Some(panSem.Return v),t) ->
w2n a*w2n b<18446744073709551616 -> v=word256(n2w(w2n a*w2n b)).
Proof.
intros C A B E L. rewrite (multiply_words _ _ _ _ _ C A B E).
pose proof(product_exact a b) as P.
assert (Z:snd(product_words a b)=n2w 0).
{ apply word_eq_w2n. change (w2n(n2w 0:word 64)) with 0. lia. }
assert (X:fst(product_words a b)=n2w(w2n a*w2n b)).
{ apply word_eq_w2n. rewrite Z in P. change (w2n(n2w 0:word 64)) with 0 in P.
rewrite w2n_n2w,N.mod_small by exact L. lia. }
unfold prod4. rewrite X,Z. reflexivity.
Qed.
End Qb6x.

Module QbqH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx QqZ QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkT QTs QaB.
Import Qgu Qrz.

Import string.
Import mlstring.
Import QN QT Qjt.
Import Ast.

Import QsE Qa1 Qsp Qlk Qm1 QR9 Qhm.
Import QaM Qut QgB.
Import QuR Qa0 QaB.
Import QSW QaT.
Import Qazd QcgN Qb14 Qc3U Qb6x.
Import backend_common.
Local Opaque guest_table evaluate.
Local Abbreviation W := (18446744073709551616%N).
Definition four_value (a b c d:word 64):=w2n a+W*(w2n b+W*(w2n c+W*w2n d)).
Definition quad_value (a b c d:word 64):=panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d].
Lemma mul_step {F} dst sh a b p (s t:state 64 F) out x y :
evaluate(DecCall dst sh (strlit "mul64x64") [a;b] p,s)=(Some(panSem.Return out),t) ->
code s=guest_table ->eval s a=Some(ValWord x) ->eval s b=Some(ValWord y) ->
exists z u:state 64 F,code z=guest_table /\ evaluate(p,set_var dst (prod2 x y) (set_locals (locals s) z))=(Some(panSem.Return out),u).
Proof.
intros E C A B;destruct (returned_bind _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & value & z & u & args & L & calc & R).
cbn [extra.OPT_MMAP] in args;rewrite A,B in args;injection args as <-.
rewrite C in L;pose proof (guest_mul64_exact (dec_clock s) z _ _ _ x y _ L calc) as ->.
exists z,u;split;[rewrite (evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Definition product_out (v:panSem.v 64) n :=
exists a b c d e f g h, v=panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\
four_value a b c d+W*W*W*W*four_value e f g h=n.
Lemma prod2_zero a : prod2 a (n2w 0)=zero128.
Proof.
pose proof (product_exact a (n2w 0)) as H. change(w2n(n2w 0:word 64)) with 0 in H.
assert (L:fst(product_words a (n2w 0))=n2w 0) by (apply word_eq_w2n;change(w2n(n2w 0:word 64)) with 0;lia).
assert (R:snd(product_words a (n2w 0))=n2w 0) by (apply word_eq_w2n;change(w2n(n2w 0:word 64)) with 0;lia).
unfold prod2. rewrite L,R. reflexivity.
Qed.
Local Opaque product_words word_add_carry.
Lemma prim_balance (a b:word 64) v :
pan_primop AddCarry [ValWord a;ValWord b;ValWord (n2w 0)]=Some v ->
exists r k,v=panSem.RStruct [ValWord r;ValWord k] /\ w2n k<=1 /\
w2n r+W*w2n k=w2n a+w2n b.
Proof.
intro Q. change ((let '(r,k):=word_add_carry a b (n2w 0) in Some(panSem.RStruct [ValWord r;ValWord k]))=Some v) in Q.
destruct (word_add_carry a b (n2w 0)) as [r k] eqn:K. injection Q as <-.
exists r,k. split;[reflexivity|exact(carry_balance _ _ _ _ K)].
Qed.
Lemma prim_low (a:word 64) v :
pan_primop AddCarry [ValWord a;ValWord (n2w 0);ValWord (n2w 0)]=Some v ->
v=panSem.RStruct [ValWord a;ValWord (n2w 0)].
Proof.
intros P. destruct (prim_balance _ _ _ P) as (r&k&->&K&L).
change(w2n(n2w 0:word 64)) with 0 in L.
assert (w2n a<W) by exact(w2n_lt a).
assert (r=a) by (apply word_eq_w2n;lia).
assert (k=n2w 0) by (apply word_eq_w2n;change(w2n(n2w 0:word 64)) with 0;lia).
subst;reflexivity.
Qed.
Lemma full_return {F} (s t:state 64 F) a b c d w v :
code s=guest_table -> FLOOKUP (locals s) (strlit "a")=Some (quad_value a b c d) ->
FLOOKUP (locals s) (strlit "b")=Some (word256 w) ->
evaluate(function_body guestFn_u256_mul_full,s)=(Some(panSem.Return v),t) ->
product_out v (four_value a b c d*w2n w).
Proof.
intros C A B E;unfold function_body in E;cbn [guestFn_u256_mul_full body] in E.
Ltac read_operand A B :=
cbn [eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;
repeat match goal with |- context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x|change q with y] end;
first [rewrite A|rewrite B];reflexivity.
Ltac launch_mul A B E :=
let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in
let D:=fresh "D" in
edestruct (mul_step _ _ _ _ _ _ _ _ _ _ E ltac:(cbn [set_var set_locals code];assumption)
ltac:(read_operand A B) ltac:(read_operand A B)) as (z & u & Cz & D);clear E;rename D into E.
do 16 launch_mul A B E.
rewrite !prod2_zero in E.
Ltac fullstep E :=
let D:=fresh "Rhs" in let E':=fresh "E'" in let P:=fresh "P" in
lazymatch type of E with
| evaluate(Dec _ _ _ _,_)=_ =>
destruct (returned_decl _ _ _ _ _ _ _ E) as (? & ? & D & E' & _);clear E;rename E' into E;injection D as <-
| evaluate(Seq (Assign _ _ _) _,_)=_ =>
destruct (after_assignment _ _ _ _ _ _ E) as (? & D & E');clear E;rename E' into E;injection D as <-
| evaluate(Seq (Primitive _ _ _) _,_)=_ =>
destruct (return_after_primitive _ _ _ _ _ _ _ E) as (? & ? & D & P & E');clear E;rename E' into E;injection D as <-;
first [apply prim_low in P;subst | let K:=fresh "Carry" in let S:=fresh "Sum" in destruct (prim_balance _ _ _ P) as (?&?&->&K&S);clear P]
end.
repeat fullstep E.
apply return_expr in E;injection E as <-.
repeat rewrite (proj1 WORD_ADD_0) in *.
repeat rewrite (proj2 WORD_ADD_0) in *.
do 8 eexists. split;[reflexivity|].
repeat match goal with H:context[w2n (?p+?q)%w] |- _ =>
rewrite (exact_add p q) in H by lia end.
pose proof (product_exact a w) as A0. pose proof (product_exact b w) as A1.
pose proof (product_exact c w) as A2. pose proof (product_exact d w) as A3.
unfold four_value. change (w2n (n2w 0:word 64)) with 0.
rewrite !N.mul_add_distr_r. repeat rewrite <-N.mul_assoc. lia.
Qed.
End QbqH.

Module QaV9.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QbqG.
Import QayR.

Lemma bit_from_low h lo i :
i<32 -> (h*2^32+lo)/2^i mod 2 = lo/2^i mod 2.
Proof.
intros I. replace (h*2^32+lo) with (lo+(h*2^(31-i)*2)*2^i).
2:{ replace (h*2^(31-i)*2*2^i) with (h*2^(31-i+1+i))
by (rewrite !N.pow_add_r;change (2^1) with 2;ring).
replace (31-i+1+i) with 32 by lia. lia. }
rewrite N.div_add by (apply N.pow_nonzero;lia).
rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma joined_value (lo r u v:word 64) i :
i<32 -> w2n r<2^32 ->
wordLang.word_sh ast.Lsl r (w2n (n2w 1:word 64))=Some u ->
wordLang.word_sh ast.Lsr lo (w2n (n2w i:word 64))=Some v ->
w2n (word_or u (word_or (word_and v (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0))) =
2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change (Some (word_lsl r 1)=Some u) in S. injection S as <-.
rewrite small_word in T by (unfold wrap;lia). unfold wordLang.word_sh in T.
replace (dimindex 64<=?i) with false in T by (symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change (Some (word_lsr lo i)=Some v) in T. injection T as <-.
replace (word_and (n2w 1) (word_1comp (n2w 0:word 64))) with (n2w 1:word 64) by (vm_compute;reflexivity).
assert (A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(below_wrap lo)].
assert (2^i<>0) by (apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt (w2n lo/2^i) 2 ltac:(lia)) as B.
rewrite <- (n2w_w2n r) at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change (w2n(n2w 0:word 64)) with 0.
change (w2n(n2w 1:word 64)) with (N.ones 1).
change (dimindex 64-1<?1) with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change (2^1) with 2. repeat (rewrite (small_word (w2n lo / 2^i mod 2)) by (unfold wrap in *;lia)). rewrite (small_word (w2n r * 2)) by (unfold wrap in *;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in *;lia). lia.
Qed.
Lemma q_push i q t :
0<i -> i<=32 -> q*2^i<2^32 ->
wordLang.word_sh ast.Lsl (n2w 1:word 64) (w2n (n2w(i-1):word 64))=Some t ->
word_or (n2w(q*2^i)) (word_or t (n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by (unfold wrap;lia).
apply left_shift in S;[subst t|lia]. rewrite word_lsl_n2w.
change (dimindex 64-1) with 63. destruct (N.ltb_spec 63 (i-1));[lia|].
assert (A:2^(i-1)<2^i) by (apply N.pow_lt_mono_r;lia).
assert (B:2^i<=2^32) by (apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change (w2n(n2w 0:word 64)) with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in *;lia).
rewrite n2w_w2n,small_word by(unfold wrap in *;lia). rewrite N.lor_comm. rewrite (pack_lanes _ q _ A).
replace (q*2^i) with (q*(2*2^(i-1))) by (rewrite <-N.pow_succ_r';replace (N.succ (i-1)) with i by lia;reflexivity).
f_equal;ring.
Qed.
Definition divide_inputs (vs:list (panSem.v 64)) (_:world) :=
exists h l d, vs=[ValWord h;ValWord l;ValWord d] /\ w2n h<w2n d /\ w2n l<2^32 /\ w2n d<2^32.
Definition divide_result (vs:list (panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=
exists h l d q r, vs=[ValWord h;ValWord l;ValWord d] /\ v=panSem.RStruct [ValWord q;ValWord r] /\
w'=w /\ division_prefix (w2n h*2^32+w2n l) (w2n d) 1 (w2n q) (w2n r).
Definition prefix_bits (lo d h:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,
i<=32 /\ division_prefix (w2n h*2^32+w2n lo) (w2n d) (2^i) q (w2n r) /\ q*2^i<2^32 /\
l=[(strlit "i",ValWord (n2w i));(strlit "r",ValWord r);(strlit "q",ValWord (n2w(q*2^i)));(strlit "hi",ValWord h);(strlit "lo",ValWord lo);(strlit "d",ValWord d)] /\u=w /\ a+100*i<=3300.
Theorem divide_value F:@spec_ok F (strlit "div64by32") (tracked divide_inputs 4000 divide_result).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil divide_decl eq_refl).
intros vs w kx kr Sh ((h&lo&d&->&H&L&D)&Hx&Hr). clear Sh.
unfold guestFn_div64by32;open_step;walk;try(apply Hx;unfold after in *;lia).
apply(open_loop (prefix_bits lo d h w)).
{ exists 32,0,h;split;[lia|]. split.
- apply division_start;[exact H|]. symmetry. apply N.div_unique with (r:=w2n lo);nia.
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a (i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(0<i) by(destruct(N.eq_dec i 0) as [->|];[exfalso;apply G;reflexivity|lia]).
rewrite down_word by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
all: assert (I:i-1<32) by lia;
pose proof (joined_value lo r w0 w1 (i-1) I ltac:(pose proof(proj1 P);lia) Sh Sh0) as J;
remember (word_or w0 (word_or (word_and w1 (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0))) as t;
assert (Pow:2^i=2^(i-1)*2) by
(rewrite N.mul_comm,<-N.pow_succ_r';replace (N.succ (i-1)) with i by lia;reflexivity);
pose proof P as P';rewrite Pow in P';
pose proof (division_bit _ _ _ _ _ _ (N.pow_nonzero 2 (i-1) ltac:(lia)) P' (eq_sym (bit_from_low (w2n h) (w2n lo) _ I))) as V;
cbv zeta in V;rewrite <- J in V.
+ apply word_test in H1. cbn [word_cmp] in H1. rewrite lower_iff in H1.
apply Bool.negb_true_iff,N.ltb_ge in H1.
rewrite (proj2 (N.leb_le _ _) H1) in V.
rewrite (q_push i q w2 H0 Le Low Sh1).
exists (i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
* assert (U:q<2^(32-i)).
{ apply N.mul_lt_mono_pos_r with (p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite <-N.pow_add_r. replace (32-i+i) with 32 by lia. exact Low. }
assert (W:2^32=2^(32-i)*2^i) by (rewrite <-N.pow_add_r;f_equal;lia).
pose proof (N.mul_le_mono_r _ _ (2^i) (ltac:(lia):q+1<=2^(32-i))). nia.
* split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
+ apply word_test_not in H1. cbn [word_cmp] in H1. rewrite lower_iff in H1.
apply Bool.negb_false_iff,N.ltb_lt in H1.
rewrite (proj2 (N.leb_gt _ _) H1) in V.
exists (i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace (2*q*2^(i-1)) with (q*2^i) by (rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
- apply word_test_not in G. rewrite QaZ5.small_less in G by lia.
apply N.ltb_ge in G. assert (i=0) by lia. subst i.
split;[apply Hx;unfold after in *;lia|]. apply Hr;[unfold after in *;lia|].
exists h,lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in *;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End QaV9.

Module QaHJ.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QbqG QaV9.
Definition radix32:N:=2^32.
Definition limb (a i:N) := a/radix32^i mod radix32.
Lemma limb_small a i:limb a i<radix32.
Proof. unfold limb. apply N.mod_lt;discriminate. Qed.

Lemma quotient_digit a d i q r c s :
division_prefix a d (radix32^(i+1)) q r ->
division_prefix (r*radix32+limb a i) d 1 c s ->
division_prefix a d (radix32^i) (radix32*q+c) s /\ limb (a/d) i=c.
Proof.
intros P S. assert (C:c<radix32).
{ destruct P as [R _]. destruct S as [_ H]. rewrite N.div_1_r in H.
pose proof (limb_small a i). nia. }
rewrite N.pow_add_r,N.pow_1_r in P.
assert (Next:division_prefix a d (radix32^i) (radix32*q+c) s).
{ apply (division_digit a d (radix32^i) radix32 q r (limb a i));try exact P;try reflexivity.
- apply N.pow_nonzero;discriminate.
- discriminate.
- destruct S as [_ E]. rewrite N.div_1_r in E. rewrite N.mul_comm. exact E.
- exact(proj1 S). }
split;[exact Next|]. destruct Next as [L E].
assert (Q:a/radix32^i/d=radix32*q+c) by (symmetry;apply N.div_unique with (r:=s);assumption).
unfold limb. rewrite N.Div0.div_div,(N.mul_comm d),<-N.Div0.div_div,Q.
rewrite N.add_comm,(N.mul_comm radix32),N.Div0.mod_add,N.mod_small by exact C. reflexivity.
Qed.

Definition cell (p:word 64) (i:N) := (p+n2w i*n2w 8)%w.
Definition digits_at (w:world) p a low high :=
forall i, low<=i -> i<high -> w2n(digit_at w p i)=limb a i.
Definition disjoint_digits (p q:word 64) :=
forall i j,i<8 -> j<8 -> cell p i<>cell q j.
Definition single_inputs a d (vs:list(panSem.v 64)) (w:world) :=
exists q r u m v,vs=[ValWord q;ValWord r;ValWord u;ValWord(n2w m);ValWord v;ValWord(n2w 1)] /\
m<=8 /\ a<radix32^m /\ 0<d /\ d<radix32 /\ w2n(word_at w v)=d /\ digits_at w u a 0 m /\
digits_at w q 0 m 8 /\ disjoint_digits q u /\ (forall i,i<8 -> r<>cell q i).
Definition single_result a d (vs:list(panSem.v 64)) (w0:world) (_:panSem.v 64) (w:world) :=
wg w=wg w0 /\
exists q tail,vs=ValWord q::tail /\ digits_at w q (a/d) 0 8.
Definition single_bits (w0:world) E a d q u m (l:env) (w:world) (cost:N) :=
wg w=wg w0 /\ exists j c k,j<=m /\ division_prefix a d (radix32^j) c (w2n k) /\
digits_at w q (a/d) j 8 /\ digits_at w u a 0 j /\
l=upd (strlit "j") (ValWord(n2w j)) (upd (strlit "k") (ValWord k) E) /\ cost+4100*j<=80000.
Definition short_table:specs:=[(strlit "div64by32",tracked divide_inputs 4000 divide_result)].
Lemma short_ok F:@specs_ok F short_table.
Proof. apply specs_cons;[apply divide_value|apply specs_nil]. Qed.
Theorem single_spec F a d:@spec_ok F (strlit "divmnu") (tracked (single_inputs a d) long_price (single_result a d)).
Proof.
apply(body_ok F short_table 40 _ _ _ _ _ (short_ok F) long_decl eq_refl).
intros vs w kx kr Sh ((q&r&u&m&v&->&M&A&D&B&V&U&Q&Sep&Out)&Hx&Hr). clear Sh.
unfold guestFn_divmnu,short_table;cbn [function_body body].
one_step;do 2 (one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
2:{ discriminate First. }
lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (single_bits w l a d q u m)) end.
{ split;[reflexivity|]. exists m,0,(n2w 0). split;[lia|]. split.
- apply division_start;[exact D|apply N.div_small;exact A].
- split.
+ intros i I J. rewrite Q by lia. unfold limb.
assert (L:a/d<radix32^i).
{ apply N.Div0.div_lt_upper_bound.
assert (radix32^m<=radix32^i) by (apply N.pow_le_mono_r;[discriminate|lia]). nia. }
rewrite N.div_small by (pose proof (N.pow_nonzero radix32 i ltac:(discriminate));lia).
rewrite N.div_small by exact L. reflexivity.
+ split;[exact U|]. split;[reflexivity|unfold after;lia]. }
intros l w1 cost (Glob&j&c&k&Le&P&T&Read&->&Pay);enter Hx.
- apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
+ do 3 eexists. split;[reflexivity|]. rewrite V. split;[exact (proj1 P)|].
split;[change (w2n(digit_at w1 u (j-1))<radix32);rewrite Read by lia;apply limb_small|exact B].
+ match goal with X:divide_result _ _ _ _ |- _ =>
destruct X as (h1&l1&d1&q1&r1&Eq&Ret&W&QR);
injection Eq as E1 E2 E3;subst h1 l1 d1;injection Ret as E4;subst l;subst w'
end.
rewrite V in QR. change (division_prefix (w2n k*radix32+w2n(digit_at w1 u (j-1))) d 1 (w2n q1) (w2n r1)) in QR.
rewrite Read in QR by lia.
assert (J:j-1+1=j) by lia.
destruct (quotient_digit a d (j-1) c (w2n k) _ _ ltac:(rewrite J;exact P) QR) as [Next Val].
lwalk;fin Hx.
split;[exact Glob|]. exists (j-1),(radix32*c+w2n q1),r1. split;[lia|]. split;[exact Next|]. split.
* intros i I Y. rewrite digit_stored by lia. destruct (N.eqb_spec (j-1) i);[subst i;symmetry;exact Val|apply T;lia].
* split.
-- intros i I Y. rewrite <- Read by lia. unfold digit_at,word_at,stored;cbn [wm].
destruct(decide _) as [X|X];[exfalso;exact(Sep (j-1) i ltac:(lia) ltac:(lia) X)|reflexivity].
-- split;[reflexivity|unfold after in *;lia].
- apply word_test_not in G. cbn [word_cmp] in G. rewrite lower_iff in G.
rewrite small_word in G by (unfold wrap;lia). rewrite small_word in G by (unfold wrap;lia).
apply N.ltb_ge in G. assert (j=0) by lia. subst j.
lwalk;fin Hx. apply Hr;[unfold after,long_price,round_price in *;lia|].
split;[exact Glob|]. exists q. eexists. split;[reflexivity|]. intros i I Y. rewrite <-T by lia.
unfold digit_at,word_at,stored;cbn [wm]. destruct(decide _) as [X|X];[exfalso;exact(Out i Y X)|reflexivity].
Qed.
End QaHJ.

Module Qcq1.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaHJ QbqH.
Lemma pair_shift (a:word 64) b :
(w2n a+wrap*b)/wrap=b.
Proof. rewrite N.mul_comm,N.div_add by (unfold wrap;discriminate).
rewrite N.div_small by apply below_wrap. reflexivity. Qed.
Lemma pair_drop (a:word 64) b i:
limb (w2n a+wrap*b) (2+i)=limb b i.
Proof. unfold limb. rewrite N.pow_add_r,<-N.Div0.div_div.
change (radix32^2) with wrap;rewrite pair_shift;reflexivity. Qed.
Lemma pair_low (a:word 64) b:limb (w2n a+wrap*b) 0=w2n a mod radix32.
Proof.
unfold limb;rewrite N.pow_0_r,N.div_1_r.
change wrap with (radix32*radix32);rewrite <-N.mul_assoc,(N.mul_comm radix32 (radix32*b)),N.Div0.mod_add;reflexivity.
Qed.
Lemma pair_high (a:word 64) b:limb (w2n a+wrap*b) 1=w2n a/radix32.
Proof.
unfold limb;rewrite N.pow_1_r. change wrap with (radix32*radix32).
rewrite <-N.mul_assoc,(N.mul_comm radix32 (radix32*b)),N.div_add by discriminate.
rewrite (N.mul_comm radix32 b),N.Div0.mod_add,N.mod_small by apply high_part. reflexivity.
Qed.
Definition exact_put (vs:list(panSem.v 64)) (w:world) (_:panSem.v 64) (w':world):Prop:=
forall p a b c d,vs=[ValWord p;quad_value a b c d] ->
wg w'=wg w /\ digits_at w' p (four_value a b c d) 0 8 /\
forall x,(forall i,i<8 ->cell p i<>x) ->word_at w' x=word_at w x.
Theorem exact_put_spec F:@spec_ok F (strlit "u256_to_digits") (tracked put_args 200 exact_put).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil put_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|x [|? ?]]];try discriminate Sh;try contradiction Few;clear Sh.
cbn [put_args four] in Few.
destruct x as [?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]]|? ?];try contradiction Few;clear Few.
unfold guestFn_u256_to_digits;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after in *;lia|].
repeat match goal with H:ordinaryDomain _ |- _=>clear H end.
repeat match goal with H:wordLang.word_sh ast.Lsr _ _=Some _ |- _=>apply right_shift in H end.
intros p' a' b' c' d' E;unfold quad_value in E;injection E as <- <- <- <- <-;split;[reflexivity|].
match goal with |-context[digits_at ?W p]=>match W with context[stored (stored (stored (stored (stored (stored (stored (stored w p ?c0) _ ?c1) _ ?c2) _ ?c3) _ ?c4) _ ?c5) _ ?c6) _ ?c7]=>pose proof(eight_digits w p c0 c1 c2 c3 c4 c5 c6 c7) as At end end.
cbv zeta in At;destruct At as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
split.
- intros j _ Hj;assert(j=0\/j=1\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]] by lia.
all:rewrite ?A0,?A1,?A2,?A3,?A4,?A5,?A6,?A7,?low_part.
all:unfold four_value;change 18446744073709551616 with wrap.
all:try match goal with H:w2n ?x=_ |-w2n ?x=_=>rewrite H end.
all:repeat match goal with |- _=limb (w2n ?x+wrap*?y) ?i=>
let j:=eval compute in (i-2) in change (limb (w2n x+wrap*y) i) with (limb (w2n x+wrap*y) (2+j));rewrite (pair_drop x y j) end.
all:try rewrite pair_low;try rewrite pair_high;try reflexivity.
+ unfold limb;rewrite N.pow_0_r,N.div_1_r;reflexivity.
+ unfold limb;rewrite N.pow_1_r,N.mod_small by apply high_part;reflexivity.
- intros x Sep.
assert(S: p<>x /\ (p+n2w 8)%w<>x /\ (p+n2w 16)%w<>x /\ (p+n2w 24)%w<>x /\ (p+n2w 32)%w<>x /\ (p+n2w 40)%w<>x /\ (p+n2w 48)%w<>x /\ (p+n2w 56)%w<>x).
{ repeat split;[specialize(Sep 0 eq_refl)|specialize(Sep 1 eq_refl)|specialize(Sep 2 eq_refl)|specialize(Sep 3 eq_refl)|specialize(Sep 4 eq_refl)|specialize(Sep 5 eq_refl)|specialize(Sep 6 eq_refl)|specialize(Sep 7 eq_refl)];
unfold cell in Sep;rewrite word_mul_n2w in Sep;cbn [N.mul Pos.mul] in Sep;try rewrite (proj1 WORD_ADD_0) in Sep;exact Sep. }
destruct S as (S0&S1&S2&S3&S4&S5&S6&S7).
unfold word_at,stored;cbn [wm];repeat (destruct(decide _);[contradiction|]);reflexivity.
Qed.
End Qcq1.

Module Qc3V.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaHJ.
Definition exact_counted (vs:list (panSem.v 64)) (w:world) (v:panSem.v 64) (w':world):Prop:=match vs with
[panSem.Val (Word p);panSem.Val (Word n)]=>w'=w /\exists r,v=ValWord (n2w r) /\r<=w2n n /\(forall j,r<=j ->j<w2n n ->digit_at w p j=n2w 0) /\(0<r ->digit_at w p (r-1)<>n2w 0)|_=>False end.
Theorem exact_count_spec F:@spec_ok F (strlit "digits_len") (tracked word_pair 1000 exact_counted).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil len_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite <-(n2w_w2n n) in *;rewrite small_word in * by apply below_wrap;set(m:=w2n n) in *;clearbody m;clear n.
assert(Vm:w2n (n2w m:word 64)=m) by(apply small_word;unfold wrap;lia);cbn [exact_counted] in Hr;rewrite Vm in Hr.
apply(open_loop (count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a (i & Le & -> & -> & Zero & Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(0<i) by(destruct(N.eq_dec i 0) as [->|];[exfalso;apply G;reflexivity|lia]).
rewrite down_word by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
+ apply Hr;[unfold after in *;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[exact Zero|intros _;apply word_test in H1;cbn [word_cmp] in H1;exact(nonzero_seen _ H1)]]]]].
+ exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in *;lia]]]].
intros j A B;destruct(N.eq_dec j (i-1)) as [->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_ |- _=>apply word_test_not in H1;exact(zero_seen _ H1) end.
- assert(i=0) as -> by(destruct(N.eq_dec i 0) as [|D];[assumption|exfalso;apply word_test_not in G;cbn [word_cmp] in G;rewrite lower_iff in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n (n2w 0:word 64)) with 0 in G;lia]).
walk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after in *;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[exact Zero|lia]]]]].
Qed.

Lemma drop_zero_limbs a m r : a<radix32^m ->r<=m ->
(forall j,r<=j ->j<m ->limb a j=0) ->a<radix32^r.
Proof.
revert r;induction m using N.peano_ind;intros r A R Z.
- assert(r=0) by lia;subst;exact A.
- destruct(N.eq_dec r (N.succ m)) as [->|D];[exact A|].
apply IHm;[|lia|intros;apply Z;lia].
specialize(Z m ltac:(lia) ltac:(lia));unfold limb in Z.
rewrite N.mod_small in Z by (apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|rewrite N.pow_succ_r',N.mul_comm in A;exact A]).
pose proof(N.div_mod a (radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
pose proof(N.mod_lt a (radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
rewrite Z,N.mul_0_r in *;lia.
Qed.
Lemma measured_length w p a m r:
a<radix32^m ->digits_at w p a 0 m ->r<=m ->
(forall j,r<=j ->j<m ->digit_at w p j=n2w 0) ->
(0<r ->digit_at w p (r-1)<>n2w 0) ->
a<radix32^r /\ (0<r ->radix32^(r-1)<=a).
Proof.
intros A D R Z T;split.
- eapply drop_zero_limbs;[exact A|exact R|]. intros j L U.
rewrite <-(D j ltac:(lia) U),Z by assumption;reflexivity.
- intro P;destruct(N.le_gt_cases (radix32^(r-1)) a) as [L|L];[exact L|].
exfalso;apply T;[exact P|]. apply word_eq_w2n;rewrite D by lia.
unfold limb;rewrite N.div_small by lia;reflexivity.
Qed.
Lemma divisor_length w p d r :
0<d -> d<2^34 ->digits_at w p d 0 8 ->r<=8 ->
(forall j,r<=j ->j<8 ->digit_at w p j=n2w 0) ->
(0<r ->digit_at w p (r-1)<>n2w 0) ->
(r=1 /\ d<radix32) \/ (r=2 /\ radix32<=d /\ 1<=limb d 1<=3).
Proof.
intros P B D R Z T.
destruct(measured_length w p d 8 r ltac:(change (d<2^256);lia) D R Z T) as [U L].
assert(0<r) by (destruct (N.eq_dec r 0) as [->|];[change(d<1) in U;lia|lia]).
specialize(L H).
assert(r<=2).
{ destruct(N.le_gt_cases r 2);[assumption|].
assert(radix32^2<=radix32^(r-1)) by (apply N.pow_le_mono_r;[discriminate|lia]).
change (2^64<=radix32^(r-1)) in H1;lia. }
destruct(N.eq_dec r 1) as [->|];[left;split;[reflexivity|exact U]|].
assert(r=2) by lia;subst r;right;split;[reflexivity|].
change (radix32<=d) in L;split;[exact L|].
unfold limb;rewrite N.pow_1_r.
assert(d/radix32<4) by (apply N.div_lt_upper_bound;[discriminate|exact B]).
rewrite N.mod_small by (unfold radix32 in *;lia).
split;[apply N.div_le_lower_bound;[discriminate|rewrite N.mul_1_r;exact L]|lia].
Qed.
End Qc3V.

Module QaM0.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaHJ.
Definition area (base:word 64) (off:N):=(base+n2w off)%w.
Lemma cells_distinct base x y i j :
x+8*i<1024 -> y+8*j<1024 ->x+8*i<>y+8*j ->
cell (area base x) i<>cell (area base y) j.
Proof.
intros A B H E. unfold cell,area in E.
rewrite !word_mul_n2w,<-!WORD_ADD_ASSOC,!word_add_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n) in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Lemma store_other w p i c q j:cell p i<>cell q j ->
digit_at (stored w (cell p i) c) q j=digit_at w q j.
Proof.
unfold digit_at,word_at,stored,cell;cbn [wm]. intro D;destruct(decide _);[contradiction|reflexivity].
Qed.
Definition dividend_area base w a d:=
wg w (strlit "u256_ws")=Some(ValWord base) /\
digits_at w (area base 424) a 0 8 /\ digits_at w (area base 560) d 0 8.
Definition cleared base w a d m:=dividend_area base w a d /\ digits_at w (area base 216) 0 0 m.
Lemma clear_next base w a d i:i<16 ->cleared base w a d i ->
cleared base (stored w (cell (area base 216) i) (n2w 0)) a d (i+1).
Proof.
intros I ((G&U&V)&Q);split.
- split;[exact G|];split;intros j L B;rewrite store_other by (apply cells_distinct;lia);auto.
- intros j L B;unfold cell;rewrite digit_stored by lia.
destruct(N.eqb_spec i j);[|apply Q;lia].
unfold limb;rewrite N.Div0.div_0_l;reflexivity.
Qed.
Lemma clear_remainder base w a d i:i<8 ->cleared base w a d 16 ->
cleared base (stored w (cell (area base 352) i) (n2w 0)) a d 16.
Proof.
intros I ((G&U&V)&Q);split;[split;[exact G|split]|];intros j L B;rewrite store_other by (apply cells_distinct;lia);auto.
Qed.
Definition div_call base m n :=[ValWord(area base 216);ValWord(area base 352);
ValWord(area base 424);ValWord(n2w m);ValWord(area base 560);ValWord(n2w n)].
Definition ws_args a d n (vs:list(panSem.v 64)) w:=
exists base m,vs=div_call base m n /\ cleared base w a d 16 /\
m<=8 /\ n<=m /\ a<radix32^m /\ 0<d /\ d<2^34 /\
((n=1 /\ d<radix32) \/ (n=2 /\ radix32<=d /\ 1<=limb d 1<=3)).
Lemma ws_single a d vs w:ws_args a d 1 vs w -> single_inputs a d vs w.
Proof.
intros (base&m&->&((G&U&V)&Q)&M&L&A&D&B&[(E&S)|(E&_) ]);[|discriminate].
exists (area base 216),(area base 352),(area base 424),m,(area base 560).
split;[reflexivity|]. split;[exact M|]. split;[exact A|]. split;[exact D|]. split;[exact S|].
split.
- specialize(V 0 ltac:(lia) eq_refl);unfold digit_at,limb in V.
rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0),N.pow_0_r,N.div_1_r,N.mod_small in V by exact S;exact V.
- split;[intros j J K;apply U;lia|]. split;[intros j J K;apply Q;lia|].
split;[intros i j I J;apply cells_distinct;lia|].
intros i I;pose proof(cells_distinct base 352 216 0 i ltac:(lia) ltac:(lia) ltac:(lia)) as X.
unfold cell in X;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in X;exact X.
Qed.
Import QaiS.
Definition ws_any a d (vs:list(panSem.v 64)) w:=exists n,ws_args a d n vs w.
Theorem ws_cases F a d :
@spec_ok F (strlit "divmnu") (tracked (ws_args a d 2) long_price (single_result a d)) ->
@spec_ok F (strlit "divmnu") (tracked (ws_any a d) long_price (single_result a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh ((n&X)&Hx&Hr).
assert(n=1 \/ n=2) by (destruct X as (?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as [->| ->].
- exact (single_spec F a d ps body sh Decl s w vs kx kr M W L Sh (conj (ws_single _ _ _ _ X) (conj Hx Hr))).
- exact (Two ps body sh Decl s w vs kx kr M W L Sh (conj X (conj Hx Hr))).
Qed.
End QaM0.

Module Qa1k.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QatG QaHJ QbqH Qcq1 Qc3V QaM0 Qazd QSW.
Definition keep_read:=tracked (fun _ _=>True) 100 (fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F (strlit "digits_to_u256") keep_read.
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil words_decl eq_refl).
intros vs w kx kr Sh (_&Hx&Hr).
destruct vs as [|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked put_args 200 exact_put);
(strlit "digits_len",tracked word_pair 1000 exact_counted);
(strlit "divmnu",tracked (ws_any a d) long_price (single_result a d));
(strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F (strlit "divmnu") (tracked (ws_args a d 2) long_price (single_result a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F (exact_calls a d).
Proof.
intro T;apply specs_cons;[apply exact_put_spec|apply specs_cons;[apply exact_count_spec|apply specs_cons;[apply ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d (vs:list(panSem.v 64)) w:=
vs=[ValWord(area base 424);ValWord(n2w 8);word256 (n2w d)] /\
wg w (strlit "u256_ws")=Some(ValWord base) /\ digits_at w (area base 424) a 0 8 /\
a<2^256 /\ 0<d /\ d<2^34 /\ d<=a.
Definition exact_result base a d (_:list(panSem.v 64)) (w:world) (_:panSem.v 64) w':=
wg w' (strlit "u256_ws")=Some(ValWord base) /\ digits_at w' (area base 216) (a/d) 0 8.
Definition clear_state E base a d n target (l:env) (w:world) (k:N):Prop:=
exists i,i<=n /\ l=upd (strlit "i") (ValWord (n2w i)) E /\ k+60*(n-i)<=target /\
cleared base w a d (if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d ->
@spec_ok F (strlit "digits_divmod") (tracked (exact_args base a d) divmod_price (exact_result base a d)).
Proof.
intro T;apply(body_ok F (exact_calls a d) 40 _ _ _ _ _ (exact_calls_ok F a d T) divmod_decl eq_refl).
intros vs w kx kr Sh ((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn [function_body body].
lwalk;fin2 Hx.
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as <-;injection H0 as <-;injection H1 as <-.
destruct(H3 (area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0) eq_refl) as (GG&VV&Frame).
assert(E:four_value (n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold four_value;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:digits_at w' (area base 424) a 0 8).
{ intros j L U. unfold digit_at. rewrite Frame;[apply Read;lia|intros i I;apply cells_distinct;lia]. }
match goal with X:exact_counted _ w' _ ?u,Y:exact_counted _ ?u _ _ |- _=>
destruct Y as (->&m&Em&M&Zm&Tm);destruct X as (->&n&En&N&Zn&Tn);injection Em as ->;injection En as -> end.
change (w2n(n2w 8:word 64)) with 8 in *.
destruct(measured_length _ _ a 8 m A UU M Zm Tm) as (Ma&_).
destruct(measured_length _ _ d 8 n ltac:(change(d<2^256);lia) VV N Zn Tn) as (_&Nd).
pose proof(divisor_length _ _ d n D B VV N Zn Tn) as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1)) by (apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (clear_state l base a d 16 5000)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0) in U;lia]. }
intros l u e (i&Li&->&Pay&Cl);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply clear_next;assumption]]]. }
apply word_test_not in G;cbn [word_cmp] in G;rewrite lower_iff in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16) by lia;subst i.
clear G;lwalk;fin2 Hx.
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0 |- _=>apply more_up in L;unfold wrap;lia end. }
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (clear_state l base a d 8 8000)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply clear_remainder;assumption]]]. }
clear G;lwalk;fin2 Hx.
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,divmod_price,long_price,round_price in *;lia|].
subst w'1.
match goal with Y:single_result _ _ _ _ _ _ |- _=>destruct Y as (Keep&q&tail&Eq&Ans);injection Eq as <- _ end.
split;[rewrite Keep;exact (proj1 (proj1 Cl'))|exact Ans].
Qed.
End Qa1k.

Module Qcq2.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QatG QbqH Qazd QSW.
Definition lt_args a b c d x (vs:list(panSem.v 64)) (_:world) :=
vs=[quad_value a b c d;word256 x].
Definition lt_post a b c d (x:word 64) (_:list(panSem.v 64)) (w:world) (v:panSem.v 64) w' :=
w'=w /\ ((v=ValWord(n2w 1) /\ four_value a b c d<w2n x) \/
(v=ValWord(n2w 0) /\ w2n x<=four_value a b c d)).
Lemma higher_limb a b c d (x:word 64):
(b<>n2w 0 \/ c<>n2w 0 \/ d<>n2w 0) ->w2n x<=four_value a b c d.
Proof.
intros H. pose proof (below_wrap x) as L. unfold wrap in L.
assert (P:forall z:word 64,z<>n2w 0 ->0<w2n z).
{ intros z Z;destruct(N.eq_dec (w2n z) 0) as [E|];[exfalso;apply Z;rewrite <- (n2w_w2n z),E;reflexivity|lia]. }
unfold four_value;destruct H as [N|[N|N]];apply P in N;lia.
Qed.
Lemma lt_value F a b c d x:@spec_ok F (strlit "u256_lt")
(tracked (lt_args a b c d x) 100 (lt_post a b c d x)).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil lt_decl eq_refl).
intros vs w kx kr Sh (->&Hx&Hr);clear Sh.
unfold guestFn_u256_lt,quad_value,word256,zw;cbn [function_body body];lwalk;try(apply Hx;unfold after;lia).
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:repeat match goal with
| E:(if word_cmp NotEqual ?t _ then _ else _)<>_ |- _=>apply word_test in E;apply nonzero_seen in E
| E:(if word_cmp NotEqual ?t _ then _ else _)=_ |- _=>apply word_test_not in E;apply zero_seen in E;subst t
| E:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply word_test in E;cbn [word_cmp] in E;rewrite lower_iff in E;apply N.ltb_lt in E
| E:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply word_test_not in E;cbn [word_cmp] in E;rewrite lower_iff in E;apply N.ltb_ge in E
end.
all:try solve[match goal with E:w2n ?y<w2n _ |- _=>change (w2n y<0) in E;lia end].
all:try solve[right;split;[reflexivity|apply higher_limb;auto]].
all:change (four_value a (n2w 0) (n2w 0) (n2w 0)) with (w2n a+0);rewrite N.add_0_r;first[left;split;[reflexivity|assumption]|right;split;[reflexivity|assumption]].
Qed.
End Qcq2.

Module QcHp.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QatG QaHJ QbqH QayR.
Lemma joined_digit (x y:word 64): w2n x<radix32 -> w2n y<radix32 ->
w2n (word_or x (word_or (word_lsl y 32) (n2w 0)))=w2n x+w2n y*radix32.
Proof.
intros A B. rewrite <- (n2w_w2n y) at 1;rewrite word_lsl_n2w. change (dimindex 64-1) with 63.
cbn [N.ltb N.compare Pos.compare Pos.compare_cont].
unfold word_or. change (w2n(n2w 0:word 64)) with 0.
rewrite N.lor_0_r,n2w_w2n. change (2^32) with radix32.
rewrite (small_word (w2n y*radix32)) by(unfold wrap,radix32 in *;lia).
unfold radix32;rewrite pack_lanes by exact A. rewrite small_word by(unfold wrap,radix32 in *;lia).
reflexivity.
Qed.
Lemma limb_decompose a i:a/radix32^i=limb a i+radix32*(a/radix32^(i+1)).
Proof.
unfold limb;rewrite N.pow_add_r,N.pow_1_r,<-N.Div0.div_div.
rewrite N.add_comm. apply N.div_mod;discriminate.
Qed.
Lemma eight_value a: a<2^256 ->
a=(limb a 0+limb a 1*radix32)+wrap*((limb a 2+limb a 3*radix32)+
wrap*((limb a 4+limb a 5*radix32)+wrap*(limb a 6+limb a 7*radix32))).
Proof.
intros B. pose proof (limb_decompose a 0) as E.
rewrite N.pow_0_r,N.div_1_r in E.
do 7 (cbn [N.add Pos.add Pos.succ Pos.add_carry] in E;rewrite (limb_decompose a _) in E).
cbn [N.add Pos.add Pos.succ Pos.add_carry] in E.
rewrite N.div_small in E by exact B. unfold wrap,radix32 in *;lia.
Qed.
Definition read_args a (vs:list(panSem.v 64)) w :=exists p,vs=[ValWord p] /\ digits_at w p a 0 8 /\ a<2^256.
Definition read_result a (_:list(panSem.v 64)) (w:world) (v:panSem.v 64) w' :=
w'=w /\ exists b c d e,v=quad_value b c d e /\ four_value b c d e=a.
Lemma join_at a w p i:digits_at w p a 0 8 ->i+1<8 ->
w2n (word_or (digit_at w p i) (word_or (word_lsl (digit_at w p (i+1)) 32) (n2w 0)))=
limb a i+limb a (i+1)*radix32.
Proof.
intros D U. rewrite joined_digit;rewrite !D by lia;try apply limb_small;reflexivity.
Qed.
Lemma read_spec F a:@spec_ok F (strlit "digits_to_u256") (tracked (read_args a) 100 (read_result a)).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil words_decl eq_refl).
intros vs w kx kr Sh ((p&->&D&B)&Hx&Hr);clear Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|].
unfold read_result;split;[reflexivity|]. do 4 eexists;split;[reflexivity|].
repeat match goal with H:wordLang.word_sh ast.Lsl _ _=Some ?y |- _=>apply left_shift in H;[subst y|reflexivity] end.
pose proof(join_at a w p 0 D eq_refl) as L0.
pose proof(join_at a w p 2 D eq_refl) as L2.
pose proof(join_at a w p 4 D eq_refl) as L4.
pose proof(join_at a w p 6 D eq_refl) as L6.
unfold digit_at in L0,L2,L4,L6.
rewrite !word_mul_n2w in L0,L2,L4,L6.
cbn [N.add Pos.add Pos.succ Pos.add_carry N.mul Pos.mul] in L0,L2,L4,L6.
rewrite (proj1 WORD_ADD_0) in L0.
change (w2n(n2w 32:word 64)) with 32.
unfold four_value;rewrite L0,L2,L4,L6;symmetry;exact(eight_value a B).
Qed.
End QcHp.

Module Qc3W.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QbqG QayR.

Lemma joined_value (lo r u v:word 64) i :
i<64 -> w2n r<2^63 ->
wordLang.word_sh ast.Lsl r (w2n (n2w 1:word 64))=Some u ->
wordLang.word_sh ast.Lsr lo (w2n (n2w i:word 64))=Some v ->
w2n (word_or u (word_or (word_and v (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0))) =
2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change (Some (word_lsl r 1)=Some u) in S. injection S as <-.
rewrite small_word in T by (unfold wrap;lia). unfold wordLang.word_sh in T.
replace (dimindex 64<=?i) with false in T by (symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change (Some (word_lsr lo i)=Some v) in T. injection T as <-.
replace (word_and (n2w 1) (word_1comp (n2w 0:word 64))) with (n2w 1:word 64) by (vm_compute;reflexivity).
assert (A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(below_wrap lo)].
assert (2^i<>0) by (apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt (w2n lo/2^i) 2 ltac:(lia)) as B.
rewrite <- (n2w_w2n r) at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change (w2n(n2w 0:word 64)) with 0.
change (w2n(n2w 1:word 64)) with (N.ones 1).
change (dimindex 64-1<?1) with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change (2^1) with 2. repeat (rewrite (small_word (w2n lo / 2^i mod 2)) by (unfold wrap in *;lia)). rewrite (small_word (w2n r * 2)) by (unfold wrap in *;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in *;lia). lia.
Qed.
Lemma q_push i q t :
0<i -> i<=64 -> q*2^i<2^64 ->
wordLang.word_sh ast.Lsl (n2w 1:word 64) (w2n (n2w(i-1):word 64))=Some t ->
word_or (n2w(q*2^i)) (word_or t (n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by (unfold wrap;lia).
apply left_shift in S;[subst t|lia]. rewrite word_lsl_n2w.
change (dimindex 64-1) with 63. destruct (N.ltb_spec 63 (i-1));[lia|].
assert (A:2^(i-1)<2^i) by (apply N.pow_lt_mono_r;lia).
assert (B:2^i<=2^64) by (apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change (w2n(n2w 0:word 64)) with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in *;lia).
rewrite n2w_w2n,small_word by(unfold wrap in *;lia). rewrite N.lor_comm. rewrite (pack_lanes _ q _ A).
replace (q*2^i) with (q*(2*2^(i-1))) by (rewrite <-N.pow_succ_r';replace (N.succ (i-1)) with i by lia;reflexivity).
f_equal;ring.
Qed.

Definition small_inputs (vs:list (panSem.v 64)) (_:world) :=
exists x d, vs=[ValWord x;ValWord d] /\ 0<w2n d /\ w2n d<=2^63.
Definition small_result (vs:list (panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=
exists x d q r, vs=[ValWord x;ValWord d] /\ v=panSem.RStruct [ValWord q;ValWord r] /\
w'=w /\ division_prefix (w2n x) (w2n d) 1 (w2n q) (w2n r).
Definition small_bits (x d:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,
i<=64 /\ division_prefix (w2n x) (w2n d) (2^i) q (w2n r) /\ q*2^i<2^64 /\
l=[(strlit "i",ValWord (n2w i));(strlit "r",ValWord r);(strlit "q",ValWord (n2w(q*2^i)));(strlit "a",ValWord x);(strlit "b",ValWord d)] /\u=w /\ a+100*i<=6500.
Theorem small_value F:@spec_ok F (strlit "udivmod") (tracked small_inputs 7000 small_result).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil QatG.small_decl eq_refl).
intros vs w kx kr Sh ((lo&d&->&H&D)&Hx&Hr). clear Sh.
unfold guestFn_udivmod;open_step;walk;try(apply Hx;unfold after in *;lia).
{ apply word_test in H0. cbn [word_cmp] in H0. apply bool_decide_spec in H0. subst d. change (0<0) in H. lia. }
{ match goal with X:context[word_cmp Lower _ _] |- _ => apply word_test in X;cbn [word_cmp] in X;rewrite lower_iff in X;apply N.ltb_lt in X end.
apply Hr;[unfold after;lia|]. exists lo,d,(n2w 0),lo. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. apply division_start;[assumption|apply N.div_1_r]. }
apply(open_loop (small_bits lo d w)).
{ exists 64,0,(n2w 0). split;[lia|]. split.
- apply division_start;[exact H|]. apply N.div_small. exact (below_wrap lo).
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a (i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(Pos:0<i) by(destruct(N.eq_dec i 0) as [->|];[exfalso;apply G;reflexivity|lia]).
rewrite down_word by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
all: match goal with X:context[word_cmp NotLower _ _] |- _ => rename X into Cond end.
all: assert (I:i-1<64) by lia;
pose proof (joined_value lo r w0 w1 (i-1) I ltac:(pose proof(proj1 P);lia) Sh Sh0) as J;
remember (word_or w0 (word_or (word_and w1 (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0))) as t;
assert (Pow:2^i=2^(i-1)*2) by
(rewrite N.mul_comm,<-N.pow_succ_r';replace (N.succ (i-1)) with i by lia;reflexivity);
pose proof P as P';rewrite Pow in P';
pose proof (division_bit _ _ _ _ _ _ (N.pow_nonzero 2 (i-1) ltac:(lia)) P' (eq_refl : (w2n lo/2^(i-1)) mod 2=(w2n lo/2^(i-1)) mod 2)) as V;
cbv zeta in V;rewrite <- J in V.
+ apply word_test in Cond. cbn [word_cmp] in Cond. rewrite lower_iff in Cond.
apply Bool.negb_true_iff,N.ltb_ge in Cond.
rewrite (proj2 (N.leb_le _ _) Cond) in V.
rewrite (q_push i q w2 Pos Le Low Sh1).
exists (i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
* assert (U:q<2^(64-i)).
{ apply N.mul_lt_mono_pos_r with (p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite <-N.pow_add_r. replace (64-i+i) with 64 by lia. exact Low. }
assert (W:2^64=2^(64-i)*2^i) by (rewrite <-N.pow_add_r;f_equal;lia).
pose proof (N.mul_le_mono_r _ _ (2^i) (ltac:(lia):q+1<=2^(64-i))). nia.
* split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
+ apply word_test_not in Cond. cbn [word_cmp] in Cond. rewrite lower_iff in Cond.
apply Bool.negb_false_iff,N.ltb_lt in Cond.
rewrite (proj2 (N.leb_gt _ _) Cond) in V.
exists (i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace (2*q*2^(i-1)) with (q*2^i) by (rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
- apply word_test_not in G. rewrite QaZ5.small_less in G by lia.
apply N.ltb_ge in G. assert (i=0) by lia. subst i.
split;[apply Hx;unfold after in *;lia|]. apply Hr;[unfold after in *;lia|].
exists lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in *;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End Qc3W.

Module Qb6y.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QaiS QadD Qazd Qer QSW QbqH.
Lemma or_pair_zero (a b:word 64):word_or a b=n2w 0 <-> a=n2w 0 /\ b=n2w 0.
Proof.
split;[|intros [-> ->];reflexivity].
intro E;apply (f_equal w2n) in E;unfold word_or in E;change (w2n(n2w 0:word 64)) with 0 in E.
rewrite small_word in E by (apply (or_fits _ _ 64 eq_refl);[exact(w2n_lt a)|exact(w2n_lt b)]).
apply N.lor_eq_0_iff in E as [A B];split;[rewrite <- (n2w_w2n a),A|rewrite <- (n2w_w2n b),B];reflexivity.
Qed.
Lemma or_quad_zero (a b c d:word 64):
word_or a (word_or b (word_or c (word_or d (n2w 0))))=n2w 0 <-> four_value a b c d=0.
Proof.
rewrite !or_pair_zero. unfold four_value.
split;[intros (->&->&->&->&_);reflexivity|].
intro H;repeat split;apply word_eq_w2n;change (w2n(n2w 0:word 64)) with 0;lia.
Qed.
Definition from_post (vs:list(panSem.v 64)) (_:world) v (_:world) := forall x,vs=[ValWord x] ->v=word256 x.
Definition from_op :=tracked (fun _ _=>True) 100 from_post.
Lemma from_spec F:@spec_ok F (strlit "u256_from_word") from_op.
Proof.
apply(body_ok F [] 5 _ _ _ _ _ specs_nil from_lookup eq_refl).
intros vs w kx kr Sh (_&Hx&Hr).
destruct vs as [|[[x]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_u256_from_word;open_step;walk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|intros y E;injection E as <-;reflexivity].
Qed.
Definition zero_post (vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) := forall a b c d,vs=[quad_value a b c d] ->
exists z,v=ValWord z /\ (z=n2w 0 <-> four_value a b c d<>0).
Definition zero_op:=tracked (fun _ _=>True) 100 zero_post.
Lemma zero_spec F:@spec_ok F (strlit "u256_is_zero") zero_op.
Proof.
apply(body_ok F [] 5 _ _ _ _ _ specs_nil iszero_lookup eq_refl).
intros vs w kx kr Sh (_&Hx&Hr).
destruct vs as [|[|xs|] [|? ?]];try discriminate Sh.
destruct xs as [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_u256_is_zero;open_step;lwalk;try(apply Hx;unfold after in *;lia).
assert(O:wordLang.word_op Or [a;b;c;d]=Some (word_or a (word_or b (word_or c (word_or d (n2w 0)))))) by reflexivity.
rewrite O;lwalk;try(apply Hx;unfold after in *;lia).
all:apply Hr;[unfold after;lia|intros x y u v E;unfold quad_value in E;injection E as <- <- <- <-;eexists;split;[reflexivity|]].
all:rewrite <-or_quad_zero;cbn [word_cmp] in H.
all:destruct (bool_decide _) eqn:Z;[apply bool_decide_spec in Z|assert (NZ:word_or a (word_or b (word_or c (word_or d (n2w 0))))<>n2w 0) by (intro Y; match type of Z with ?b=false => assert(b=true) by (apply bool_decide_spec;exact Y) end; congruence)].
all:assert(Nz:(n2w 1:word 64)<>n2w 0) by (intro Y;apply (f_equal w2n) in Y;discriminate);intuition congruence.
Qed.
End Qb6y.

Module QdHh.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QatG QaHJ QbqH Qcq1 QcHp QaM0 Qa1k Qcq2 Qc3W QbqG Qazd QSW Qb6y.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,
tracked (exact_args base a d) divmod_price (exact_result base a d) vs w kx kr.
Definition both_calls a b c d x:specs:=[
(strlit "u256_lt",tracked (lt_args a b c d x) 100 (lt_post a b c d x));
(strlit "udivmod",tracked small_inputs 7000 small_result);
(strlit "u256_to_digits",tracked put_args 200 exact_put);
(strlit "digits_divmod",flex_digits (four_value a b c d) (w2n x));
(strlit "digits_to_u256",tracked (read_args (four_value a b c d/w2n x)) 100 (read_result (four_value a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F (four_value a b c d) (w2n x) ->
@specs_ok F (both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply lt_value|apply specs_cons;[apply small_value|apply specs_cons;[apply exact_put_spec|apply specs_cons;[|apply specs_cons;[apply read_spec|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh (base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n (_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=
exists a b c d r s t u, v=panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ four_value a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal (n2w _) (n2w 1) then _ else _)=_ |- _=>discriminate H | H:(if word_cmp Equal (n2w 0) (n2w 1) then _ else _)<>_ |- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with |- _ /\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F (four_value a b c d) (w2n x) ->
@spec_ok F (strlit "u256_divmod") (tracked (lt_args a b c d x) word_price (result_pair (four_value a b c d/w2n x))).
Proof.
intros P B T;apply (body_ok F (both_calls a b c d x) 40 _ _ _ _ _ (both_calls_ok F a b c d x T) both_decl eq_refl).
intros vs w kx kr Sh (E&Hx&Hr);unfold lt_args in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,quad_value,word256,zw;cbn [function_body body];together;fin3 Hx.
{ apply word_test in H;cbn [word_cmp] in H;apply bool_decide_spec in H.
apply or_pair_zero in H as [X _];subst x;change (0<0) in P;lia. }
{ reflexivity. }
match goal with Y:lt_post _ _ _ _ _ _ _ _ _ |- _=>destruct Y as (->&[(->&L)|(->&L)]) end.
- unfold ValWord;together;fin3 Hx.
apply Hr;[unfold after,word_price,divmod_price,long_price,round_price in *;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;fin3 Hx.
+ exists a,x;split;[reflexivity|split;[exact P|lia]].
+ match goal with Y:small_result _ _ _ _ |- _=>destruct Y as (aa&xx&q&r&Eq&->&_&QR);injection Eq as <- <- end.
match goal with E:(if word_cmp Equal (word_or _ _) _ then _ else _)<>_ |- _=>
apply word_test in E;cbn [word_cmp] in E;apply bool_decide_spec in E;
rewrite !or_pair_zero in E;destruct E as (->&->&->&_) end.
together;apply Hr;[unfold after,word_price,divmod_price,long_price,round_price in *;lia|].
do 8 eexists;split;[reflexivity|].
change (w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(division_read _ _ _ _ QR)).
+ destruct v as [[base]|?|? ?];cbv beta iota;together;fin3 Hx.
destruct(H6 (area base 424) a b c d eq_refl) as (GG&DD&_).
assert(Lim:four_value a b c d<2^256).
{ clear;pose proof(below_wrap a);pose proof(below_wrap b);pose proof(below_wrap c);pose proof(below_wrap d);unfold four_value,wrap in *;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;fin3 Hx|]. intros r u cost C (GU&Q);together;fin3 Hx.
match goal with Y:wg u _=Some ?z |- _=>is_var z;rewrite GU in Y;injection Y as <- end. unfold ValWord;cbv beta iota.
together;fin3 Hx.
{ exists (area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize (four_value a b c d);intros y;nia. }
destruct H9 as (_&e&f&g&h&->&Ans).
destruct (quad_words r (eq_sym H7)) as (r1&r2&r3&r4&->).
unfold quad_value;cbv beta iota;together;fin3 Hx.
apply Hr;[unfold after,word_price,divmod_price,long_price,round_price in *;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End QdHh.

Module QcfP.
Import NArith Lia.
Local Open Scope N_scope.

 
Definition taylor_window (n d i a:N) :=
1 <= i /\ i <= 1284 /\ a < 2^256 /\
(a = 0 \/ (0 < d /\
((514*d <= n /\ i <= 256 /\ 2^(i-1) <= a) \/
(n < 514*d /\ a*2^(i-1028) < 2^256)))).

Lemma taylor_initial n d a :
a < 2^256 -> (d=0 -> a=0) -> taylor_window n d 1 a.
Proof.
intros A Z. unfold taylor_window. split;[lia|]. split;[lia|]. split;[exact A|].
destruct (N.eq_dec a 0);[now left|]. right. split;[lia|].
destruct (N.le_gt_cases (514*d) n).
- left. change (514*d<=n /\ 1<=256 /\ 1<=a). lia.
- right. change (n<514*d /\ a*1<2^256). lia.
Qed.

Lemma taylor_active n d i a :
taylor_window n d i a -> a<>0 -> i<=1283 /\ 0<d.
Proof.
intros (_&I&_&[Z|[D [[_ [J _]]|[_ A]]]]) H; try lia.
assert (i<>1284);[intro E;subst i;change (a * 2^256 < 2^256) in A;lia|lia].
Qed.

Lemma taylor_advance n d i a b :
taylor_window n d i a -> a<>0 -> b<2^256 ->
b = (a*n)/(i*d) -> taylor_window n d (i+1) b.
Proof.
intros W H B E. destruct (taylor_active _ _ _ _ W H) as [I D].
destruct W as (Lo&_&_&[Z|[_ [[L [J G]]|[L G]]]]);[contradiction| |].
- assert (Q:2*a<=b).
{ rewrite E. apply N.div_le_lower_bound;[nia|].
assert (T:2*(i*d)<=n) by nia. pose proof (N.mul_le_mono_l _ _ a T). nia. }
assert (P:2^((i+1)-1)<=b).
{ replace (i+1-1) with (N.succ (i-1)) by lia.
rewrite N.pow_succ_r';lia. }
assert (i<>256).
{ intro T;subst i. change (2^256<=b) in P. lia. }
unfold taylor_window. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. left. repeat split;lia.
- unfold taylor_window. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. right. split;[exact L|].
destruct (N.le_gt_cases 1028 i) as [J|J].
+ assert (Q:(i*d)*b<=a*n) by (rewrite E;apply N.Div0.mul_div_le).
assert (T:2*n<i*d) by nia.
assert (R:2*b<=a).
{ destruct (N.eq_dec b 0);[lia|].
pose proof (proj1 (N.mul_lt_mono_pos_l b _ _ ltac:(lia)) T). nia. }
replace (i+1-1028) with (N.succ (i-1028)) by lia.
rewrite N.pow_succ_r'. nia.
+ replace (i+1-1028) with 0 by lia. rewrite N.pow_0_r,N.mul_1_r. exact B.
Qed.
End QcfP.

Module Qcq3.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QatG QbgJ Qazd Qer QSW QbqH Qb6x QcfP.
Definition fixed_cost (f:mlstring) := match attempt_fixed_prices f with Some n=>n|None=>0 end.
Lemma priced_return F f ps body sh (G:list (panSem.v 64)->Prop) (P:list (panSem.v 64)->panSem.v 64->Prop) :
decl_of f ps body sh -> attempt_fixed_prices f=Some(fixed_cost f) ->
(forall (s t:state 64 F) vs v, code s=guest_table ->
locals s=FEMPTY |++ ZIP (map fst ps,vs) ->
List.map snd ps=List.map (shape_of (a:=64)) vs -> G vs ->
evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) ->
@spec_ok F f (tracked (fun vs _=>G vs) (fixed_cost f) (fun vs _ v _=>P vs v)).
Proof.
intros D C R ps' body' sh' D' s w vs kx kr M W L Sh (A & Hx & Hr) r t k E Nt K.
unfold decl_of in D;rewrite D in D';injection D' as <- <- <-.
pose proof(@attempt_fixed_sound F _ _ _ _ _ D C s r t k M E Nt K) as Le.
destruct r as [[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP (globals t)|};split;[apply world_exists|].
apply Hr;[exact Le|eapply R;[exact(proj1 M)|exact L|exact Sh|exact A|exact E]].
Qed.
Definition fast_in (vs:list(panSem.v 64)) :=exists a b,vs=[word256 a;word256 b] /\ w2n a*w2n b<2^64.
Definition fast_out (vs:list(panSem.v 64)) v :=forall a b,vs=[word256 a;word256 b] ->v=word256(n2w(w2n a*w2n b)).
Definition full_in (vs:list(panSem.v 64)) :=exists a b c d w,vs=[quad_value a b c d;word256 w].
Definition full_out (vs:list(panSem.v 64)) v :=forall a b c d w,vs=[quad_value a b c d;word256 w] ->
product_out v (four_value a b c d*w2n w).
Definition op_spec f G P:=tracked (fun vs _=>G vs) (fixed_cost f) (fun vs _ v _=>P vs v).
Local Transparent guest_table guestAst.
Lemma full_decl:decl_of (strlit "u256_mul_full") binary_args (function_body guestFn_u256_mul_full) (Comb [One;One;One;One;One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Example mul_costs:fixed_cost (strlit "u256_mul")<=100000 /\ fixed_cost (strlit "u256_mul_full")<=100000.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque guest_table guestAst.
Lemma fast_spec F:@spec_ok F (strlit "u256_mul") (op_spec (strlit "u256_mul") fast_in fast_out).
Proof.
refine(priced_return F _ _ _ _ _ _ product_lookup _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ (a&b&->&B) E x y Eq. unfold word256 in Eq. injection Eq as <- <-.
eapply small_product;[exact C| | |exact E|exact B];rewrite L;reflexivity.
Qed.
Lemma full_spec F:@spec_ok F (strlit "u256_mul_full") (op_spec (strlit "u256_mul_full") full_in full_out).
Proof.
refine(priced_return F _ _ _ _ _ _ full_decl _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ _ E a b c d w ->. eapply full_return;[exact C| | |exact E];rewrite L;reflexivity.
Qed.
End Qcq3.

Module Qc3X.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QatG QbgJ Qazd Qer QSW QbqH Qb6x QcfP Qcq3 Qb6y Qjg.
Definition small_quotient (vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=
forall a b c d x, vs=[quad_value a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->
exists e f g h,v=quad_value e f g h /\ four_value e f g h=four_value a b c d/w2n x.
Definition div_op:=tracked (fun _ _=>True) quotient_work_price small_quotient.
Definition trap_op:=op_spec (strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[
(strlit "u256_from_word",from_op);
(strlit "u256_is_zero",zero_op);
(strlit "u256_mul",op_spec (strlit "u256_mul") fast_in fast_out);
(strlit "u256_mul_full",op_spec (strlit "u256_mul_full") full_in full_out);
(strlit "u256_div",div_op);
(strlit "u256_add",cost_only 100000);
(strlit "trap_with",trap_op)].
Local Transparent guest_table guestAst.
Lemma add_decl:decl_of (strlit "u256_add") binary_args (function_body guestFn_u256_add) (Comb [One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Lemma taylor_ops_ok F:@spec_ok F (strlit "u256_div") div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply zero_spec|].
apply specs_cons;[apply fast_spec|].
apply specs_cons;[apply full_spec|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply (fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ trap_lookup _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(trap_excludes_return _ _ _ E).
Qed.
Example trap_price:fixed_cost (strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
End Qc3X.

Module QdHi.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QatG QbgJ Qazd Qer QSW QbqH Qb6x QcfP Qcq3 Qb6y Qc3X.
Definition blob_inputs (vs:list(panSem.v 64)) (_:world) :=exists n, vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 6000000000000000 (fun _ _ _ _=>True).
Local Transparent guest_table guestAst.
Lemma exp_decl:decl_of (strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (function_body guestFn_taylor_exponential) (Comb [One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Local Opaque fixed_cost quotient_work_price.
Ltac pay_series := unfold after in *;try rewrite quotient_work_value in *;
repeat match goal with H: ?X |- _ => lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den := (n2w 11684671:word 64).
Lemma quad_limit a b c d:four_value a b c d<2^256.
Proof.
pose proof(below_wrap a);pose proof(below_wrap b);pose proof(below_wrap c);pose proof(below_wrap d).
unfold four_value,wrap in *;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->
0<i*11684671 /\ i*11684671<2^34 /\ w2n (n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den) with 11684671;lia.
Qed.
Definition series (n:word 64) (l:env) (_:world) (k:N):Prop:=
exists i out a b c d z,
l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord (n2w i));(strlit "out",out);
(strlit "acc",quad_value a b c d);(strlit "num",word256 n);(strlit "den",word256 den);
(strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\
(z=n2w 0 <-> four_value a b c d<>0) /\
taylor_window (w2n n) 11684671 i (four_value a b c d) /\ k+4500000000000*(1284-i)<=5900000000000000.
Ltac from_eq:=match goal with H:from_post [Val (Word ?x)] _ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with |- _ /\ _=>split end].
Lemma blob_spec F:@spec_ok F (strlit "u256_div") div_op ->@spec_ok F (strlit "taylor_exponential") blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _ (taylor_ops_ok F D) exp_decl eq_refl).
intros vs w kx kr Sh ((n&->)&Hx&Hr);destruct n as [[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as [MC FC].
unfold guestFn_taylor_exponential,taylor_ops,from_op,zero_op,op_spec,trap_op,div_op,op_spec;open_step;twalk;try(apply Hx;pay_series).
{ exists (n2w 1),den;split;reflexivity. }
match goal with H:fast_out _ ?v |- _=>specialize(H (n2w 1) den eq_refl);subst v end.
match goal with H:zero_post _ _ ?v _ |- _=>destruct (H den (n2w 0) (n2w 0) (n2w 0) eq_refl) as (z&->&Nz) end.
apply(open_loop (series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply taylor_initial;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k (i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W) as Lo. pose proof(proj1(proj2 W)) as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;rewrite ?quotient_work_value in *;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:four_value a b c d<>0).
{ apply Nz;cbn [word_cmp] in G;destruct(bool_decide _) eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(taylor_active _ _ _ _ W A)) as Step.
match goal with H:full_out _ ?p |- _=>destruct (H a b c d n eq_refl) as (aa&bb&cc&dd&ee&ff&gg&hh&->&P) end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or [ee;ff;gg;hh]=Some (word_or ee (word_or ff (word_or gg (word_or hh (n2w 0)))))) by reflexivity.
change (wordLang.word_op Or [ee;ff;gg;hh]) with (Some (word_or ee (word_or ff (word_or gg (word_or hh (n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists (n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step) as (_&L&V). rewrite V. clear -L. exact (N.lt_trans _ (2^34) (2^64) L eq_refl). }
assert(High:four_value ee ff gg hh=0).
{ apply or_quad_zero. cbn [word_cmp] in H4. destruct(bool_decide _) eqn:E.
- apply bool_decide_spec in E;exact E.
- apply (f_equal w2n) in H4;discriminate. }
destruct(limb_factor i Lo Step) as (Pos&Lim&V).
match goal with H:fast_out _ ?x |- _=>specialize(H (n2w i) den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w (i*11684671):word 64)=i*11684671) by(clear -Lim;apply small_word;unfold wrap;lia).
match goal with H:small_quotient _ _ ?q _ |- _=>
destruct(H aa bb cc dd (n2w(i*11684671)) eq_refl ltac:(rewrite Di;exact Pos) ltac:(rewrite Di;exact Lim)) as (j&l&m&o&->&Q) end.
match goal with H:zero_post _ _ ?x _ |- _=>destruct(H j l m o eq_refl) as (nz&->&Z) end.
exists (i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply taylor_advance;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B3:k3<=_,B4:k4<=_,B5:k5<=_ |- _=>clear -Pay H H1 H5 MC FC Step B3 B4 B5 end.
unfold after in *;rewrite quotient_work_value in *;lia.
Qed.
Theorem blob_price F:@spec_ok F (strlit "u256_div") div_op ->
@fine_budget F statement_steps (function_body guestFn_calculate_blob_gas_price) 6000000000000100.
Proof.
intros D.
refine(goes_budget F [(strlit "taylor_exponential",blob_op)] 10 _ [strlit "excess_blob_gas"] _ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as [|x [|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn [function_body body];twalk;unfold after in *;try lia.
exists x;reflexivity.
Qed.
End QdHi.

Module QdHj.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QatG QbqH Qa1k Qcq2 QdHh Qazd Qer QSW Qc3X QdHi.
Definition needed_two F:=forall a d, a<2^256 -> 0<d -> d<2^34 -> two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F ->
@spec_ok F (strlit "u256_div") (tracked (lt_args a b c d x) quotient_work_price small_quotient).
Proof.
intros P B Two.
apply(body_ok F [(strlit "u256_divmod",tracked (lt_args a b c d x) word_price
(result_pair (four_value a b c d/w2n x)))] 20 _ _ _ _ _
(specs_cons _ _ _ (both_value F a b c d x P B (Two _ _ (quad_limit a b c d) P B)) specs_nil) quotient_lookup eq_refl).
intros vs w kx kr Sh (E&Hx&Hr);unfold lt_args in E;subst vs;clear Sh.
unfold guestFn_u256_div,binary_args;cbn [function_body body];together;try(apply Hx;unfold after,quotient_work_price in *;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _ |- _=>destruct Y as (aa&bb&cc&dd&r&s&t&u&->&A) end.
cbv beta iota;together;try(apply Hx;unfold after,quotient_work_price in *;lia).
apply Hr;[unfold after,quotient_work_price in *;lia|].
intros i j k' l y Y _ _;unfold quad_value,word256 in Y;injection Y as <- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F (strlit "u256_div") div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh (_&Hx&Hr).
destruct(classical_dec (exists a b c d x,vs=[quad_value a b c d;word256 x] /\ 0<w2n x /\ w2n x<2^34))
as [(a&b&c&d&x&E&P&B)|Neg].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh (conj E (conj Hx Hr))).
- apply (cost_only_ok F _ _ _ _ _ quotient_lookup (quotient_work F) ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
intros a b c d x E P B;exfalso;apply Neg;exists a,b,c,d,x;auto.
Qed.
Theorem blob_from_two F:needed_two F ->
@fine_budget F statement_steps (function_body guestFn_calculate_blob_gas_price) 6000000000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End QdHj.

Module Qb6z.
Import Base Classical.
Import QaHJ QayR.
Open Scope N_scope.

Lemma scaled_div a b s : s<>0 -> b<>0 -> a*s/(b*s)=a/b.
Proof. intros. apply N.Div0.div_mul_cancel_r;assumption. Qed.

Lemma limb_normal a i s :
s<=32 -> limb (a*2^s) (i+1) =
(limb a (i+1)*2^s+limb a i/2^(32-s)) mod radix32.
Proof.
intros S.
assert (B:radix32=2^(32-s)*2^s).
{ rewrite <-N.pow_add_r. replace (32-s+s) with 32 by lia. reflexivity. }
unfold limb. rewrite N.pow_add_r,N.pow_1_r.
replace (a*2^s/(radix32^i*radix32)) with (a/radix32^i/2^(32-s)).
2:{ rewrite N.Div0.div_div. rewrite B at 3. rewrite N.mul_assoc.
symmetry. apply scaled_div;[apply N.pow_nonzero;lia|apply N.neq_mul_0;split;apply N.pow_nonzero;discriminate]. }
rewrite <-N.Div0.div_div.
set (x:=a/radix32^i).
replace (x/2^(32-s)) with (x mod radix32/2^(32-s)+x/radix32*2^s).
2:{ pose proof (N.div_mod x radix32 ltac:(discriminate)) as E.
rewrite B in E at 1.
replace (2^(32-s)*2^s*(x/radix32)+x mod radix32)
with (x mod radix32+x/radix32*2^s*2^(32-s)) in E by ring.
rewrite E at 3. rewrite N.div_add by (apply N.pow_nonzero;lia). reflexivity. }
rewrite N.add_comm. rewrite <-N.Div0.add_mod_idemp_l.
rewrite <- (N.Div0.add_mod_idemp_l (x/radix32 mod radix32*2^s)). rewrite N.Div0.mul_mod_idemp_l. reflexivity.
Qed.
Lemma limb_normal_low a s :
limb (a*2^s) 0=(limb a 0*2^s) mod radix32.
Proof. unfold limb. rewrite N.pow_0_r,!N.div_1_r,N.Div0.mul_mod_idemp_l. reflexivity. Qed.

Lemma normalize_pair a i s : s<=32 ->
N.land (N.lor (limb a (i+1)*2^s) (limb a i/2^(32-s))) (N.ones 32) = limb (a*2^s) (i+1).
Proof.
intros S. rewrite limb_normal by exact S. rewrite N.land_ones,N.lor_comm,pack_lanes.
- rewrite N.add_comm. reflexivity.
- apply N.Div0.div_lt_upper_bound.
rewrite <-N.pow_add_r. replace (32-s+s) with 32 by lia. apply limb_small.
Qed.
End Qb6z.

Module Qa2z.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS.
 


Definition shift_case (n s:N) : Prop := n<4 /\ 2^31<=n*2^s /\ n*2^s<2^32.
Theorem shift_value F (n:N) (L:0<n) (U:n<=3) :
@spec_ok F (strlit "nlz32") (tracked (fun vs _=>vs=[ValWord(n2w n)]) 200
(fun _ w v w'=>w'=w /\ exists s,v=ValWord(n2w s) /\ shift_case n s /\ 30<=s /\ s<=31)).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh (->&Hx&Hr). clear Sh.
assert (n=1 \/ n=2 \/ n=3) by lia.
destruct H as [-> | [-> | ->]];unfold guestFn_nlz32;open_step.
all: repeat first [solve [apply Hx;unfold after in *;lia] |
solve [match goal with X: _ <> n2w 0 |- _ => exfalso;apply X;vm_compute;reflexivity end] |
solve [match goal with X: _ = n2w 0 |- _ => vm_compute in X;discriminate X end] |
progress intros | progress values |
match goal with |- match wordLang.word_sh ?o ?a ?k with _=>_ end =>
let s:=eval vm_compute in (wordLang.word_sh o a k) in
change (wordLang.word_sh o a k) with s;cbv iota end |
open_step | match goal with |- _ /\ _=>split end].
all: apply Hr;[unfold after;lia|split;[reflexivity|]].
all: first [exists 31;split;[vm_compute;reflexivity|unfold shift_case;repeat split;vm_compute;congruence] |
exists 30;split;[vm_compute;reflexivity|unfold shift_case;repeat split;vm_compute;congruence]].
Qed.
End Qa2z.

Module QaSq.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaHJ Qb6z.
Definition masked (x:word 64):=word_and x (word_and (n2w 4294967295) (word_1comp(n2w 0))).
Lemma shift_left_digit (x:word 64) s:w2n x<radix32 ->s<=32 ->
w2n(word_lsl x s)=w2n x*2^s.
Proof.
intros X S;rewrite <- (n2w_w2n x) at 1;rewrite word_lsl_n2w.
change (dimindex 64-1) with 63;destruct(N.ltb_spec 63 s);[lia|].
apply small_word. assert(2^s<=radix32) by(apply N.pow_le_mono_r;lia).
unfold radix32,wrap in *;nia.
Qed.
Lemma shift_right_digit (x:word 64) s:w2n(word_lsr x s)=w2n x/2^s.
Proof.
rewrite word_lsr_n2w_div;apply small_word;pose proof(below_wrap x).
eapply N.le_lt_trans;[|exact H];apply N.div_le_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(N.pow_nonzero 2 s ltac:(discriminate));nia.
Qed.
Lemma normalized_word a i s (x y:word 64):
w2n x=limb a (i+1) ->w2n y=limb a i ->s<=32 ->
w2n(masked (word_or (word_lsl x s) (word_or (word_lsr y (32-s)) (n2w 0))))=limb (a*2^s) (i+1).
Proof.
intros X Y S;unfold masked;rewrite low_part,<-normalize_pair by exact S.
unfold word_or;change(w2n(n2w 0:word 64)) with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite small_word by(apply(or_fits _ _ 64 eq_refl);[exact(below_wrap _)|exact(below_wrap _)]).
rewrite shift_left_digit,shift_right_digit,X,Y,N.land_ones;[reflexivity|rewrite X;apply limb_small|exact S].
Qed.
Lemma normalized_low a s (x:word 64):
w2n x=limb a 0 ->s<=32 ->w2n(masked (word_lsl x s))=limb (a*2^s) 0.
Proof.
intros X S;unfold masked;rewrite low_part,limb_normal_low,shift_left_digit,X;
[reflexivity|rewrite X;apply limb_small|exact S].
Qed.
Lemma normalized_top a m s (x:word 64):
0<m ->a<radix32^m ->w2n x=limb a (m-1) ->s<=32 ->
w2n(word_lsr x (32-s))=limb (a*2^s) m.
Proof.
intros M A X S.
assert(Z:limb a m=0) by(unfold limb;rewrite N.div_small by exact A;reflexivity).
pose proof(limb_normal a (m-1) s S) as E. replace (m-1+1) with m in E by lia.
rewrite E,Z,N.mul_0_l,N.add_0_l,shift_right_digit,X,N.mod_small;[reflexivity|].
apply N.div_lt_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(limb_small a (m-1));pose proof(N.pow_nonzero 2 (32-s) ltac:(discriminate));nia.
Qed.
Import Qa2z.
Lemma normalized_divisor d s: d<2^34 -> shift_case (limb d 1) s ->s<=31 ->
d*2^s<radix32^2 /\ 2^31<=limb (d*2^s) 1.
Proof.
intros B (_&L&U) S.
assert(H:limb d 1=d/radix32).
{ unfold limb;rewrite N.pow_1_r,N.mod_small;[reflexivity|apply N.div_lt_upper_bound;[discriminate|unfold radix32;lia]]. }
assert(R:d mod radix32<radix32) by(apply N.mod_lt;discriminate).
assert(E:d=radix32*limb d 1+d mod radix32) by(rewrite H;apply N.div_mod;discriminate).
assert(A:d*2^s<radix32^2).
{ destruct(N.eq_dec s 31) as [->|Ne].
- change (2^31) with 2147483648 in *;unfold radix32 in *;lia.
- assert(K:2^s<=2^30) by(apply N.pow_le_mono_r;lia).
apply N.le_lt_trans with (m:=d*2^30);[apply N.mul_le_mono_l;exact K|unfold radix32;lia]. }
split;[exact A|].
unfold limb;rewrite N.pow_1_r,N.mod_small.
- apply N.div_le_lower_bound;[discriminate|].
apply N.le_trans with (m:=radix32*(limb d 1*2^s));[apply N.mul_le_mono_l;exact L|].
rewrite N.mul_assoc;apply N.mul_le_mono_r;lia.
- apply N.div_lt_upper_bound;[discriminate|exact A].
Qed.
End QaSq.

Module Qb6A.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QaHJ QbTs QbqG QaSq QayR Qc3T.
Lemma digit_product (x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n (x*y)%w=w2n x*w2n y.
Proof.
intros X Y;rewrite <-(n2w_w2n x) at 1;rewrite <-(n2w_w2n y) at 1;rewrite word_mul_n2w.
apply small_word;unfold radix32,wrap in *;nia.
Qed.
Definition joined (x y:word 64):=word_or (word_lsl x 32) (word_or y (n2w 0)).
Lemma digit_join (x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n(joined x y)=w2n x*radix32+w2n y.
Proof.
intros X Y. unfold joined,word_or. change (w2n(n2w 0:word 64)) with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite shift_left_digit by (try assumption;lia).
rewrite N.lor_comm,pack_lanes by exact Y.
rewrite small_word by(unfold radix32,wrap in *;nia);unfold radix32;lia.
Qed.
Definition trial_word hi (x t v q r:word 64):=
trial radix32 hi (w2n x) (w2n t) (w2n v) (w2n q) (w2n r).
Lemma capped_trial (x y z t v:word 64):
w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n t<radix32 ->w2n v<radix32 ->
w2n z*radix32+w2n y<radix32*w2n t+w2n v ->w2n t<=w2n z ->
trial_word (w2n z*radix32+w2n y) x t v (n2w 4294967295) (joined z y-n2w 4294967295*t)%w.
Proof.
intros X Y Z T V H G. unfold trial_word.
assert(P:w2n(n2w 4294967295:word 64)=radix32-1) by reflexivity.
assert(L:w2n(n2w 4294967295:word 64)<radix32) by reflexivity.
rewrite sub_value,digit_join,digit_product,P;try assumption.
- apply trial_max;unfold radix32 in *;lia.
- rewrite digit_product,digit_join,P by assumption;unfold radix32 in *;lia.
Qed.
Lemma step_borrow (x k q v:word 64):
w2n x<radix32 -> w2n k<=w2n q ->w2n q<radix32 ->w2n v<radix32 ->
let p:=(q*v)%w in let t:=(x-k-masked p)%w in
let next:=(word_lsr p 32-word_asr t 32)%w in
borrow radix32 (w2n x) (w2n q*w2n v) (w2n k) (w2n(masked t)) (w2n next) /\ w2n next<=w2n q.
Proof.
intros X K Q V p t next;unfold masked at 1;rewrite low_part,<-digit_product by assumption.
apply (borrow_digit x k p (masked p) (w2n q));try assumption.
- unfold p;rewrite digit_product by assumption;apply N.mul_le_mono_l;unfold radix32 in *;lia.
- apply low_part.
Qed.
Lemma trial_decrease hi x t v q r:
w2n x<radix32 ->w2n t<radix32 ->w2n v<radix32 ->
trial_word hi x t v q r ->w2n r<radix32 ->
w2n(joined r x)<w2n(q*v)%w ->
trial_word hi x t v (q-n2w 1)%w (r+t)%w /\ w2n(q-n2w 1)%w=w2n q-1.
Proof.
intros X T V H R C. pose proof(proj1(proj2 H)) as Q.
rewrite digit_join,digit_product in C by assumption.
destruct(trial_step _ _ _ _ _ _ _ T R C H) as (P&Step).
assert(E:w2n(q-n2w 1)%w=w2n q-1) by(rewrite sub_value;change(w2n(n2w 1:word 64)) with 1;lia).
split;[unfold trial_word;rewrite E,sum_value;[exact Step|unfold radix32,wrap in *;lia]|exact E].
Qed.
Definition exact_trial hi (x t v q:word 64):=
let y:=hi*radix32+w2n x in let d:=w2n t*radix32+w2n v in
division_prefix y d 1 (w2n q) (y-w2n q*d).
Lemma trial_end hi x t v q r:
w2n x<radix32 ->w2n v<radix32 ->
trial_word hi x t v q r ->
(radix32<=w2n r \/ (w2n r<radix32 /\ w2n(q*v)%w<=w2n(joined r x))) ->
exact_trial hi x t v q.
Proof.
intros X V H C;apply (trial_correct _ _ _ _ _ _ _ V H).
destruct C as [C|(R&C)];[left;exact C|right].
rewrite digit_join,digit_product in C by (try assumption;exact(proj1(proj2 H)));exact C.
Qed.
End Qb6A.

Module Qa3K.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaHJ QaM0.
Lemma extend_down p w a i m x:i<m -> m<=17 ->
digits_at w p a (i+1) m ->w2n x=limb a i ->
digits_at (stored w (cell p i) x) p a i m.
Proof.
intros L H A X j J K;unfold cell;rewrite digit_stored by lia.
destruct (N.eqb_spec i j) as [->|];[exact X|apply A;lia].
Qed.
Definition staged base w a d s i:=cleared base w a d 16 /\
digits_at w (area base 144) (d*2^s) i 2.
Lemma stage_divisor base w a d s i x:i<2 ->staged base w a d s (i+1) ->
w2n x=limb (d*2^s) i ->
staged base (stored w (cell (area base 144) i) x) a d s i.
Proof.
intros I (((G&U&V)&Q)&T) X;split;[|apply extend_down;auto;lia].
split;[split;[exact G|split]|];intros j L B;rewrite store_other by (apply cells_distinct;lia);auto.
Qed.
Definition normalized_area base w a d s m i:=staged base w a d s 0 /\
digits_at w (area base 0) (a*2^s) i (m+1).
Lemma stage_dividend base w a d s m i x:i<=m ->m<=8 ->normalized_area base w a d s m (i+1) ->
w2n x=limb (a*2^s) i ->
normalized_area base (stored w (cell (area base 0) i) x) a d s m i.
Proof.
intros I M ((((G&U&V)&Q)&T)&A) X;split;[|apply extend_down;auto;lia].
split;[split;[split;[exact G|split]|]|];intros j L B;rewrite store_other by (apply cells_distinct;lia);auto.
Qed.
Lemma no_store_offset (p:word 64):cell p 0=p.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma stage_first base w a d s m x:m<=8 ->staged base w a d s 0 ->
w2n x=limb (a*2^s) m ->
normalized_area base (stored w (cell (area base 0) m) x) a d s m m.
Proof.
intros M A X;apply stage_dividend;try assumption;[lia|split;[exact A|intros j J K;lia]].
Qed.
End Qa3K.

Module QaVa.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QaHJ QaM0 Qa1k Qa2z QaV9 QaSq Qa3K.
Definition shift_contract (n:N):spec:=tracked (fun vs _=>vs=[ValWord(n2w n)]) 200
(fun _ w v w'=>w'=w /\ exists s,v=ValWord(n2w s) /\ shift_case n s /\ 30<=s /\ s<=31).
Definition double_ops d:specs:=[(strlit "nlz32",shift_contract (limb d 1));(strlit "div64by32",tracked divide_inputs 4000 divide_result)].
Lemma double_ok F d:1<=limb d 1<=3 ->@specs_ok F (double_ops d).
Proof. intro P;apply specs_cons;[apply shift_value;lia|apply specs_cons;[apply divide_value|apply specs_nil]]. Qed.
Lemma right_op (x y:word 64) s: s<=32 ->
wordLang.word_sh ast.Lsr x (w2n (n2w 32-n2w s:word 64)%w)=Some y ->
y=word_lsr x (32-s).
Proof.
intros S E. rewrite sub_value in E by(rewrite !small_word by(unfold wrap;lia);lia).
rewrite !small_word in E by(unfold wrap;lia).
unfold wordLang.word_sh in E;replace(dimindex 64 <=? 32-s) with false in E by(symmetry;apply N.leb_gt;change (32-s<64);lia).
rewrite Bool.andb_false_r in E;apply (f_equal (fun o=>match o with Some z=>z|None=>y end)) in E;symmetry;exact E.
Qed.
Lemma no_more i: i<wrap ->(if word_cmp Lower (n2w 0:word 64) (n2w i) then n2w 1 else n2w 0:word 64)=n2w 0 ->i=0.
Proof.
intros L G;apply word_test_not in G;cbn [word_cmp] in G;rewrite lower_iff in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap in *;lia);lia.
Qed.
Ltac norm_shifts:=repeat match goal with
| H:wordLang.word_sh ast.Lsl _ (w2n(n2w ?s))=Some ?z |- _=>rewrite small_word in H by(unfold wrap;lia);apply left_shift in H;[subst z|lia]
| H:wordLang.word_sh ast.Lsr _ _=Some ?z |- _=>apply right_op in H;[subst z|lia]
end.
Lemma norm_step a i s (x y:word 64):0<i -> w2n x=limb a i ->w2n y=limb a (i-1) ->s<=32 ->
w2n(masked (word_or (word_lsl x s) (word_or (word_lsr y (32-s)) (n2w 0))))=limb (a*2^s) i.
Proof. intros I X Y S;pose proof(normalized_word a (i-1) s x y);replace(i-1+1) with i in H by lia;auto. Qed.
Definition norm_walk E top n (Inv:world->N->Prop) (l:env) (w:world) k:=
exists i,i<=n /\ l=upd (strlit "i") (ValWord (n2w i)) E /\ k+100*i<=top /\ Inv w (i+1).
Definition div_pair_code : panLang.prog 64 * panLang.prog 64 :=
ltac:(let p:=eval cbv [function_body body guestFn_divmnu] in (function_body guestFn_divmnu) in
match p with context[Seq (While ?g (Seq ?a (Dec (strlit "ujn") ?sh ?x ?r))) ?t]=>
exact (While g (Seq a (Dec (strlit "ujn") sh x r)),t) end).
Definition pair_env base m s j i top low:env:=
[(strlit "vsec",ValWord low);(strlit "vtop",ValWord top);
(strlit "s",ValWord(n2w s));(strlit "vn",ValWord(area base 144));(strlit "un",ValWord(area base 0));
(strlit "j",ValWord(n2w j));(strlit "i",ValWord i);
(strlit "q",ValWord(area base 216));(strlit "r",ValWord(area base 352));(strlit "u",ValWord(area base 424));
(strlit "m",ValWord(n2w m));(strlit "v",ValWord(area base 560));(strlit "n",ValWord(n2w 2))].
Definition pair_ready base a d m s w:=
2<=m /\ m<=8 /\ a<radix32^m /\ 0<d /\ d<2^34 /\ shift_case (limb d 1) s /\ 30<=s /\ s<=31 /\ normalized_area base w a d s m 0.
Definition pair_loop a d:=forall base m s w k (kx:N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w -> k<=6000 ->
(forall x,x<=long_price ->kx x) ->
(forall v u x,x<=long_price ->wg u=wg w ->digits_at u (area base 216) (a/d) 0 8 ->kr v u x) ->
goes (double_ops d) 38 (fst div_pair_code)
(pair_env base m s (m-2+1) (n2w 0) (digit_at w (area base 144) 1) (digit_at w (area base 144) 0)) w k kx
(fun _ _=>kx)
(fun l u x=>kept (double_ops d) 38 (snd div_pair_code) l u x kx (fun _ _=>kx) (fun _ _=>kx) kr) kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1 (limb d 1)) as [L|L];[destruct(N.le_gt_cases (limb d 1) 3) as [H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape ((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F (double_ops d) 40 _ _ _ _ _ (double_ok F d (conj L H)) long_decl eq_refl).
intros vs w kx kr Sh ((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as ((G&U&V)&Q).
unfold guestFn_divmnu,double_ops,shift_contract,div_call;cbn [function_body body].
one_step;do 2 (one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;fin Hx.
{ change ([ValWord(digit_at w (area base 560) 1)]=[ValWord(n2w(limb d 1))]).
rewrite <-(V 1 ltac:(lia) eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as <-;injection H1 as <-.
match goal with Y:_=w /\ exists s,_ |- _=>destruct Y as (->&s&Eq&SC&SL&SU);injection Eq as -> end.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (norm_walk l 3000 1 (fun z i=>wg z=wg w /\ staged base z a d s i))) end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,dividend_area;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1) with i by lia. apply stage_divisor;[lia|exact Inv|].
destruct Inv as (((_&_&V0)&_)&_).
apply norm_step;[lia|apply V0;lia|apply V0;lia|lia]. }
apply no_more in G;[subst i|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (norm_walk l 5000 (m-1) (fun z i=>wg z=wg w /\ normalized_area base z a d s m i))) end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1) with m by lia.
match goal with |- normalized_area _ (stored ?v _ _) _ _ _ _ _=>assert(Y:staged base v a d s 0) end.
{
pose proof (stage_divisor base u a d s 0 (masked (word_lsl (word_at u (area base 560)) s)) eq_refl Inv) as Z.
rewrite no_store_offset in Z. apply Z. apply normalized_low;[|lia].
destruct Inv as (((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia) eq_refl);unfold digit_at in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in V0;exact V0. }
apply stage_first;[exact M|exact Y|].
apply normalized_top;[lia|exact A|destruct Y as (((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1) with j by lia. apply stage_dividend;[lia|exact M|exact Inv'|].
destruct Inv' as ((((_&UU&_)&_)&_)&_).
apply norm_step;[lia|apply UU;lia|apply UU;lia|lia]. }
apply no_more in G;[subst j|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
rewrite (span_word m 2) by lia.
match goal with |- goes _ _ _ _ ?state ?cost _ _ _ _=>refine (Core base m s state cost kx kr _ _ Hx _) end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(stage_dividend base u' a d s m 0 (masked(word_lsl (word_at u' (area base 424)) s)) ltac:(lia) M Inv') as Z.
rewrite no_store_offset in Z. apply Z;apply normalized_low;[|lia].
destruct Inv' as ((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia) eq_refl);unfold digit_at in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+ rewrite Keep;exact Gu'.
+ exists (area base 216);eexists;split;[reflexivity|exact Ans].
Qed.
End QaVa.

Module QbNU.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaHJ QaM0 QcHp QbqG QaVa Qb6z QaSq.
Definition value_at w p j:=w2n(digit_at w p j).
Definition pair_at w p j:=value_at w p (j+1)*radix32+value_at w p j.
Definition quotient_window base a d j (w:world):=
digits_at w (area base 144) d 0 2 /\
digits_at w (area base 0) a 0 j /\
digits_at w (area base 216) (a/d) j 8 /\
value_at w (area base 0) j<radix32 /\ value_at w (area base 0) (j+1)<radix32 /\
exists q,division_prefix a d (radix32^j) q (pair_at w (area base 0) j).
Lemma two_digits_value d:d<radix32^2 ->d=limb d 1*radix32+limb d 0.
Proof.
intros D. pose proof(limb_decompose d 0) as E. rewrite N.pow_0_r,N.div_1_r in E.
change (0+1) with 1 in E;rewrite (limb_decompose d 1),N.div_small in E by exact D.
rewrite N.mul_0_r,N.add_0_r,N.mul_comm,N.add_comm in E;exact E.
Qed.
Lemma window_start base a d m s w:pair_ready base a d m s w ->
quotient_window base (a*2^s) (d*2^s) (m-1) w.
Proof.
intros (N&M&A&D&B&SC&SL&SU&(((_&Q)&V)&U)).
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as (_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0) in L;lia. }
assert(S:2^s<>0) by(apply N.pow_nonzero;lia).
assert(H0:a*2^s<radix32^(m-1)*(d*2^s)).
{ rewrite N.mul_assoc. apply N.mul_lt_mono_pos_r;[lia|].
apply N.lt_le_trans with (m:=radix32^m);[exact A|].
replace m with (N.succ(m-1)) at 1 by lia;rewrite N.pow_succ_r',N.mul_comm;apply N.mul_le_mono_l;exact R. }
assert(H:a*2^s/radix32^(m-1)<d*2^s) by (apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|exact H0]).
split;[exact V|]. split;[intros i I J;apply U;lia|]. split.
- intros i I J;rewrite Q by lia. unfold limb.
assert(Small:a*2^s/(d*2^s)<radix32^i).
{ apply N.div_lt_upper_bound;[nia|].
apply N.lt_le_trans with (m:=radix32^(m-1)*(d*2^s)).
- exact H0.
- rewrite (N.mul_comm (d*2^s));apply N.mul_le_mono_r;apply N.pow_le_mono_r;[discriminate|exact I]. }
rewrite N.Div0.div_0_l,N.div_small by exact Small;reflexivity.
- unfold pair_at,value_at. rewrite !U by lia.
split;[apply limb_small|split;[apply limb_small|]].
exists 0;apply division_start;[|].
all:assert(E:a*2^s/radix32^(m-1)=limb (a*2^s) (m-1+1)*radix32+limb (a*2^s) (m-1)).
all:try (rewrite (two_digits_value _ (N.lt_trans _ _ _ H (proj1(normalized_divisor d s B SC SU)))) at 1;
unfold limb;rewrite N.pow_0_r,N.div_1_r,N.pow_1_r,N.Div0.div_div,N.pow_add_r,N.pow_1_r;reflexivity).
+ rewrite <-E;exact H.
Qed.
Lemma window_step base a d j w w' q:
quotient_window base a d (j+1) w ->
digits_at w' (area base 144) d 0 2 ->
digits_at w' (area base 0) a 0 j ->
digits_at w' (area base 216) (a/d) (j+1) 8 ->
value_at w' (area base 0) j<radix32 ->
value_at w' (area base 0) (j+1)<radix32 ->
value_at w' (area base 216) j=q ->
division_prefix (pair_at w (area base 0) (j+1)*radix32+value_at w (area base 0) j)
d 1 q (pair_at w' (area base 0) j) ->
quotient_window base a d j w'.
Proof.
intros (_&U&_&_&_&p&P) V U' Q' X Y Z D.
unfold value_at in D. rewrite U in D by lia.
destruct(quotient_digit _ _ _ _ _ _ _ P D) as (Next&Val).
split;[exact V|split;[exact U'|split;[|split;[exact X|split;[exact Y|eexists;exact Next]]]]].
intros i I J. destruct (N.eq_dec i j) as [->|];[rewrite Val;exact Z|apply Q';lia].
Qed.
End QbNU.

Module QcfQ.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QaHJ Qb6A QbTs QbqG QaSq.
Definition difference (x k q v:word 64):=(x-k-masked(q*v)%w)%w.
Definition take_digit x k q v:=masked(difference x k q v).
Definition next_borrow (x k q v:word 64):=
(word_lsr (q*v)%w 32-word_asr (difference x k q v) 32)%w.
Lemma two_subtract (x y z u v q:word 64):
w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->
w2n u<radix32 ->w2n v<radix32 ->w2n q<radix32 ->
exact_trial (w2n z*radix32+w2n y) x v u q ->
let a:=take_digit x (n2w 0) q u in
let k:=next_borrow x (n2w 0) q u in
let c:=take_digit y k q v in
let h:=next_borrow y k q v in
(z-h)%w=n2w 0 /\ w2n a<radix32 /\ w2n c<radix32 /\
division_prefix ((w2n z*radix32+w2n y)*radix32+w2n x) (w2n v*radix32+w2n u) 1
(w2n q) (w2n c*radix32+w2n a).
Proof.
intros X Y Z U V Q D a k c h.
destruct(step_borrow x (n2w 0) q u X (N.le_0_l _) Q U) as [A K].
destruct(step_borrow y k q v Y K Q V) as [C H].
destruct(subtract_pair radix32 _ _ _ _ _ _ _ _ _ _ eq_refl Z U V A C D) as [E R].
split;[|split;[exact(proj1 A)|split;[exact(proj1 C)|exact R]]].
change(w2n z=w2n h) in E. apply word_eq_w2n in E. rewrite E. word_ring.
Qed.
End QcfQ.

Module QdHk.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QaHJ QaM0 QaVa QbNU Qb6z.
Definition finish_state name E q (w0:world) x m0 n top (l:env) (w:world) k:=
exists i,m0<=i /\ i<=n /\ l=upd name (ValWord (n2w i)) E /\ k+100*(n-i)<=top /\
wg w=wg w0 /\ digits_at w q x 0 8.
Lemma finish_division base a d m s w k (kx:N->Prop) (kr:panSem.v 64->world->N->Prop) i t v:
2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->
digits_at w (area base 216) (a*2^s/(d*2^s)) 0 8 ->
k<=17*round_price+8000 ->
(forall x,x<=long_price ->kx x) ->
(forall r u x,x<=long_price ->wg u=wg w ->digits_at u (area base 216) (a/d) 0 8 ->kr r u x) ->
kept (double_ops d) 38 (snd div_pair_code) (pair_env base m s 0 i t v) w k kx
(fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite scaled_div in Q by (try apply N.pow_nonzero;lia).
unfold double_ops,pair_env,div_pair_code;cbn [snd]. lwalk;fin Hx.
rewrite span_word by lia.
match goal with |-goes _ _ (While _ _) ?e _ _ _ _ _ _=>
apply(open_loop (finish_state (strlit "j") e (area base 216) w (a/d) (m-1) m (17*round_price+9000))) end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite digit_stored by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with (m:=radix32^m);[exact A|].
apply N.le_trans with (m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;fin Hx.
match goal with |-goes _ _ (While _ _) ?e _ _ _ _ _ _=>
apply(open_loop (finish_state (strlit "i") e (area base 216) w (a/d) 0 2 (17*round_price+11000))) end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite (store_other u' (area base 352) j' _ (area base 216) z) by (apply cells_distinct;lia). apply Qw';lia. }
clear G;lwalk;fin Hx;apply Hr;[unfold long_price,after;lia|exact Gw'|exact Qw'].
Qed.
End QdHk.

Module QcHq.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QaHJ QaM0 Qa1k QaVa QbNU Qb6z QaSq QdHk.
Definition round_body:=match fst div_pair_code with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0 (l:env) (w:world) k:=
exists j i, j<m /\ wg w=wg w0 /\
l=pair_env base m s j i (digit_at w (area base 144) 1) (digit_at w (area base 144) 0) /\
quotient_window base (a*2^s) (d*2^s) j w /\ k+round_price*j<=17*round_price+7900.
Definition one_pair a d:=forall base m s w0 j i w k (kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->
quotient_window base (a*2^s) (d*2^s) j w ->
k+round_price*j<=17*round_price+7900 ->
(forall x,x<=long_price ->kx x) ->
kept (double_ops d) 37 round_body
(pair_env base m s j i (digit_at w (area base 144) 1) (digit_at w (area base 144) 0))
w (after k 4) kx kb (rounds base a d m s w0) kr.
Lemma all_pairs a d:one_pair a d ->pair_loop a d.
Proof.
intros Step base m s w k kx kr Ready K Hx Hr.
pose proof Ready as (N&M&A&D&B&SC&SL&SU&_).
unfold div_pair_code;cbn [fst snd].
apply(open_loop (rounds base a d m s w)).
{ exists (m-2+1),(n2w 0);split;[lia|split;[reflexivity|split;[reflexivity|split]]].
- replace(m-2+1) with (m-1) by lia;exact(window_start _ _ _ _ _ _ Ready).
- unfold round_price;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx (after k' 4));fin Hx|unfold pair_env;reduce;split;intro G].
- apply more_left in G;[|unfold wrap;lia].
apply (Step base m s w j i u k' kx);assumption.
- apply no_more in G;[subst j|unfold wrap;lia].
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as (_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0) in L;lia. }
destruct Win as (_&_&Q&_).
refine (finish_division base a d m s u (after k' 4) kx kr i (digit_at u (area base 144) 1) (digit_at u (area base 144) 0) N M D A R Q _ Hx _).
+ unfold after;lia.
+ intros r z t Le Keep Ans;apply Hr;[exact Le|rewrite Keep;exact Gu|exact Ans].
Qed.
Theorem two_from_round F a d:one_pair a d ->two_case F a d.
Proof. intro S;apply two_digits,all_pairs;exact S. Qed.
End QcHq.

Module Qcq4.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaHJ Qb6A QbTs QbqG QaSq QaM0 QbNU QcfQ.
Definition put_cell w p i x:=stored w (cell p i) x.
Definition write_pair base w j a c q:=
let un:=area base 0 in let qp:=area base 216 in
put_cell (put_cell (put_cell (put_cell w un j a) un (j+1) c) qp j q) un (j+2) (n2w 0).
Lemma put_read w p i j c:i<=16 ->j<=16 ->
digit_at (put_cell w p i c) p j=if i=?j then c else digit_at w p j.
Proof. exact(digit_stored w p i j c). Qed.
Lemma put_outside w base x y i j c:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->
digit_at (put_cell w (area base x) i c) (area base y) j=digit_at w (area base y) j.
Proof. intros;apply store_other;apply cells_distinct;assumption. Qed.
Lemma write_window base a d j w (lo hi q:word 64):
j<8 ->quotient_window base a d (j+1) w ->
w2n lo<radix32 ->w2n hi<radix32 ->
division_prefix (pair_at w (area base 0) (j+1)*radix32+value_at w (area base 0) j) d 1 (w2n q) (w2n hi*radix32+w2n lo) ->
quotient_window base a d j (write_pair base w j lo hi q).
Proof.
intros J Win L H D.
assert(E:forall i k,i<>k -> (i=?k)=false) by(intros;apply N.eqb_neq;assumption).
pose proof Win as (V&U&Q&_).
assert(A:value_at (write_pair base w j lo hi q) (area base 0) j=w2n lo).
{ unfold write_pair,value_at. rewrite put_read by lia.
rewrite E,put_outside by lia.
rewrite !put_read by lia. rewrite E,N.eqb_refl by lia;reflexivity. }
assert(C:value_at (write_pair base w j lo hi q) (area base 0) (j+1)=w2n hi).
{ unfold write_pair,value_at. rewrite put_read by lia.
rewrite E,put_outside by lia.
rewrite put_read,N.eqb_refl by lia;reflexivity. }
apply(window_step _ _ _ _ _ _ (w2n q) Win).
- intros i I Y;unfold write_pair;rewrite !put_outside by lia;apply V;lia.
- intros i I Y;unfold write_pair. rewrite put_read by lia.
rewrite E,put_outside by lia.
rewrite !put_read by lia. repeat rewrite E by lia. apply U;lia.
- intros i I Y;unfold write_pair;rewrite put_outside,put_read by lia.
rewrite E,!put_outside by lia;apply Q;lia.
- rewrite A;exact L.
- rewrite C;exact H.
- unfold write_pair,value_at;rewrite put_outside,put_read,N.eqb_refl by lia;reflexivity.
- unfold pair_at at 2;rewrite C,A;exact D.
Qed.
Lemma write_exact base a d j w (q:word 64):
j<8 ->d<radix32^2 ->quotient_window base a d (j+1) w ->
let un:=area base 0 in let vn:=area base 144 in
let x:=digit_at w un j in let y:=digit_at w un (j+1) in let z:=digit_at w un (j+1+1) in
let u:=digit_at w vn 0 in let v:=digit_at w vn 1 in
w2n q<radix32 ->exact_trial (pair_at w un (j+1)) x v u q ->
let a0:=take_digit x (n2w 0) q u in
let k:=next_borrow x (n2w 0) q u in
let c:=take_digit y k q v in
let h:=next_borrow y k q v in
(z-h)%w=n2w 0 /\ quotient_window base a d j (write_pair base w j a0 c q) /\
digit_at (write_pair base w j a0 c q) vn 0=u /\ digit_at (write_pair base w j a0 c q) vn 1=v.
Proof.
intros J B Win un vn x y z u v Q E a0 k c h.
pose proof Win as (V&U&_&Y&Z&_).
assert(X:w2n x<radix32) by(unfold x,un;rewrite U by lia;apply limb_small).
assert(A:w2n u=limb d 0) by(apply V;lia).
assert(C:w2n v=limb d 1) by(apply V;lia).
destruct(two_subtract x y z u v q X Y Z ltac:(rewrite A;apply limb_small) ltac:(rewrite C;apply limb_small) Q E) as (T&L&H&D).
split;[exact T|]. split.
- apply write_window;[exact J|exact Win|exact L|exact H|].
rewrite A,C,<-two_digits_value in D by exact B;exact D.
- unfold write_pair,vn;split;rewrite !put_outside by lia;reflexivity.
Qed.
End Qcq4.

Module Qc3Y.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QaHJ Qb6A QbTs QbqG QaSq QaM0 QbNU QcfQ QaVa QcHq Qcq4 QaV9.
Definition estimating E w0 hi x top low bound (l:env) (w:world) k:=
exists q r g,w=w0 /\ trial_word hi x top low q r /\
(g=false ->exact_trial hi x top low q) /\
l=upd (strlit "again") (ValWord (n2w (if g:bool then 1 else 0))) (upd (strlit "rhat") (ValWord r) (upd (strlit "qhat") (ValWord q) E)) /\
k+60*(w2n q+(if g then 1 else 0))<=bound.
Lemma ixs j:
(n2w j+n2w 2:word 64)%w=n2w (j+1+1) /\
(n2w j+n2w 2-n2w 1:word 64)%w=n2w (j+1) /\
(n2w j+n2w 2-n2w 2:word 64)%w=n2w j.
Proof.
rewrite <-!word_add_n2w. replace (n2w 2:word 64) with (n2w 1+n2w 1:word 64)%w by reflexivity.
repeat split;word_ring.
Qed.
Definition after_trial:panLang.prog 64:=
ltac:(let p:=eval cbv [round_body div_pair_code fst] in round_body in
match p with context[Dec (strlit "k") ?sh ?x ?r]=>exact(Dec (strlit "k") sh x r) end).
Definition estimated_env base m s h i w q r:env:=
[(strlit "again",ValWord(n2w 0));(strlit "rhat",ValWord r);
(strlit "qhat",ValWord q);(strlit "ujn2",ValWord(digit_at w (area base 0) h));
(strlit "ujn1",ValWord(digit_at w (area base 0) (h+1)));
(strlit "ujn",ValWord(digit_at w (area base 0) (h+1+1)))]++
pair_env base m s h i (digit_at w (area base 144) 1) (digit_at w (area base 144) 0).
Definition discard_trial l:=drop_name (strlit "ujn") (drop_name (strlit "ujn1")
(drop_name (strlit "ujn2") (drop_name (strlit "qhat")
(drop_name (strlit "rhat") (drop_name (strlit "again") l))))).
Definition after_estimate a d:=forall base m s w0 h i w k (kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop) q r cost,
pair_ready base a d m s w0 ->h+1<m ->wg w=wg w0 ->
quotient_window base (a*2^s) (d*2^s) (h+1) w ->
k+round_price*(h+1)<=17*round_price+7900 ->
(forall x,x<=long_price ->kx x) ->cost<=k+257698043000 ->w2n q<radix32 ->
exact_trial (pair_at w (area base 0) (h+1)) (digit_at w (area base 0) h)
(digit_at w (area base 144) 1) (digit_at w (area base 144) 0) q ->
kept (double_ops d) 37 after_trial (estimated_env base m s h i w q r)
w (after cost 4) kx kb (fun l=>rounds base a d m s w0 (discard_trial l)) kr.
Theorem one_exact a d:after_estimate a d -> one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as (N&M&A&D&B&SC&SL&SU&_).
destruct(normalized_divisor d s B SC SU) as (Bound&Top).
assert(Room:k+round_price<=17*round_price+7900) by(unfold round_price in *;lia).
assert(Hx':forall x,x<=k+round_price ->kx x) by(intros;apply Hx;unfold long_price,round_price in *;lia).
remember (j-1) as h. assert(j=h+1) by lia;subst j;clear Heqh.
pose proof Win as (V&U&_&Y&Z&p&R).
set(x:=digit_at w (area base 0) h).
set(y:=digit_at w (area base 0) (h+1)).
set(z:=digit_at w (area base 0) (h+1+1)).
set(t:=digit_at w (area base 144) 1).
set(v:=digit_at w (area base 144) 0).
change (w2n y<radix32) in Y. change (w2n z<radix32) in Z.
assert(X:w2n x<radix32) by(unfold x;rewrite U by lia;apply limb_small).
assert(T:w2n t<radix32) by(unfold t;rewrite V by lia;apply limb_small).
assert(VV:w2n v<radix32) by(unfold v;rewrite V by lia;apply limb_small).
assert(Hi:w2n z*radix32+w2n y<radix32*w2n t+w2n v).
{ unfold t,v;rewrite !V by lia. rewrite (N.mul_comm radix32),<-two_digits_value by exact Bound. exact(proj1 R). }
destruct(ixs h) as (Ix&Iy&Iz).
unfold round_body,div_pair_code,double_ops,pair_env;cbn [fst].
lwalk;try solve[apply Hx';unfold after,round_price;lia].
all:replace(h+1-1) with h in * by lia;rewrite ?Ix,?Iy,?Iz in *;fold x y z t v in H2 |- *.
2,3:apply word_test_not in H2;cbn [word_cmp] in H2;rewrite lower_iff in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2 (conj Y T))]. }
1:apply word_test in H2;cbn [word_cmp] in H2;rewrite lower_iff in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply left_shift in Sh;[subst w1|reflexivity].
2:match goal with H:divide_result _ _ _ _ |- _=>destruct H as (u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as <- <- <-;injection Ret as E;try rewrite E end.
all:match goal with |-goes _ _ (While _ _) ?e _ _ _ _ _ _=>apply(open_loop (estimating e w (pair_at w (area base 0) (h+1)) x t v (k+257698043000))) end.
1:{ exists (n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(capped_trial x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
change(w2n(n2w 4294967295:word 64)) with 4294967295;unfold after;lia. }
2:{ assert(QR':trial_word (pair_at w (area base 0) (h+1)) x t v q0 r0).
{ apply trial_div;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change (w2n z<w2n t) in H2;unfold radix32 in *;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(proj1(proj2 QR')) as Q;unfold radix32 in Q;unfold after;lia. }
all:intros env1 wm1 cost1 (q&r&g&->&Tr&End&->&Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
1-6:repeat match goal with
| E:wordLang.word_sh ast.Lsl _ _=Some ?o |- _=>apply left_shift in E;[subst o|reflexivity]
| E:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply word_test in E;cbn [word_cmp] in E;rewrite lower_iff in E;apply N.ltb_lt in E
| E:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply word_test_not in E;cbn [word_cmp] in E;rewrite lower_iff in E;apply N.ltb_ge in E
end.
1,4:lazymatch goal with C:w2n _<w2n (?q*_ )%w, R0:w2n ?r<w2n (n2w 4294967296) |- _=>
destruct(trial_decrease _ _ _ _ _ _ X T VV Tr R0 C) as (Tr'&Drop);assert(Nq:w2n q<>0) by (intro Eq;rewrite digit_product,Eq,N.mul_0_l in C by (try exact VV;exact(proj1(proj2 Tr)));lia);
exists (q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|rewrite Drop;unfold after;lia]]]] end.
1-4:match goal with T0:trial_word _ _ _ _ ?q ?r |- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply (trial_end _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _ (proj1(proj2 Tr)) End);lia.
Qed.
End Qc3Y.

Module QdHl.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QadD QaiS QaHJ Qb6A QbTs QbqG QaSq QaM0 QbNU QcfQ QaVa QcHq Qcq4 QaV9 Qc3Y.

Definition borrow_env base m s h w q r i b:env:=
(strlit "k",ValWord b)::estimated_env base m s h (n2w i) w q r.
Definition borrow_loop base m s h w q r k (l:env) (u:world) cost:=
let un:=area base 0 in let vn:=area base 144 in
let x:=digit_at w un h in let y:=digit_at w un (h+1) in
let v:=digit_at w vn 0 in let t:=digit_at w vn 1 in
let low:=take_digit x (n2w 0) q v in
let b1:=next_borrow x (n2w 0) q v in
let high:=take_digit y b1 q t in
let b2:=next_borrow y b1 q t in
let w1:=put_cell w un h low in let w2:=put_cell w1 un (h+1) high in
(l=borrow_env base m s h w q r 0 (n2w 0) /\ u=w /\ cost<=k+257698043100) \/
(l=borrow_env base m s h w q r 1 b1 /\ u=w1 /\ cost<=k+257698043300) \/
(l=borrow_env base m s h w q r 2 b2 /\ u=w2 /\ cost<=k+257698043500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as (N&M&A&D&B&SC&SL&SU&_).
destruct(normalized_divisor d s B SC SU) as (Bound&Top).
assert(Room:k+round_price<=17*round_price+7900) by(unfold round_price in *;lia).
assert(Hx':forall x,x<=k+round_price ->kx x) by(intros;apply Hx;unfold long_price,round_price in *;lia).
unfold after_trial,estimated_env,pair_env,discard_trial;cbn [List.app].
lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
apply(open_loop (borrow_loop base m s h w q r k)).
{ left;split;[reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u e [(->&->&K)|[(->&->&K)|(->&->&K)]].
all:unfold borrow_env,estimated_env,pair_env;cbn [List.app];enter' Hx'.
2,4:discriminate G.
3:exfalso;apply G;reflexivity.
1,2:lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
1,2:apply (f_equal (fun o=>match o with Some y=>y|None=>n2w 0 end)) in Sh,Sh0;cbv beta iota in Sh,Sh0;subst w1 w2.
- rewrite (word_add_n2w 0 h),N.add_0_l.
right;left;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- rewrite (word_add_n2w 1 h),(N.add_comm 1 h).
pose (low:=take_digit (digit_at w (area base 0) h) (n2w 0) q (digit_at w (area base 144) 0)).
pose proof(put_read w (area base 0) h (h+1) low ltac:(lia) ltac:(lia)) as R1.
rewrite (proj2 (N.eqb_neq h (h+1)) ltac:(lia)) in R1.
pose proof(put_outside w base 0 144 h 1 low ltac:(lia) ltac:(lia) ltac:(lia)) as R2.
unfold digit_at in R1,R2;unfold low in R1,R2;rewrite R1,R2.
right;right;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- pose proof (write_exact base (a*2^s) (d*2^s) h w q ltac:(lia) Bound Win Q End) as Post.
cbv zeta in Post;destruct Post as (TT&Win'&V0&V1).
lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
+ rewrite TT in H;exfalso;apply H;reflexivity.
+ rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
* match type of V0 with digit_at ?u _ _ = _ =>
transitivity (pair_env base m s h (n2w 2) (digit_at u (area base 144) 1) (digit_at u (area base 144) 0))
end;[rewrite V0,V1;reflexivity|reflexivity].
* split;[exact Win'|unfold after,round_price in *;lia].
Qed.
End QdHl.

Module QbJb.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QdHj QdHl Qc3Y QcHq.

Theorem sharp_blob_price F:
@fine_budget F statement_steps (function_body guestFn_calculate_blob_gas_price) 6000000000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End QbJb.

Module QbJc.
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
Import QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QaiS QatG QbqZ Qa9x.
Import QbeX.
Import QbgJ QaLJ QgF QyE QaA4 QJU Q9r Qa9V QanP QalP QJw QJ QwY.
Import Qbxi QatZ QL4 QbiY QbgZ QbQ Qba QbbB QaM Qbp QbBr QbiZ Qbi0 Qbc7 Q4G QtU QaLT Qa7X Qat Qfn Qf4 QaYU Qa9U QbbC QdG QrL.
Import QaEb QbZc QaMZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import Qbbi.
Import QBv QrX Qsa Qwv QFC QDl QbJb.
 
Definition blob_price:N:=6000000000000100.
Definition blob_slots:=List.fold_left lower_price (List.map strlit ["calculate_excess_blob_gas";"validate_header"]) (slot_table |+ (strlit "calculate_blob_gas_price",blob_price)).
Local Transparent guest_table guestAst.
Lemma blob_gas_decl:decl_of (strlit "calculate_blob_gas_price") [(strlit "excess_blob_gas",One)] (function_body guestFn_calculate_blob_gas_price) quad.
Proof. look_up. Qed.
Local Opaque guest_table guestAst.
Lemma blob_slots_sound F:@normal_env F (normal_lookup blob_slots).
Proof. unfold blob_slots;apply lower_prices_sound;exact(put_body_bound _ _ _ _ _ _ (slot_table_sound F) blob_gas_decl (@sharp_blob_price F)). Qed.
Definition blob_header_price:N:=10883585092138164305554.
Example blob_header_checked:normal_lookup blob_slots (strlit "validate_header")=Some blob_header_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque blob_slots.
Definition blob_static f:=if bool_decide(f=strlit "validate_header") then Some blob_header_price else if bool_decide(f=strlit "validate_headers") then Some headers_price else if bool_decide(f=strlit "nodedb_build") then Some database_price else capped_static_prices f.
Definition blob_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") then Some vh else
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else blob_static f.
Definition blob_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init"))
then Some(0,[f]) else option_map static_cost (blob_static f).
Definition blob_pending vh si ph eb (f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes") then vh else pending_price si ph eb f.
 
Definition blob_attempt_rest:N:=8514195507562038337002448.
Example blob_attempt_structure:fine_open_quote blob_phase_open (function_body guestFn_run_attempt)=Some(blob_attempt_rest,List.map strlit ["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque blob_static.
Lemma blob_phase_agree vh si ph eb f:quoted_by (blob_pending vh si ph eb) (blob_phase_open f) (blob_phase_prices vh si ph eb f).
Proof.
unfold blob_phase_open,blob_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:V,(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,blob_pending,pending_price;cbn [fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem blob_phase_affine vh si ph eb:normal_quote (blob_phase_prices vh si ph eb) (function_body guestFn_run_attempt)=Some(blob_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (blob_phase_agree vh si ph eb) _ _ blob_attempt_structure) as Eq.
rewrite Eq;change(Some(blob_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(blob_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent blob_static.
Lemma blob_static_sound F:@normal_env F blob_static.
Proof.
intros f args p sh n D;unfold blob_static;
destruct(bool_decide(f=strlit "validate_header")) eqn:B.
{ apply bool_decide_spec in B;subst f;intros [= <-];exact(blob_slots_sound F _ _ _ _ _ D blob_header_checked). }
destruct(bool_decide(f=strlit "validate_headers")) eqn:C.
{ apply bool_decide_spec in C;subst f;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(headers_work F) as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build")) eqn:G.
{ apply bool_decide_spec in G;subst f;intros [= <-];rewrite(proj2(proj2 database_declarations)) in D;injection D as _ <- _;exact(database_work F). }
exact(capped_static_sound _ _ _ _ _ D).
Qed.
Local Opaque blob_static blob_attempt_rest.
Theorem blob_reached_attempt {F} root (start:state 64 F) vh si ph eb:
reached_budget root start versioned_program vh ->
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (blob_attempt_rest+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(reached_quote_sound root start _ (blob_phase_prices vh si ph eb) _ _ _ (default_loops _) (blob_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold blob_phase_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros [= <-];rewrite V in D;injection D as _ <- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
intros Price;apply everywhere_reached;exact(blob_static_sound _ _ _ _ _ _ D Price).
Qed.
Theorem blob_attempt_phase vh:covered_budget versioned_program vh ->phase_ok Attempt (blob_attempt_rest+vh).
Proof. intro V;refine(covered_map _ _ _ (covered_both _ _ covered_setup V));intros input ctxt s0 k (_ & Vh);cbv zeta;intros a b c A B C;exact(blob_reached_attempt _ _ vh a b c Vh A B C). Qed.
End QbJc.

Module Qc3Z.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtO.
Local Opaque evaluate guest_table.
Import QaB QbQ Qa0 QaA.
Import Q4q Q4r QkT QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ3 QRs Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3c.
Import Q50 QSG Qa6 QaI QaC Q2E.
Import QgZ QgO Qqp QSm QfG Qax QLF QOp Qau QGH.
Import Q13 QYi QpF Qbn.
Import Qk0.
Import Q6q Q5t Q7c.
Import QYj QacJ.
Import QVS Q2v QvY Qbu Qbh.
Import QkO QbP QaN Qcg.

Definition decode_room (gs:fmap varname(v 64)):N:=
match FLOOKUP gs (strlit "heap_ptr") with
| Some (Val (panSem.Word p))=>if w2n p<=?w2n heap_limit then w2n heap_limit-w2n p else w2n heap_limit+400
| _=>w2n heap_limit+400 end.

Theorem rlp_grows {F}(s t:state 64 F) ret:
code s=guest_table -> evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
decode_room(globals t)+400<=decode_room(globals s).
Proof.
intros C E.
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path & R & _ & Bind).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Bind) as (last & End & Mem);rewrite E in End;injection End as <-.
pose proof(prefix_heap_slot _ _ _ _ _ Path C ltac:(vm_compute;reflexivity))as Same.
pose proof(eq_trans (reached_code _ _ _ _ R) C) as Ca.
rewrite evaluate_eqn in Bind;cbn [evaluate_body] in Bind.
change (extra.OPT_MMAP (eval a) [Const(n2w 400)]) with (Some [ValWord(n2w 400:word 64)]) in Bind;cbn beta iota in Bind.
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate Bind].
destruct (clock a=?0) eqn:Tick;[discriminate Bind|];rewrite fix_clock_evaluate in Bind.
destruct (evaluate(b,_)) as [[r|] mid] eqn:Call;[destruct r|];try discriminate Bind.
destruct (_ && _)%bool eqn:Sh;[|discriminate Bind].
destruct (evaluate(after_tx_alloc,_)) as [r last] eqn:Tail;injection Bind as -> <-.
rewrite Ca in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(n & Eq & Arg & ->).
injection Eq as <-.
destruct(heap_alloc_return(set_locals ls(dec_clock a))mid (n2w 400) _ Ca Arg Call)as(p & Hp & Room & Upper & _ & _ & G).
assert(A:allocated_through (w2n(heap_next p (n2w 400))) (globals mid)).
{ exists (heap_next p (n2w 400));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|exact Upper]]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in Tail end.
assert(C1:code first=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)Ca).
destruct(returning_marked_heap_floor after_tx_alloc first last _ ret C1 ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A Tail) as (h & Ptr & Grow & Hi).
unfold decode_room;unfold heap_key in Same.
change (FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord p)) in Hp.
rewrite (f_equal snd Mem:globals t=globals last),Ptr,<-Same,Hp;cbn [ValWord];rewrite (proj2(N.leb_le _ _)Hi).
change (w2n (n2w 400:word 64)) with 400 in Room.
destruct(w2n p<=?w2n heap_limit)eqn:Le;[apply N.leb_le in Le;specialize(Room Le)|];lia.
Qed.
Definition decoder:=function_body guestFn_decode_transaction.
Definition wrapper_call:=match decoder with Dec _ _ _ (Dec _ _ _ (Seq c _))=>c|_=>Skip end.
Local Lemma wrapper_result {F} (s t:state 64 F) :
code s=guest_table ->evaluate(wrapper_call,s)=(None,t) ->
exists ret,FLOOKUP(locals t)(strlit "tx")=Some ret /\decode_room(globals t)+400<=decode_room(globals s).
Proof.
intros C E;unfold wrapper_call,decoder,function_body,guestFn_decode_transaction in E;cbn [body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|];[|discriminate E].
destruct(lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
assert(D:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L) as ->.
destruct(evaluate(rlp_decoder,set_locals ls(dec_clock s))) as [[r|] z] eqn:Call;try destruct r;try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
exists v;split;[cbn [set_kvar set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(rlp_grows (set_locals ls(dec_clock s)) z v C Call)].
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E].
destruct(_ && _)%bool in E;[|discriminate E];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(eval _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;discriminate E.
Qed.
Import QbM.
Local Lemma assigned_handler_flow {F} dst tag key h f args:
@ordinary_run F h -> @ordinary_run F (Call(Some(Some dst,Some(tag,(key,h)))) f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[res|] u];[destruct res|];try solve[injection E as <- _;exact I].
- destruct dst;destruct(negb _) in E;[injection E as <- _;exact I|];destruct(is_valid_value _ _ _ _) in E;injection E as <- _;exact I.
- destruct(bool_decide _) in E;[|injection E as <- _;exact I];destruct(FLOOKUP _ _) in E;[|injection E as <- _;exact I].
destruct(_ && _)%bool in E;[exact(IH _ _ _ E)|injection E as <- _;exact I].
Qed.
Local Lemma raise_flow {F} id e:@ordinary_run F (Raise id e).
Proof. intros a b r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _) in E;[destruct(eval _ _) in E;[destruct(_ && _)%bool in E|]|];injection E as <- _;exact I. Qed.
Theorem decoder_grows {F}(s t:state 64 F) ret:
code s=guest_table -> evaluate(decoder,s)=(Some(panSem.Return ret),t) ->
decode_room(globals t)+400<=decode_room(globals s).
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A) as (y & z & _ & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(st0:=st) in * end.
change(evaluate(Seq wrapper_call (panLang.Return(Var Local(strlit "tx"))),st0)=(Some(panSem.Return ret),z)) in B.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(wrapper_call,st0)) as [[r|] v] eqn:Call.
{ injection B as -> _;assert(H:@ordinary_run F wrapper_call) by (apply assigned_handler_flow;apply raise_flow);exact(False_rect _ (H st0 v _ Call)). }
rename B into Tail.
destruct(wrapper_result st0 v M Call) as (rv & Assigned & Growth).
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail;rewrite Assigned in Tail;destruct(_ <=? _) in Tail;[injection Tail as -> <-|discriminate Tail].
exact Growth.
Qed.
End Qc3Z.

Module Qc30.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtO.
Local Opaque evaluate guest_table.
Import QaB QbQ Qa0 QaA.
Import Q4q Q4r QkT QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ3 QRs Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3c.
Import Q50 QSG Qa6 QaI QaC Q2E.
Import QgZ QgO Qqp QSm QfG Qax QLF QOp Qau QGH.
Import Q13 QYi QpF Qbn.
Import Qk0.
Import Q6q Q5t Q7c.
Import QYj QacJ.
Import QVS Q2v QvY Qbu Qbh.
Import Qc3Z QaN Qsw Qcx QaA4 Qhh QcG Qbbi QaF.
Lemma decode_cap gs:decode_room gs<=w2n heap_limit+400.
Proof.
unfold decode_room;destruct(FLOOKUP _ _)as[[[p]| |]|];try lia;destruct(_<=?_);lia.
Qed.
Lemma decode_kept gs gs':decode_room gs<w2n heap_limit+400 ->
(forall low,allocated_through low gs -> allocated_through low gs') ->
decode_room gs'<=decode_room gs.
Proof.
unfold decode_room;destruct(FLOOKUP gs _)as[[[p]| |]|]eqn:H;try lia.
destruct(w2n p<=?w2n heap_limit)eqn:Le;[apply N.leb_le in Le|lia].
intros _ Keep;destruct(Keep (w2n p) (ex_intro _ p (conj H (conj (N.le_refl _) Le))))as(h&P&L&U).
rewrite P;cbn [ValWord];rewrite(proj2 (N.leb_le _ _) U);lia.
Qed.
Definition row_tail:=match snd versioned_loop_parts with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma row_grows {F}(s t:state 64 F) res: (res=None \/ res=Some panSem.Continue) ->
code s=guest_table ->evaluate(snd versioned_loop_parts,s)=(res,t) ->
decode_room(globals t)+400<=decode_room(globals s).
Proof.
intros Resume C E.
unfold versioned_loop_parts,versioned_program,function_body,guestFn_is_valid_versioned_hashes in E;cbn [body snd] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|destruct Resume as [->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L;[|destruct Resume as [->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct Resume as [->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try solve[destruct Resume as [->| ->];discriminate E].
destruct(_ && _)%bool in E;[|destruct Resume as [->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st)) as [r last]eqn:Body end.
injection E as -> <-.
assert(D:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decoder,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(decoder_grows(set_locals ls(dec_clock s))z _ C R)as Grow.
change (decode_room(globals z)+400<=decode_room(globals s)) in Grow.
change (decode_room(globals last)+400<=decode_room(globals s)).
assert(Kept:decode_room(globals last)<=decode_room(globals z)).
{ apply decode_kept;[pose proof(decode_cap(globals s));lia|].
intros low Old.
lazymatch type of Body with evaluate(_,?st)=_=>set(first:=st) in Body end.
assert(C1:code first=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R) C).
exact(resuming_marked_heap_floor row_tail first last low res C1 ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Old Body ltac:(destruct Resume as [->| ->];exact I)). }
lia.
Qed.
Definition decoder_rows:N:=7381977.
Definition hashes_loop:=While (fst versioned_loop_parts) (snd versioned_loop_parts).
Theorem hashes_priced F:@fine_budget F statement_steps hashes_loop
(statement_steps hashes_loop+(statement_steps hashes_loop+slot_row_price)*decoder_rows).
Proof.
intros s r t k M E Good Work.
set(rank:=fun u:state 64 F=>1+decode_room(globals u)/400).
assert(B:k<=statement_steps hashes_loop+(statement_steps hashes_loop+slot_row_price)*rank s).
{ unfold hashes_loop.
eapply(ranked_fine_work statement_steps (fst versioned_loop_parts) (snd versioned_loop_parts)
(fun st j=>mapped st /\j=rank st) slot_row_price);
[|exact(conj M eq_refl)|exact E|exact Good|exact Work].
intros st j w res u (Map & ->) G Nz Tick Step NT.
split;[intros h;exact(slot_row_work F (dec_clock st) res u h Map Step NT)|].
unfold rank;destruct res as[exit|];[destruct exit|];try lia.
all:exists(rank u);split.
1,3:match type of Step with _=(?kind,_)=>pose proof(row_grows (dec_clock st) u kind ltac:(first[left;reflexivity|right;reflexivity]) (proj1 Map) Step) as Growth end;
change (decode_room(globals u)+400<=decode_room(globals st)) in Growth;unfold rank;lia.
all:exact(conj(mapped_preserved _ (dec_clock st) _ _ Step Map)eq_refl). }
eapply N.le_trans;[exact B|apply N.add_le_mono_l,N.mul_le_mono_l].
unfold rank,decoder_rows;pose proof(decode_cap(globals s))as U;change(w2n heap_limit)with 2952790016 in U;lia.
Qed.
End Qc30.

Module QbTt.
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
Import QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QaiS QatG QbqZ Qa9x.
Import QbeX.
Import QbgJ QaLJ QgF QyE QaA4 QJU Q9r Qa9V QanP QalP QJw QJ QwY.
Import Qbxi QatZ QL4 QbiY QbgZ QbQ Qba QbbB QaM Qbp QbBr QbiZ Qbi0 Qbc7 Q4G QtU QaLT Qa7X Qat Qfn Qf4 QaYU Qa9U QbbC QdG QrL.
Import QaEb QbZc QaMZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import Qbbi Qc30.
Definition heap_extra (g:exp 64)(b:prog 64):=Some((statement_steps(While g b)+slot_row_price)*decoder_rows).
Definition heap_versioned_price:N:=20339536947229909112476646587150.
Example heap_versioned_checked:normal_quote_using heap_extra (fun _=>None) versioned_program=Some heap_versioned_price.
Proof. vm_compute;reflexivity. Qed.
Theorem heap_versioned_work F:@fine_budget F statement_steps versioned_program heap_versioned_price.
Proof.
refine(@normal_quote_using_sound F heap_extra (fun _=>None) _ versioned_program heap_versioned_price _ heap_versioned_checked);[intros f args p sh k D H;discriminate H|].
unfold versioned_program,function_body;cbn [guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra E;apply some_value' in E;subst extra;exact(hashes_priced F).
Qed.
Definition heap_phase_static f:=if bool_decide(f=strlit "is_valid_versioned_hashes") then Some heap_versioned_price else if bool_decide(f=strlit "validate_header") then Some slot_header_price else if bool_decide(f=strlit "validate_headers") then Some headers_price else if bool_decide(f=strlit "nodedb_build") then Some database_price else capped_static_prices f.
Definition heap_phase_prices si ph eb f:=
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else heap_phase_static f.
Definition heap_phase_open f:=
if bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init")
then Some(0,[f]) else option_map static_cost (heap_phase_static f).
Definition heap_attempt_phase_price:N:=101152278653741003748579600718163.
Example heap_attempt_structure:fine_open_quote heap_phase_open (function_body guestFn_run_attempt)=Some(heap_attempt_phase_price,List.map strlit ["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque heap_phase_static.
Lemma heap_phase_prices_agree si ph eb f:quoted_by (pending_price si ph eb) (heap_phase_open f) (heap_phase_prices si ph eb f).
Proof.
unfold heap_phase_open,heap_phase_prices;destruct(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,pending_price;rewrite ?E,?P;cbn [fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem heap_phase_affine si ph eb:normal_quote (heap_phase_prices si ph eb) (function_body guestFn_run_attempt)=Some(heap_attempt_phase_price+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (heap_phase_prices_agree si ph eb) _ _ heap_attempt_structure) as Eq.
rewrite Eq;change(Some(heap_attempt_phase_price+(si+(ph+(eb+0))))=Some(heap_attempt_phase_price+si+ph+eb));f_equal;lia.
Qed.
Local Transparent heap_phase_static.
Lemma heap_phase_static_sound F:@normal_env F heap_phase_static.
Proof.
intros f args p sh n D;unfold heap_phase_static;destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:A.
{ apply bool_decide_spec in A;subst f;intros [= <-];destruct attempt_decls as (_ & _ & _ & V);rewrite V in D;injection D as _ <- _;exact(heap_versioned_work F). }
destruct(bool_decide(f=strlit "validate_header")) eqn:B.
{ apply bool_decide_spec in B;subst f;intros [= <-];exact(slot_table_sound F _ _ _ _ _ D slot_header_checked). }
destruct(bool_decide(f=strlit "validate_headers")) eqn:C.
{ apply bool_decide_spec in C;subst f;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(headers_work F) as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build")) eqn:G.
{ apply bool_decide_spec in G;subst f;intros [= <-];rewrite(proj2(proj2 database_declarations)) in D;injection D as _ <- _;exact(database_work F). }
exact(capped_static_sound _ _ _ _ _ D).
Qed.
Local Opaque heap_phase_static heap_attempt_phase_price.
Theorem heap_reached_attempt {F} root (start:state 64 F) si ph eb:
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (heap_attempt_phase_price+si+ph+eb).
Proof.
intros Si Ph Eb;refine(reached_quote_sound root start _ (heap_phase_prices si ph eb) _ _ _ (default_loops _) (heap_phase_affine si ph eb)).
intros f ps p sh n D;unfold heap_phase_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
intros Price;apply everywhere_reached;exact(heap_phase_static_sound _ _ _ _ _ _ D Price).
Qed.
Import QBv QrX Qsa Qwv QFC QDl.
Theorem heap_attempt_phase:phase_ok Attempt heap_attempt_phase_price.
Proof. refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k _;cbv zeta;intros a b c A B C;exact(heap_reached_attempt _ _ a b c A B C). Qed.
End QbTt.

Module QaBw.
Import Qaqo QaGt QTT QgM Qao0.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qk6 QjH Qatz Qatk QWi Qahq Qavf QauT Qu2 QR5 Qjm QxY Qdd QT0 QEZ QfL Qas QT Qym QU QalX Qap QaU Qak QIo QQ QcZ Qtp Qp6 Qab Qai QJ Qde Qac Qag Qaqn QatB Qwa Qsq QGz Qpr Qaa QN Qam Qhr QG Qaz.
Import QaDy Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwu Qbr QaV Qaf.
Open Scope N_scope.
Import QH5 QzG Qar.
Import QJ QFL QGe QeM QdO Qapy Qaae Qawy QPr.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Section TrackCache.
Context (cacheTag:storage_pin).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).




Definition no_destroy(l:list funname)f:=in_list l f &&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).


















End TrackCache.
End QaBw.

Module QayP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaPM Qgt Qbp QaA QY QT QU QIo QQ Qajv Qab Qac Qag Qaf QJ Qbx QN Qhr Q9p Qad Qbk Qao QasW Qau Qae.

Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbbN.
Import QT Qym QU QbLr Q1i QaE QHM QaL QQ Qa7 Qab Qem QeM Qag Q0k Qaf Qan QJ Qbt Qaa QN Qhr Qaz Qbv Qao.

Import Qcbj.
Import QasH QbLq QbF1 QbF0 Qbk Qad Qae QdO QeK Qa4.
Import alignment.
Import Qjn Qac.
Import Qaqo QaGt QaVP QakZ QgM QaH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qk6 Qatk QaO9 Qahq Qavf QLY Qu2 QaxC QxY Qdd QT0 Qbzf QbQO QajI QEZ Qas QT Qym QU Qap Qak QIo Qrg QaE Qja QQ QcZ Qa7 QeK Qtp Qp6 Qab Qai Qaf QJ Qde Qai9 QatB QcdZ Qpr Qaa QN Qhr QG QtX QbMo Qaz Qbv Qad Qao Qw8 QaGT QUI.
Import QbX QcM Q2e Qck QFL QGe QeM QdO Qapy Qbbe Qaae Qawy QPr QaBw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Section Unique.
Variables(mark:prog 64->bool)(outside allow:funname->bool)(root:prog 64).
Hypothesis closed:forallb(Qay.excluded_entry mark outside)(functions guestAst)=true.
Hypothesis table:forallb(Qay.excluded_entry(fun a=>negb(separated mark outside a))allow)(functions guestAst)=true.
Hypothesis start_ok:Qay.excludes_site(fun a=>negb(separated mark outside a))allow root=true.


End Unique.
Section Receiver.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq receiver_add(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.



End Receiver.
Section Walk.
Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).
Definition move_reach:=Eval vm_compute in family_of move.
Definition move_commit key account(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=key) &&bool_decide(v=account)
|_=>false end.
Definition receiver_point:=move_commit(strlit "recipient")(strlit "r").
Definition invokes(f:funname)(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Definition other_point p:=invokes(strlit "modify_state_commit")p &&negb(transfer_prefix_site p||receiver_point p).
Definition commit_mark(p:prog 64):bool:=same_digest p commit.
Example move_through_table:forallb(through_entry [strlit "modify_state_commit"] commit_mark(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_through:Qay.excludes_site commit_mark(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_marked:commit_mark commit=true.
Proof. vm_compute;reflexivity. Qed.
Example receiver_point_table:forallb(Qay.excluded_entry receiver_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.




Example other_point_table:forallb(Qay.excluded_entry other_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example other_point_move:Qay.excludes_site other_point(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.


Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.



Example move_destroy_table:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_destroy_root:Qay.excludes_site destroy_mark(no_destroy move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).
Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.


End Walk.
End QayP.

Module Qajq.
Import Qaqo QaGt QTT QgM Qao0.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qk6 QjH Qatz Qatk QWi Qahq Qavf QauT Qu2 QR5 Qjm QxY Qdd QT0 QEZ QfL Qas QT Qym QU QalX Qap QaU Qak QIo QQ QcZ Qtp Qp6 Qab Qai QJ Qde Qac Qag Qaqn QatB Qwa Qsq QGz Qpr Qaa QN Qam Qhr QG Qaz.
Import QaDy Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwu Qbr QaV Qaf.
Open Scope N_scope.
Import QH5 QzG Qar.
Import QJ QFL QGe QeM QdO Qapy Qaae Qawy QPr.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbH Qae.
Import QN.

Import QLY QaM.
Import QU QZ Qej QaBw QayP QaPM QasW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation copy:=(copy_local_account(strlit "a")).
Definition writer_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")].
Definition writer_body(T:prog 64):prog 64:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq copy T).
Definition writer_point(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=strlit "addr") &&bool_decide(v=strlit "a")
|_=>false end.
Lemma writer_point_shape p:writer_point p=true ->p=writer_commit.
Proof.
destruct p;try discriminate;cbn[writer_point].
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as[H C];apply andb_true_iff in H as[A B];apply bool_decide_spec in A,B,C;subst;reflexivity.
Qed.
 
Lemma reached_step {F}p(s:state 64 F)q u:reached p s q u ->q=p /\u=s \/exists p1 s1,child_run p s p1 s1 /\reached p1 s1 q u.
Proof.
intro R;induction R as[|a v q u R IH E];[now left|right].
destruct IH as[[-> ->]|(p1 & s1 & First & Later)];[exists q,u;split;[exact E|constructor]|].
exists p1,s1;split;[exact First|exact(reached_child _ _ _ _ _ _ Later E)].
Qed.
Definition late_run {F}lower p(s:state 64 F):Prop:=forall r t,evaluate(p,s)=(r,t) ->lower<=clock t.
Lemma late_reached {F}lower p(s:state 64 F)q u:late_run lower p s ->reached p s q u ->late_run lower q u.
Proof.
intros L R;induction R as[|a v q u R IH E];[exact L|intros r t Run].
pose proof(QfE.child_exit_clock _ _ _ _ E)as X;rewrite Run in X;cbn[snd]in X.
destruct(evaluate(a,v))as[r0 t0]eqn:Z;pose proof(IH _ _ Z);cbn[snd]in X;lia.
Qed.
Lemma step_seq {F}a b(s:state 64 F)mark q u:mark(Seq a b)=false ->mark q=true ->reached(Seq a b)s q u ->
reached a s q u \/exists m,evaluate(a,s)=(None,m) /\reached b m q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[now left|right;eauto].
Qed.
Lemma step_call {F}key sh f args b(s:state 64 F)(mark:prog 64->bool)q u:mark(DecCall key sh f args b)=false ->mark q=true ->reached(DecCall key sh f args b)s q u ->
(exists body ls rt,QJ.entry_call s f args body ls rt /\reached body(set_locals ls(dec_clock s))q u) \/
exists body ls rt val m,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\shape_of val=sh /\shape_of val=rt /\
reached b(set_var key val(set_locals(locals s)m))q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[left;eauto 7|right;do 5 eexists;repeat split;eauto].
Qed.
Definition amount_shaped {F}(s:state 64 F):Prop:=
(forall v,FLOOKUP(locals s)(strlit "amount")=Some v ->shape_of v=Comb[One;One;One;One]) /\
(forall v,FLOOKUP(locals s)(strlit "h")=Some v ->shape_of v=One) /\
(forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One).
Record changed_copy {F}(hp:word 64)(s u:state 64 F):Prop:=Build_changed_copy
{ copy_names:globals u=globals s;copy_domain:memaddrs u=memaddrs s;copy_bytes:be u=be s;
copy_address:FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr");
copy_pointer:FLOOKUP(locals u)(strlit "a")=FLOOKUP(locals s)(strlit "a");
copy_amount:FLOOKUP(locals u)(strlit "amount")=FLOOKUP(locals s)(strlit "amount");
copy_hash:FLOOKUP(locals u)(strlit "h")=FLOOKUP(locals s)(strlit "h");
copy_other:forall a,w2n a+8<=w2n hp \/w2n hp+56<=w2n a ->memory u a=memory s a }.
Definition writer_tail(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->has_word s(strlit "a")hp ->w2n hp+56<=2952790016 ->
amount_shaped s ->reached T s writer_commit u ->changed_copy hp s u.
Definition point_reach:=Eval vm_compute in family_of getter.
Local Example point_table:forallb(Qay.excluded_entry writer_point(in_list point_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example point_getter:Qay.excludes_site writer_point(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_table:forallb(fun d=>negb(in_list point_reach(fst d))||keeps_key (strlit "empty_code_hash")(in_list point_reach)(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_getter:keeps_key (strlit "empty_code_hash")(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Lemma getter_no_point {F}(s:state 64 F)u:code s=guest_table ->reached getter s writer_commit u ->False.
Proof. intros C R;pose proof(Qay.excluded_reach _ _ point_table getter s writer_commit u C point_getter R)as X;vm_compute in X;discriminate X. Qed.
Local Example writer_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Lemma changed_copy_refl {F}hp(s:state 64 F):changed_copy hp s s.
Proof. constructor;reflexivity. Qed.
Lemma changed_copy_trans {F}hp(s t u:state 64 F):changed_copy hp s t ->changed_copy hp t u ->changed_copy hp s u.
Proof. intros[A1 A2 A3 A4 A5 A6 A7 A8][B1 B2 B3 B4 B5 B6 B7 B8];constructor;try congruence;intros a W;rewrite(B8 a W);exact(A8 a W). Qed.
Lemma changed_store {F}(s t:state 64 F)hp off e(W:N):off+W<=56 ->w2n hp+56<=2952790016 ->has_word s(strlit "a")hp ->
(forall w,eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e,s)=(None,t) ->changed_copy hp s t.
Proof.
intros Fit Room Ptr Width Run.
assert(Off:w2n(hp+n2w off)%w=w2n hp+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Address:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w off)])=Some(ValWord(hp+n2w off)%w))by exact(increment_eval s _ hp(n2w off)Ptr).
destruct(bounded_store_effect _ e s t None(hp+n2w off)%w W Address ltac:(change(dimword 64)with 18446744073709551616;lia)Width Run)as(G & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
constructor;[exact G|exact D|exact B| | | | |].
1-4:exact(framed_sound _ (Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e)eq_refl _ _ _ Run Logic.I).
intros a H;apply Keep;unfold outside_interval;rewrite Off;lia.
Qed.
Definition copy_reach:=Eval vm_compute in family_of(function_body guestFn_acct_copy).
Definition copy_allow f:=in_list copy_reach f||bool_decide(f=strlit "acct_copy").
Local Example copy_table:forallb(Qay.excluded_entry writer_point copy_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_root:Qay.excludes_site writer_point copy_allow copy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_no_point {F}(s:state 64 F)u:code s=guest_table ->reached copy s writer_commit u ->False.
Proof. intros C R;pose proof(Qay.excluded_reach _ _ copy_table copy s writer_commit u C copy_root R)as X;vm_compute in X;discriminate X. Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit {F}(s w:state 64 F)addr:
mapped s ->has_word s(strlit "addr")addr ->amount_shaped s ->
(forall en loaded value,reached body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
reached body s writer_commit w ->
exists en loaded value hp next,
reached body s getter en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
has_word w(strlit "addr")addr /\has_word w(strlit "a")hp /\fresh_output loaded w hp next /\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Amount Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter /\has_word(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs & Args & Lookup & _);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
destruct(QbP.unary_entry_value _ _ _ _ _ _ _ _ (proj1 writer_callees) Lookup)as(x & E & Name & ->).
injection E as <-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b & ls & rt & En & In)|(b & ls & rt & value & loaded & En & ReadRun & Shape & Ret & AtCopy)].
{ destruct(Arg _ _ _ En)as(-> & _);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> & AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp & Heap & Align & Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var (strlit "a") value (set_locals(locals s)loaded)))
by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var (strlit "a") value (set_locals(locals s)loaded))in *.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied & Copy & Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(local_account_copy_globals before copied (strlit "a")hp Mb Heap Align Cap Copy)as(Ptr & Fit & NamesCopy & Frame & HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy (seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n heap_limit)with 2952790016 in Limit;lia).
assert(Shaped:amount_shaped copied).
{ destruct Amount as(Am & Ha & Em).
split;[|split];intros x0 W.
- rewrite(framed_sound (strlit "amount") copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Am x0 W).
- rewrite(framed_sound (strlit "h") copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Ha x0 W).
- rewrite NamesCopy,FLOOKUP_UPDATE in W;cbn[set_var set_locals globals]in W.
apply(Em x0);rewrite<-W;symmetry.
exact(run_keeps_key (strlit "empty_code_hash")(in_list point_reach)empty_hash_table(getter,set_locals ls(dec_clock s))(proj1 Map)empty_hash_getter _ _ ReadRun). }
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Shaped Later)as[Names Dm By La Lp _ _ Other].
assert(Address:has_word w(strlit "addr")addr).
{ unfold has_word;rewrite La,(framed_sound (strlit "addr") copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:has_word w(strlit "a")hp)by(unfold has_word;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(heap_next hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn [set_locals dec_clock globals memory].
+ exact OldPtr.
+ change(heap_ptr_at w (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+ exact High.
- constructor.
+ exact OldPtr.
+ change(heap_ptr_at w (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+ change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
 
Definition other_commit p:=invokes(strlit "modify_state_commit")p &&negb(writer_point p).
Section Pinned.
Context (cacheTag:storage_pin).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variables(T:prog 64)(reach:list funname)(unique:prog 64->bool).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qay.excludes_site destroy_mark(no_destroy reach)body=true.
Hypothesis site_table:forallb(Qay.excluded_entry other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qay.excludes_site other_commit(in_list reach)body=true.
Theorem attempt_writer_destroys sel ws kb input ctxt initial k d (s:S) ca lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached QG.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d body s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped s ->amount_shaped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->late_run lower body s ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys body s.
Proof.
intros D boot builder Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Root)as C.
assert(Origin:forall p u,reached initialized_attempt_tail d p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt initial k d D Root). }
pose proof Seed as(_ & i0 & a0 & l0 & (_ & (h0 & _ & _ & _ & _ & (Ws & _)) & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ d _ s C (proj2 ws_pointer_after_init) Rd))in Ws.
destruct(initialized_attempt_witness_cache input ctxt initial k d D Root)
as(h_init & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct(attempt_table_bounds input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd (proj1 I) J)as(High & Order & _ & Before & After & _).
pose proof(indexed_transfer_lookup s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached body s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(late_reached _ _ _ _ _ Late At _ _ Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Created). }
assert(Both:Tables z /\preserves_reservations g z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(separated_creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New & Keep & Words);auto.
- destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New & Keep & Words);auto. }
destruct Both as(New & Keep & Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(created_key_keep g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).

pose proof(indexed_transfer_lookup g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ account_block_key g bs ca \/
table_resident_key_at g tx 8 20 ca /\table_resident_key_at g bs 72 20 ca).
{ destruct(readable_key_reads bs tx msg fence first g ca Kg (proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(key_facts_of_lookup g bs tx ca (proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(root_getter_rows_placed input ctxt initial k lower initialized_attempt_tail d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items ca val ws item kb
D Origin Map Root (reached_trans _ _ _ _ _ _ Rd At) U P (conj Place Rows) Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(account_snapshot_trans s g z bs tx (account_snapshot_frame s s g bs tx E(account_snapshot_start s bs tx))
(get_account_snapshot_mode input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia) Floor (proj1 Ig) ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
refine(cheap_through [strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qdb.entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qay.excluded_reach _ _ site_table body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2: destruct Case as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh0 & Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in *.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:has_word u(strlit "addr")ca).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn [extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(path_code _ _ (proj1 M) _ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz & Snap).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ & JK).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(reached_keeps_key _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(attempt_table_bounds input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_ & _ & Buf & _ & _ & Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(account_snapshot_trans s z u bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(world_bundle cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).

assert(ReadTx:separated_account_commit_key tx ca \/created_key u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block u ws bs item(proj1 Cache)Placed)as(Base & Span).
pose proof(commit_cheap_destroys boot u bs pl rows n bo arr tx log buf address msg fence first(pin_floor tx cacheTag)inner ws item kb ca
Map(reached_trans _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(readable_reserved _ _ _ _ _ _ _ Ku))as Cheap.
exact Cheap.
Qed.
Theorem indexed_writer_destroys sel ws kb input ctxt initial k d (s:S) ca lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->w2n(block_key_address bs)+64<=w2n log ->
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached QG.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d body s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped s ->amount_shaped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->late_run lower body s ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys body s.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=guest_table)as C.
destruct dispatch_after_init_checked as(Closed & Base & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Root)as(q & st & Q & Init & From).
pose proof(reached_selected tail_marker _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(attempt_writer_destroys sel ws kb input ctxt initial k st s ca lower bs pl rows n bo arr tx log buf msg fence first
D Init (reached_trans _ _ _ _ _ _ From Rd) U P M Amount I Addr K J Floor Late Seed).
Qed.
End Pinned.
End Qajq.

Module QaF5.
Import Qba.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qbv.
Import Parameters.
Import Qbb Qbr QG Qau QQ Qa1.
Import Qaa QaV Qcz.
Import SourceSemantics.
Import Qab Qak.
Import lemmas.
Import Qav QY Qap.
Import QaA.
Import Qdr.
Import Qb2.
Import Qcd.
Import alignment.
Import Qfx.
Import extra.
Import option.
Import QbZ Qas.
Import QoG.
Import asm.
Import list.
Import alist.
Import Qcb Qhe.
Import ffi.


Import QFO.
Import QfL.
Import QCg.

Import QgA.

Import QLQ.
Import QUC.
Import QcR.
Import QVI.
Import QVs.
Import Qn5.
Import QPm.
Import QWp.
Import QSf Qd4.
Import QH3 QWq.
Import Qpv QV1.
Import QUZ.
Import QMJ.

Import QWT.


Import QK4 QVu QRJ QRC QVV QHg.
Import QXg QWS Qhe Qfl QXJ.
Import QS5 QdY QtK Qqn Qb3 Qao Qcj Qab QaP QaY QdW Qdr Qdu Qcw QnA Qac QMe Qbx Qcz Qbc QcV QdM Qc4.
Import Qkt QfS Qbe Qlg Qho QaG.
Import Qsm QT Qah QU QbZ Qap QlX QQ Qaf QcC QJ QN Qdh Qi6 Qau.
Import Qfk Qys Qar Qam Qcq QbW QbJ QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx QeD Qm8 QaX Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QcA QmJ QbT Qbd QhY Qae Qlf Qrh QtA Qsw QaN Qcx QxE Qp4 Qso QXK QXW QjM Qbr.
Import HostMemory.
Import QLK QWH QMo.

Import QdH QoG Qds QK4.
Import QXB QUr QWY Qgo Qd1 Qh3 Qbi.


Import QRh Qaph.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


 
Definition inc_mark (p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition below_inc (f:mlstring):bool:=negb(existsb(fun g=>bool_decide(f=strlit g))
["process_withdrawals";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"run_attempt";"main";"verify_stateless_new_payload";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"]).
Example inc_scope:List.forallb(excluded_entry inc_mark below_inc)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrest:=match wb with Seq _ q=>q|_=>panLang.Skip end.
Example wb_shape:wb=Seq QcC.fresh_tx_call wrest.
Proof. reflexivity. Qed.
Definition wtail:=Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0))).
Example wrest_shape:exists e1 e2,wrest=Dec(strlit "nwd")One e1(Dec(strlit "wd")One e2(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(While withdrawal_guard withdrawal_iteration)wtail))) /\
e1=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]) /\e2=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]).
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Example inc_free:excludes_site inc_mark below_inc QcC.fresh_tx_call=true /\
excludes_site inc_mark below_inc (While withdrawal_guard withdrawal_iteration)=true /\excludes_site inc_mark below_inc (function_body guestFn_incorporate_tx_into_block)=true /\inc_mark withdrawal_merge=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma no_inc {F}(s u:state 64 F) p:code s=guest_table ->excludes_site inc_mark below_inc p=true ->reached p s withdrawal_merge u ->False.
Proof. intros C E R;pose proof(excluded_reach _ _ inc_scope p s _ u C E R)as Bad;rewrite(proj2(proj2(proj2 inc_free))) in Bad;discriminate Bad. Qed.
Lemma inc_lookup:FLOOKUP guest_table(strlit "incorporate_tx_into_block")=Some([],(function_body guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma tail_merge {F}(s u:state 64 F):code s=guest_table ->reached wtail s withdrawal_merge u ->u=s.
Proof.
intros C R;destruct(seq_head _ _ _ _ _ R)as[(E & _)|[In|(t & E & Later)]].
- discriminate E.
- destruct(discard_head _ _ _ _ _ In)as[(_ & E)|(b & ls & rt & (vs & A & L & T) & Deep)];[exact E|exfalso].
rewrite C in L;unfold lookup_code in L;rewrite inc_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
refine(no_inc _ _ _ _ (proj1(proj2(proj2 inc_free))) Deep);exact C.
- exfalso;refine(no_inc _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq withdrawal_merge panLang.Skip) s) (seq_right_run _ _ _ _ E))) _ Later);vm_compute;reflexivity.
Qed.
Theorem reached_withdrawal_merge input ctxt s0 k u lower bo arr pl rows n bs cell nibu en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start withdrawal_stmt u ->reached withdrawal_stmt u withdrawal_merge en ->lower<=clock en ->
has_word u(strlit "pl")pl ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
FLOOKUP(globals u)nibble_key=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->
w2n sponge_frontier<=w2n pl ->w2n nibu+64<=w2n pl ->
w2n bs+80<=w2n(block_key_address bs) ->
prior_withdrawal_catalog u bo arr pl rows n bs cell ->
exists s idx w buf pins directory floor,reached QG.entry_call start wb s /\reached wb s withdrawal_merge en /\w_bs w=bs /\
withdrawal_tables en bo arr idx w /\system_builder_geometry en(w_bs w)(w_ts w)arr buf floor /\
active_block_transaction_tables en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
pinned_sources en(w_ts w)pins /\map fst pins=[24;32;48] /\
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\
FLOOKUP(globals en)nibble_key=Some(ValWord nibu) /\w2n nibu+64<=floor /\w2n sponge_frontier<=floor.
Proof.
intros D start U P AtCall Path Cut Pl CSp CellBs Nu NibC Spl NibPl BeforeKey CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(observed_block_allocation withdrawal_call_site withdrawal_stmt start u lower withdrawal_after_block_record M Base U P AtCall Tu)as(b0 & out & _ & Out & _ & CallSite).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(pc & ls & sh & (vs & Args & Look & Tick) & R)];[discriminate E|].
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Pl;rewrite Pl in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of R with reached _ ?st _ _=>set(s:=st)in * end.
assert(AtBody:reached withdrawal_stmt u wb s).
{ eapply reached_child;[apply reached_root|econstructor;exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact Tick]]]. }
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(prior_withdrawal_catalog_frame u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Pls:has_word s(strlit "pl")pl)by reflexivity.
assert(Csx:code s=guest_table)by exact(proj1 Mu).
pose proof(R:reached wb s withdrawal_merge en)as Way;rewrite wb_shape in Way.
destruct(seq_head _ _ _ _ _ Way)as[(E & _)|[In|(mid & New & Rest)]];[discriminate E|exfalso;exact(no_inc _ _ _ Csx (proj1 inc_free) In)|].
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(CutM:lower<=clock mid)by(pose proof(path_clock_bound _ _ _ _ Rest);lia).
assert(Cut0':lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ New);lia).
destruct(fresh_passive_withdrawal_state start s mid lower bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid lower M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
 
assert(Key:w_buf w=block_key_address bs).
{ assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct withdrawal_key_checks as(BadW & Kw).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' & Bs' & Sk').
pose proof(path_code _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_ & _ & _ & _ & Kst & Tall & _).
destruct sys_cut_checks as(_ & Kt & Ball & _).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(reached_keeps_key _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs')))by(rewrite(proj2(reached_keeps_key _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(reached_trans _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(reached_keeps_key _ _ Tall _ _ _ _ (proj1 Mu) Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At,Rest.
destruct(dec_head _ _ _ _ _ _ _ Rest)as[(E & _)|(cnt & ReadN & G1 & Rest1)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ At G1)as A1.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
destruct(dec_head _ _ _ _ _ _ _ Rest1)as[(E & _)|(ptr & ReadP & G2 & Rest2)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ A1 G2)as A2.
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply bind_other;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot) ReadP)as -> end.
destruct(dec_head _ _ _ _ _ _ _ Rest2)as[(E & _)|(i & Zv & G3 & Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as <-.
pose proof(reached_child _ _ _ _ _ _ A2 G3)as A3.
match type of Rest3 with reached _ ?st _ _=>set(b:=st)in * end.
assert(Cbx:code b=guest_table)by exact(path_code _ _ Csx _ _ A3).
destruct(seq_head _ _ _ _ _ Rest3)as[(E & _)|[In|(en' & Loop & Later)]];[discriminate E|exfalso;exact(no_inc _ _ _ Cbx (proj1(proj2 inc_free)) In)|].
assert(Cex:code en'=guest_table)by exact(path_code _ _ Cbx _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq (While withdrawal_guard withdrawal_iteration) panLang.Skip) b) (seq_right_run _ _ _ _ Loop))).
pose proof(tail_merge _ _ Cex Later)as <-.
assert(BodyLoop:reached wb s (While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(tables_at_frame mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Rw:has_word b(strlit "wd")rows)by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(reached_trans _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)nibble_key=Some(ValWord nibu))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) withdrawal_stmt u _ _ (proj1 Mu) ltac:(vm_compute;reflexivity) LocalLoop));exact Nu).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0' New Src Bs InputIndex Dir Views HeapFloor (proj2 FloorRange) BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ Fresh)(eq_refl:keeps_key(strlit "journal") after_init_name QcC.fresh_tx_call=true) _ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:active_builder_index mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(separated_builder_index_active mid (w_bs w) pl rows n bo arr (w_ts w) (w_log w) (BuilderKeyBuffer keybuf) keybuf more rs zs I). }
assert(Initial:withdrawal_complete_catalog b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(catalog_commit_at_frame bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(MergeSite:reached wb s withdrawal_merge en)by exact R.
pose proof(reached_trans _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
pose proof Cut as LoopCut.
assert(Complete:withdrawal_complete_catalog en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(withdrawal_loop_catalog bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia) Before Fit ltac:(lia) ltac:(lia)
input ctxt s0 k out rows (w2n n) lower D Out Order Rlow ltac:(now rewrite <-Eq) Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
assert(We:withdrawal_complete_tables suffix stop en bo arr idx w).
{ apply(withdrawal_loop_complete suffix stop input ctxt s0 k out bo arr idx w rows (w2n n) lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend) Nlim U P b en 0 Here (conj Wb Passive) Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(withdrawal_code_read_pins en w suffix stop Source)as(pins & Offsets & Pin).
assert(Nib0:FLOOKUP(globals en)nibble_key=Some(ValWord nibu))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) withdrawal_stmt u _ _ (proj1 Mu) ltac:(vm_compute;reflexivity) CallerMerge));exact Nu).
pose proof Complete as((Wen & (Gen & _)) & Cen).
assert(MergeKey:FLOOKUP(globals en)builder_key=Some(ValWord keybuf))
by(rewrite(withdrawal_reached_builder_key s en _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site)) MergeSite);exact BufName).
destruct(withdrawal_key_at_merge en bo arr idx w Wen(initialized_withdrawal_key_address input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))
as(KeyId & KeyLow & KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)
by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
exists s,idx,w,keybuf,pins,directory,floor.
split;[exact(reached_trans _ _ _ _ _ _ Out Site)|split;[exact R|split;[exact(eq_sym Eq)|]]].
refine(conj Wen(conj Geo(conj Gen(conj Pin(conj Offsets(conj Cen(conj Nib0(conj _ _))))))));lia.
Qed.
End QaF5.

Module QdHm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj.
Import QMO.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import QbG Qfk Qhj Qdp Qys.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QEo Qou QjZ QHg.
Import SourceSemantics.
Import QTH Qlp QPK QTQ Qhw Qb6 Qe3 Qff Qai Qap Qcb Qak QaY.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qav QT7 QTR Qrn QFZ Qb6.
Import QSS QV0 QPm QRJ QRC QSf QhY Qhe Qd4 Qdg Qbz QbY Qh2 Qys Qai Qah Qqg Qag Qbb.
Import Qid Qbmq QOH QCg Qas.
Import alignment.
Import QboQ QgA Qcw Qd7 Qdu Qds QfF.
Import QNr.
Theorem timed_index_change input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
separated_builder_index z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones /\
catalog_directory z top directory more records zones /\
catalog_table_snapshot z top (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) more records zones /\
(forall a,pinned_word (w_ts w)cell pins a ->memory z a=memory u a) /\
retains_account_write u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ Cs _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)builder_key=Some(ValWord buf)).
{ rewrite(withdrawal_reached_builder_key body u _ Ce Full),<-(withdrawal_reached_builder_key body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cm (eq_refl:keeps_key nibble_key after_mpt_calls system_incorporate_call=true) Hit));exact Nib. }
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(initialized_catalog_index_transfer input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins lower val
hp directory segments records zones floor D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
-
exact Cut.
Qed.
End QdHm.

Module QcHr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj.
Import QMO.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import QbG Qfk Qhj Qdp Qys.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QEo Qou QjZ QHg.
Import SourceSemantics.
Import QTH Qlp QPK QTQ Qhw Qb6 Qe3 Qff Qai Qap Qcb Qak QaY.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qav QT7 QTR Qrn QFZ Qb6.
Import QSS QPm QRJ QRC QSf QhY Qhe Qd4 Qdg Qbz QbY Qh2 Qys Qai Qah Qqg Qag Qbb.
Import QOH QyJ Qid.
Import QHh QWc QCg Qas QPL QdK QVZ Qw4 QvG QVD QGt QV0.
Import alignment.

Import Qqx QVa QWd QNr QWe QIH QbK QbW QSr Qaz QiB Qcw Qd7 QfF Qdu Qds QgA.

Import Qib Qh8 Qcy QN QT QJ Qaf Qay QU Qaa QY Qbc.
Import QbbU QN4 QaD Qaj Qbq.
Import QbjE QGt Qdg Qbp Qcz.
Import QSq QaRI QaJ QaR Qys Qam QZ QaA Qau Qah.
Import Qid QHh QagY QaT QaL Qgu QwR Qh2 QAh.
Import QbY Qac QvG QVD QyJ QPm QcR.
Import QkD QdK Qw4 QeT.
Import QdH Qb6u QdHm.
Open Scope N_scope.
Lemma timed_account_calls {F} lower root (s:state 64 F) P:
code s=guest_table ->timed_calls lower root s P (listed_builder_call withdrawal_account_changes) ->
timed_calls lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold listed_builder_call in Reader;apply existsb_exists in Reader as(name & In & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name [strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:state_frame fin=state_frame en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item);exact(pure_frame (function_body guestFn_htab_item) eq_refl en fin _ (path_code _ _ C _ _ Visit) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_memeq);exact(comparison_preserves_frame en fin _ (path_code _ _ C _ _ Visit) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq);exact(pure_frame (function_body guestFn_u256_eq) eq_refl en fin _ (path_code _ _ C _ _ Visit) Ev).
Qed.

Theorem withdrawal_timed_scan input ctxt s0 k body en b first mid w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached system_incorporate_call en builder_incorporation_call b ->
state_frame b=state_frame en ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first ->
state_frame first=state_frame b ->
evaluate(While outer_guard account_scan_body,first)=(None,mid) ->lower<=clock mid ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
withdrawal_scan_catalog en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
withdrawal_empty_outer mid /\
active_block_transaction_tables mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Loop Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).

pose proof(path_code _ _ C _ _ B)as Cb.


pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(row_binding_member en tx tx_rows fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:leaf_table_slot b tx 16(table_address item))by(change(leaf_table_slot(state_frame b)tx 16(table_address item));rewrite B0;exact Slot).
assert(Peer:account_write_member en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
destruct(withdrawal_key_at_merge en bo arr idx w W
(initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(block_key_address bs))in KeyLow.
change(w2n(block_key_address bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
active_block_transaction_tables y bs pl rows n bo arr tx log builder /\pinned_sources y tx pins /\
account_write_member y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog). }
assert(Step:timed_frame lower builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Time Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_timed_frame lower account_scan_body x Q Cx (fun _=>false) account_scan_writer (timed_account_calls lower _ x Q Cx _) ltac:(intros q X;discriminate X) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Time Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime (Gu & Pu & Present & Cell & Current).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\directory_growth h parts records zones more rs zs /\
catalog_directory result top directory more rs zs /\catalog_table_snapshot result top bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables result bs pl rows n bo arr tx log builder /\
separated_builder_index result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory result a=memory u a) /\retains_account_write u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(catalog_indexed_get_code u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(separated_builder_index_active u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
destruct(timed_index_change input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
refine(catalog_indexed_vector_transfer start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions). }
pose proof(timed_frame_loop lower builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Cut Start)as Out.
destruct Out as(Gm & Pins & _ & Value & _).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
exact(conj Empty Gm).
Qed.
End QcHr.

Module QaMl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qbz QbY Qpc Qh2 QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import Qaph QavO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Ltac dec_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(dec_head _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem withdrawal_prep_origin {F}(inc st:state 64 F):
code inc=guest_table ->reached system_incorporate_call inc prep_storage_scan st ->
exists b first z outer,reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\reached builder_incorporation_call b (While outer_guard account_scan_body) first /\state_frame first=state_frame b /\
evaluate(While outer_guard account_scan_body,first)=(None,z) /\eval z outer_table_arg=Some outer /\st=set_var (strlit "outer") outer z /\reached builder_incorporation_call b storage_outer_tail z.
Proof.
intros Ci Path;destruct site_marks as(_ & N1 & N2).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(prep_storage_scan=system_incorporate_call)in E;rewrite <-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_prep t st q (none_code _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(prep_storage_scan=builder_incorporation_call)in E;rewrite <-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=function_body guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached builder_incorporation_call b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:state_frame first=state_frame b)by reflexivity.
assert(Cf:code first=guest_table)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2 (seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(no_prep _ _ _ Cf loop_scope In5). }
destruct(dec_head _ _ _ _ _ _ _ In5)as[(E & _)|(outer & Vo & _ & In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=guest_table)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e & r & Sp & Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_ & E)|[In7|(w & Ew & In7)]].
- exact E.
- destruct(assign_head _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite <-Sp in In7;exact(no_prep _ _ _ (none_code _ (set_var(strlit "outer")outer z) _ Cz Ew) Xr In7). }
exists b,first,z,outer;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|split;[exact Same|refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Ez));exact Enter2]]]]]]].
Qed.
Local Ltac scan_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(dec_head _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem withdrawal_scan_origin {F}(inc st:state 64 F):
code inc=guest_table ->reached system_incorporate_call inc builder_storage_scan st ->
exists b first z,reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\reached builder_incorporation_call b (While outer_guard account_scan_body) first /\state_frame first=state_frame b /\
evaluate(While outer_guard account_scan_body,first)=(None,z) /\reached builder_incorporation_call b storage_outer_tail z /\reached storage_outer_tail z builder_storage_scan st.
Proof.
intros Ci Path;destruct scan_site_marks as(_ & N1 & N2).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(builder_storage_scan=system_incorporate_call)in E;rewrite <-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct scan_incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_scan t st q (none_code _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(builder_storage_scan=builder_incorporation_call)in E;rewrite <-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=function_body guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached builder_incorporation_call b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:state_frame first=state_frame b)by reflexivity.
assert(Cf:code first=guest_table)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2 (seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(no_scan _ _ _ Cf scan_loop_scope In5). }
exists b,first,z;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]].
- refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QaMl.

Module QaPx.
Import Qba.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qbv.
Import Parameters.
Import Qbb Qbr QG Qau QQ Qa1.
Import Qaa QaV Qcz.
Import SourceSemantics.
Import Qab Qak.
Import lemmas.
Import Qav QY Qap.
Import QaA.
Import Qdr.
Import Qb2.
Import Qcd.
Import alignment.
Import Qfx.
Import extra.
Import option.
Import QbZ Qas.
Import QoG.
Import asm.
Import list.
Import alist.
Import Qcb Qhe.
Import ffi.


Import QFO.
Import QfL.
Import QCg.

Import QgA.

Import QLQ.
Import QUC.
Import QcR.
Import QVI.
Import QVs.
Import Qn5.
Import QPm.
Import QWp.
Import QSf Qd4.
Import QH3 QWq Qa9 QaXi.
Import Qpv QV1.
Import QUZ.
Import QMJ.

Import QWT.


Import QK4 QVu QRJ QRC QVV QHg.
Import QXg QWS Qhe Qfl QXJ.
Import QS5 QdY QtK Qqn Qb3 Qao Qcj Qab QaP QaY QdW Qdr Qdu Qcw QnA Qac QMe Qbx Qcz Qbc QcV QdM Qc4.
Import Qkt QfS Qbe Qlg Qho QaG.
Import Qsm QT Qah QU QbZ Qap QlX QQ Qaf QcC QJ QN Qdh Qi6 Qau.
Import Qfk Qys Qar Qam Qcq QbW QbJ QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx QeD Qm8 QaX Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QcA QmJ QbT Qbd QhY Qae Qlf Qrh QtA Qsw QaN Qcx QxE Qp4 Qso QXK QXW QjM Qbr.
Import HostMemory.
Import QLK QWH QMo.

Import QdH QoG Qds QK4.
Import QXB QUr QWY Qgo Qd1 Qh3 Qbi.


Import QRh Qaph.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


Import QaOB QbgG Ql9 QaF5 QcHr QavO QHh QaMl Qaa QXY QhQ Qbz QbY Qh2 QbJ Qqn QaMi Qan Qid QAh QGt Qaqr QHg.
Local Opaque evaluate.
Theorem wd_exit input ctxt s0 k high u inc b first mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start high ->saved_pair_words QG.entry_call start high ->
payment_seeds start high ->later_transaction_returns start(high+1) ->
reached QG.entry_call start wb u ->reached wb u system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first ->
state_frame first=state_frame b ->evaluate(While outer_guard account_scan_body,first)=(None,mid) -> high+1<=clock mid ->
withdrawal_empty_outer mid /\ exists bs pl rows n bo arr tx log builder,active_block_transaction_tables mid bs pl rows n bo arr tx log builder.
Proof.
intros D start U0 P0 Seeds Txs At Path Build Frame Visit Entry Loop Cut.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(path_clock_bound _ _ _ _ Visit)as T2;pose proof(path_clock_bound _ _ _ _ Build)as T3.
pose proof(path_clock_bound _ _ _ _ Path)as T4.
destruct withdraw_once as(Once & Lex & Mark & Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
destruct(block_call_site start u _ _ _ Once Lex Mark C At)as(bb & caller & args & ls & rt & Rb & R & Site & Enter & ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(history_crossed_at bb (strlit "process_withdrawals") withdrawal_stmt caller args eq_refl R Site)as(z1 & v1 & h & t0 & E1 & V & E2 & E3 & Lh & Lt & R1).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ R1))as T5.
destruct(history_done_at input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo & arr & pl & rows & n & bs & cell & nib & Pl & Bs & Cat & Ch & Done).
destruct(later_counted input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")withdrawal_stmt caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs & Ms & Pls & Nu & Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1 & _ & _ & _ & _ & Sw & Low & Sp & _) & _) _ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached withdrawal_stmt caller wb (set_locals ls(dec_clock caller))).
{ unfold calls_here in Site;cbn in Site;destruct Site as(_ & <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(reached_withdrawal_merge input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs
(reached_trans _ _ _ _ _ _ Ent Path) ltac:(lia) Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)
as(s & idx & w & buf & pins & directory & floor & Root & To & Eq & W & [KB _ _ Arr Al Hi _] & Group & Pin & Off & Catalog & Nib & NibFloor & SpongeFloor).
destruct(withdrawal_timed_scan input ctxt s0 k s inc b first mid w pl rows n bo arr idx buf cell pins nib high directory floor
D Root To W KB Arr Al Hi Sw ltac:(rewrite Eq;exact Low) Nib NibC Off U0 P0 Build Frame Visit Entry Loop ltac:(lia) Group Pin Catalog NibFloor SpongeFloor)as(E & G).
split;[exact E|do 9 eexists;exact G].
Qed.
End QaPx.

Module QaPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qbz QbY Qpc Qh2 QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import Qaph QavO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaF5 QaMl QPm QatN.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Example wd_prep_cut:
forallb(cut_entry inc_mark prep_mark below_prep)(functions guestAst)=true /\
before_cut inc_mark prep_mark below_prep wb=true /\
before_cut inc_mark prep_mark below_prep prep_storage_scan=false /\
guest_sites inc_mark wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_scan_cut:
forallb(cut_entry inc_mark scan_mark below_prep)(functions guestAst)=true /\
before_cut inc_mark scan_mark below_prep wb=true /\
before_cut inc_mark scan_mark below_prep builder_storage_scan=false /\
guest_sites inc_mark wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaPy.

Module QaPz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qib Qh8 Qcy QN QT QJ Qaf Qay QAh QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbbU QN4 QaD Qys Qaj Qbq.
Import QbjE QGt QeT Qdg Qau Qbp Qcz.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QSq QaRI QaJ QaR Qys Qam QZ QaA Qau Qah.
Import Qid QHh QagY QaT QaL Qgu QwR Qh2 QAh.
Import Qac.
Import Qaph QQ QbJ QawZ Qd4 Qar Qbe QbK QaH Qa2 QaX QcE.
Lemma from_return_only {F}(s t:state 64 F) e q:reached (panLang.Return e) s q t ->q=panLang.Return e /\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque guest_table evaluate.
Lemma withdrawal_outer_bound {F}(z:state 64 F) outer bs pl rows n bo arr tx log builder:
withdrawal_empty_outer z ->active_block_transaction_tables z bs pl rows n bo arr tx log builder ->eval z outer_table_arg=Some outer ->
bounded_count_at (set_var (strlit "outer") outer z) (strlit "outer") 0.
Proof.
intros M(hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _ & (Items & _) & _) V.
destruct(row_binding_member z tx tx_rows fresh (Build_record_table 32 20 24 8) Rows ltac:(cbn;tauto))as(pre & r & post & Is & Row).
assert(Rdy:instance_ready z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct Row as((_ & Cell) & _).
destruct M as(tx0 & tab & T0 & (_ & Sl) & Zero).
rewrite Ts in T0;injection T0 as <-.
change(gas_cell z tx 32=Word(table_address r)) in Cell;rewrite Cell in Sl;injection Sl as <-.
destruct Rdy as(_ & _ & _ & _ & _ & _ & _ & _ & Cases).
assert(Slot:leaf_table_slot z (table_address r) 24 (n2w 0)).
{ split;[|exact Zero]. destruct Cases as[(Lay & _)|(pos & next & (( (Lay & _) & _) & _))];
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dom & _) & _);exact Dom. }
assert(Out:outer=ValWord(table_address r)).
{ unfold outer_table_arg in V;cbn [eval extra.OPT_MMAP] in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _) in V;[|discriminate V];unfold gas_cell in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as <-;reflexivity. }
subst outer;exists(table_address r),(n2w 0);split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|vm_compute;exact (N.le_refl 0)].
Qed.

Lemma stopped_loop {F} (s t:state 64 F) g p q:
eval s g=Some(ValWord(n2w 0)) ->reached(While g p)s q t ->q=While g p.
Proof.
intros Zero Path. enough (q=While g p /\ t=s) by tauto.
induction Path as[|a v c u Path IH Step];[auto|].
destruct IH as[-> ->];inversion Step;subst;match goal with H:eval s g=Some(ValWord ?w) |- _ =>
first [constr_eq H Zero;fail 1| rewrite Zero in H;injection H as <-;contradiction] end.
Qed.
Lemma no_withdrawal_inner {F}(s t:state 64 F):
withdrawal_empty_outer s ->reached storage_outer_tail s builder_storage_scan t ->False.
Proof.
intros (tx & tab & Ts & Slot & Count) Run;rewrite storage_tail_shape in Run.
destruct(dec_head _ _ _ _ _ _ _ Run)as[(E & _)|(v & Read & _ & Prep)];[discriminate E|].
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(field_load_value s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-.
rewrite prep_shape in Prep.
destruct(seq_head _ _ _ _ _ Prep)as[(E & _)|[At|(mid & AssignCap & Tail)]];[discriminate E|apply assign_head in At as(E & _);discriminate E|].
rewrite evaluate_eqn in AssignCap;cbn [set_outer_count evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold table_length_arg in LoadedValue;cbn[eval]in LoadedValue;rewrite(increment_eval _ _ _ (n2w 24) O)in LoadedValue.
change(mem_load One (tab+n2w 24)%w (memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
destruct(seq_head _ _ _ _ _ Tail)as[(E & _)|[At|(last & Reset & Finish)]];[discriminate E|apply assign_head in At as(E & _);discriminate E|].
destruct(seq_head _ _ _ _ _ Finish)as[(E & _)|[At|(x & _ & End)]];[discriminate E| |apply from_return_only in End as(E & _);discriminate E].
assert(Zero:eval last outer_guard=Some(ValWord(n2w 0))).
{ rewrite evaluate_eqn in Reset;cbn[reset_outer_index evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as <-|discriminate Reset].
cbn[outer_guard QaHQ.table_guard eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(stopped_loop _ _ _ _ _ Zero At)as Eq;discriminate Eq.
Qed.
End QaPz.

Module QaRl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qbz QbY Qpc Qh2 QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import Qaph QavO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qaq8 QaF5 QPm QatN QvG.
Import lemmas.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Definition wd_m(p:prog 64):bool:=match p with
| Seq (panLang.Call _ f [panLang.Load _ (Op _ [Var Global g;panLang.Const k]);_]) _=>bool_decide(f=strlit "htab_union_into" /\ g=strlit "bs" /\ k=n2w 24)
| _=>false end.
Definition wd_sub f:=negb(bool_decide(f=strlit "merge_tx_into_block")) && negb(bool_decide(f=strlit "incorporate_tx_into_block")) && below_inc f.
Example wd_merge_cut:
forallb(cut_entry inc_mark wd_m wd_sub)(functions guestAst)=true /\
before_cut inc_mark wd_m wd_sub wb=true /\
before_cut inc_mark wd_m wd_sub merge_program=false /\
forallb(excluded_entry wd_m wd_sub)(functions guestAst)=true /\
excludes_site wd_m wd_sub builder_incorporation_call=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Import Qmx.
Example wd_inside:exists left right,merge_program=Seq left right /\excludes_site wd_m wd_sub left=true /\excludes_site wd_m wd_sub right=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;split;reflexivity]. Qed.
Theorem wd_enter_merge {F}(inc st:state 64 F):
code inc=guest_table ->reached system_incorporate_call inc merge_program st ->
exists b t,reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\evaluate(builder_incorporation_call,b)=(None,t) /\
state_frame st=state_frame t /\clock st<=clock t.
Proof.
intros Ci Path;destruct wd_merge_cut as(_ & _ & _ & Closed & No).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)];[discriminate E|].
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
assert(Mark:wd_m merge_program=true)by reflexivity.
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
- rewrite E in Mark;discriminate Mark.
- pose proof(excluded_reach _ _ Closed _ _ _ _ Cb No In3);congruence.
- exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|]]].
pose proof(none_code _ _ _ Cb Et)as Ct.
destruct(seq_head _ _ _ _ _ Later)as[(E & _)|[Next|(last & El & End)]].
+ rewrite E in Mark;discriminate Mark.
+ destruct(discard_head _ _ _ _ _ Next)as[(E & _)|(p & ls' & rt' & (vals & _ & Look & _) & Edge)];[discriminate E|].
assert(Ep:p=merge_program).
{ unfold lookup_code in Look;rewrite Ct,merge_root_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _;reflexivity|discriminate Look]. }
assert(Ce:code(set_locals ls'(dec_clock t))=guest_table)by exact Ct.
destruct wd_inside as(l & r & Eq & X & Y).
rewrite Ep in Edge;rewrite Eq in Edge at 1.
destruct(seq_head _ _ _ _ _ Edge)as[(_ & ->)|[Left|(m & Run & Right)]].
* split;[reflexivity|cbn[set_locals dec_clock set_clock clock];lia].
* pose proof(excluded_reach _ _ Closed _ _ _ _ Ce X Left);congruence.
* pose proof(excluded_reach _ _ Closed _ _ _ _ (none_code _ _ _ Ce Run) Y Right);congruence.
+ pose proof(excluded_reach _ _ Closed (panLang.Return(panLang.Const(n2w 0))) _ _ _ (none_code _ _ _ Ct El) eq_refl End);congruence.
Qed.
End QaRl.

Module QdHn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qib Qh8 Qcy QN QT QJ Qaf Qay QAh QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbbU QN4 QaD Qys Qaj Qbq.
Import QbjE QGt QeT Qdg Qau Qbp Qcz.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QSq QaRI QaJ QaR Qys Qam QZ QaA Qau Qah.
Import Qid QHh QagY QaT QaL Qgu QwR Qh2 QAh.
Import Qac.
Import Qaph QQ QbJ QawZ Qd4 Qar Qbe QbK QaH Qa2 QaX QcE.
Lemma from_return_only {F}(s t:state 64 F) e q:reached (panLang.Return e) s q t ->q=panLang.Return e /\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque guest_table evaluate.

Import QqH Qaz QfS Qbd QbT QaH Qb2 Qe0 QSQ.
 
Definition key_end_anchor (bs:word 64):word 64:=n2w(w2n(block_key_address bs)-64).
Theorem withdrawal_top {F}(s:state 64 F) bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
exists hp old fresh,top_state s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)
bs tx (key_end_anchor bs) old fresh /\ List.Forall2(represents_block_row s tx)tx_rows fresh /\
(forall r,List.In r fresh ->instance_ready s hp r).
Proof.
intros(hp & old & fresh & Ptr & Al & Lim & _ & _ & Bs & Ts & Old & Tx & Nd & Group & Fit).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
assert(Key:owns (block_key_address bs) 64)by(left;right;right;right;left;left;left;split;reflexivity).
destruct(Fit _ _ Key)as(Lo & _ & Hi).
assert(End:w2n(key_end_anchor bs)+128=w2n(block_key_address bs)+64).
{ unfold key_end_anchor;rewrite w2n_n2w,N.mod_small;[lia|change(w2n(block_key_address bs)-64<2^64);pose proof(w2n_lt (block_key_address bs))as Bound;change(w2n(block_key_address bs)<2^64)in Bound;lia]. }
exists hp,old,fresh;split.
2:{ split;[exact Tx|intros r R;apply(proj1(proj1 Group r (List.in_or_app _ _ _ (or_intror R))))]. }
unfold top_state;split;[exact Ptr|];split;[exact Al|];split;[exact Lim|];split;[exact Bs|];split;[exact Ts|];split;[exact Old|].
split.
- intros spec In;destruct(row_binding_member s tx tx_rows fresh spec Tx In)as(pre & r & post & Is & Row).
exists r;split;[rewrite Is;apply List.in_or_app;right;left;reflexivity|exact Row].
- split;[intros r R;apply(proj1(proj1 Group r (List.in_or_app _ _ _ (or_introl R))))|].
split;[exact(seed_runtime_group s hp owns _ Group)|];split;[exact Nd|];split.
+ intros q In b len c k (-> & ->) Seg;unfold receipt_region_size;rewrite End.
replace(w2n(block_key_address bs)+64-w2n(block_key_address bs))with 64 by lia.
exact(proj2(proj1 Group q In)_ _ _ _ Key Seg).
+ split;[exact Fit|];split;[exact Lo|];split;[lia|];split;[lia|].
split;[left;left|right];split;reflexivity.
Qed.
End QdHn.

Module QdHo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qib Qh8 Qcy QN QT QJ Qaf Qay QAh QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbbU QN4 QaD Qys Qaj Qbq.
Import QGt Qaq8.
Definition outer_cap(p:prog 64):bool:=match p with
|Dec k _ (panLang.Load One(Op _ [Var Local j;_])) _=>bool_decide(k=strlit "cap" /\j=strlit "outer")
|_=>false end.
Example outer_cap_closed:forallb(excluded_entry outer_cap merge_helper)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Selected.
Variable site:prog 64.
Hypothesis selected:outer_cap site=true.
Lemma wd_cap_past_union {F}(s dest:state 64 F)p q:reached(Seq p q)s site dest ->
code s=guest_table ->excludes_site outer_cap merge_helper p=true ->exists t,reached(Seq p q)s q t /\reached q t site dest.
Proof.
intros R C Closed;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[exfalso;pose proof selected as Mark;rewrite <-Bad in Mark;discriminate Mark|].
inversion E;subst.
- pose proof(excluded_reach _ _ outer_cap_closed _ _ _ _ C Closed Rest)as Bad;rewrite selected in Bad;discriminate Bad.
- exists t;split;[eapply reached_child;[apply reached_root|exact E]|exact Rest].
Qed.
Lemma wd_cap_decl_tail {F}(s dest:state 64 F) name sh e q:reached(Dec name sh e q)s site dest -> outer_cap(Dec name sh e q)=false ->
exists v,eval s e=Some v /\reached q (set_var name v s)site dest.
Proof.
intros R No;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[exfalso;pose proof selected as Mark;rewrite <-Bad,No in Mark;discriminate Mark|].
inversion E;subst;eauto.
Qed.
Theorem wd_cap_empty {F}(s dest:state 64 F):
code s=guest_table ->(forall st,reached body s outer_stage st ->withdrawal_empty_outer st) ->
site=merge_stage ->reached body s site dest ->forall cap,eval dest(panLang.Load One(Op asm.Add[Var Local(strlit "outer");panLang.Const(n2w 24)]))=Some cap ->cap=ValWord(n2w 0).
Proof.
intros C Zero Same R;assert(Start:reached body s body s)by(apply reached_root).
do 5(let middle:=fresh "middle" in destruct(wd_cap_past_union _ _ _ _ R (path_code _ _ C _ _ Start) eq_refl)as(middle & To & Rest);
pose proof(reached_trans _ _ _ _ _ _ Start To)as Next;clear R To Start;rename Next into Start,Rest into R).
destruct(Zero _ Start)as(ts & tab & Ts & Slot & Count).
destruct(wd_cap_decl_tail _ _ _ _ _ _ R eq_refl)as(v & Read & A).
lazymatch type of Start with reached _ _ _ ?st=>change(eval st(field_load "ts" 32)=Some v)in Read end.
rewrite(field_load_value _ "ts" ts 32 tab Ts Slot)in Read;injection Read as <-.
destruct(wd_cap_decl_tail _ _ _ _ _ _ A eq_refl)as(b & _ & B).
intros cap LoadedValue.
rewrite Same in B.
destruct(reach_first _ _ _ _ B)as[(_ & <-)|(piece & u & E & Into)].
2:{ exfalso;pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) E)as Visit.
assert(Cu:code u=guest_table)by(eapply path_code;[|exact Visit];exact(path_code _ _ C _ _ Start)).
inversion E;subst;lazymatch type of Into with reached ?p _ _ _=>pose proof(excluded_reach _ _ outer_cap_closed p _ _ _ Cu eq_refl Into)as Bad;discriminate Bad end. }
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with has_word ?st _ _=>change(mem_load One (tab+(n2w 24+n2w 0))%w (memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
reflexivity.
Qed.
End Selected.
Theorem wd_cap_zero {F}(s:state 64 F):
code s=guest_table ->(forall st,reached body s outer_stage st ->withdrawal_empty_outer st) ->outer_entries s 0.
Proof.
intros C Zero u v R Read;exists(n2w 0);split;[exact(wd_cap_empty merge_stage eq_refl s u C Zero eq_refl R v Read)|reflexivity].
Qed.
End QdHo.

Module QdHp.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn1 QkO Qaf3 Qm8 QJM QbZ Qme Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGq Qb3 Qac Qae QQj QhZ.
Import QFV Qc4 Qet Qb1 Qkt Qaz QeH QfS Qa5 Q0l QN QT.
Import QuE QoC Qso QMd Qi6 QcC QEK QlX Qs7 Qdz QaZ Qkv Qcz Qtg QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFw QaY Qbg Qav Qak.
Import QL7 Qkt QaX Qg5.
Import QvG Qbz Qm8 QbY.
Import Qag Qcc QK1.
Import QoA QbW QbK QbG Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar Qaf3 QfS QU QJ Qau QdK QeT Qdg.
Import alignment.
Import Qaup Q0K QNs QaH.
Import Qbp QK1 QoA.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import Qgd QfE QbY.
Import Qaa QjC Qj9 Qka QhF QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfq QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK.
Import Qkh Qki.
Import QY QaD.

Import Qbx Qg4 Qa0.
Import Qll Qam QbG QqN.
Import Qqh.
Import QQi QPZ QaRB QjN Qib QiS Qh9 Qaj Qe6.
Import QRs.
Import QaST Qnj Qbe QuG QCN QaR Qah Qbb Qdc Qaup Qbj QaX Qar Qa3 QaJ QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QqH Qbfy Qa5M QaWB QaeZ QatQ.
Import Qakj QajC QTN QN4 Qqh QqN QeT Qbn QamS Qai2 QCn.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qaaz QaWC Qj1 Qlw QbI.

Import QbbX.

Import Qaok QGt QbTd QZ QbjE.
Theorem wd_union_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec ow:
mapped initial ->reached QG.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
top_state s hp owns bs ts arr old others ->(gas_cell s ts 32=panSem.Word ow /\gas_cell s ow 24=panSem.Word(n2w 0)) ->
evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others /\(gas_cell t ts 32=panSem.Word ow /\gas_cell t ow 24=panSem.Word(n2w 0)).
Proof.
intros M At Ib Ob It Ot Wd Off T(Co & Zero) Run.
destruct(top_union_step_frame initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).

set(peers:=pre++post++others).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++replace_arrays dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others peers ts 72 32 T OT ltac:(lia)Keep);exact Co|].
pose proof(row_header_fit s hp qt (proj1(proj1 Grp qt(List.in_or_app _ _ _(or_intror Iqt)))))as(_ & Bound).
rewrite <-Aqt in Zero|-*;unfold gas_cell in Zero|-*.
erewrite Keep;[exact Zero|right;exists qt;split;[unfold peers;rewrite !List.in_app_iff;tauto|exact(header_segment qt)]|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import QdHo Qaq8 Qbc Qay.
Theorem wd_union_zero {F}(initial x:state 64 F)hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial merge_program x ->top_state x hp owns bs ts arr old others ->
withdrawal_empty_outer x ->outer_entries x 0.
Proof.
intros M A0 T0 (ts' & ow & Ts' & (Dom & Ptr) & Zero).
pose proof T0 as(_ & _ & _ & _ & Ts & _);rewrite Ts in Ts';injection Ts' as <-.
assert(F0:gas_cell x ts 32=panSem.Word ow /\gas_cell x ow 24=panSem.Word(n2w 0))by auto.
apply wd_cap_zero;[exact(path_code _ _ (proj1 M) _ _ A0)|].
intros dest D0.
destruct(reached_outer_prefix _ _ _ _ D0 (path_code _ _ (proj1 M) _ _ A0) eq_refl)as(u1 & R1 & To1 & D1).
assert(V1:reached QG.entry_call initial (direct_union 24) x)by(eapply reached_child;[exact A0|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32) ow
M V1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T0 F0 R1)as(h1 & o1 & L1 & T1 & F1).
pose proof(reached_trans _ _ _ _ _ _ A0 To1)as A1.
destruct(reached_outer_prefix _ _ _ _ D1 (path_code _ _ (proj1 M) _ _ A1) eq_refl)as(u2 & R2 & To2 & D2).
assert(V2:reached QG.entry_call initial (direct_union 8) u1)by(eapply reached_child;[exact A1|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32) ow
M V2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T1 F1 R2)as(h2 & o2 & L2 & T2 & F2).
pose proof(reached_trans _ _ _ _ _ _ A1 To2)as A2.
destruct(reached_outer_prefix _ _ _ _ D2 (path_code _ _ (proj1 M) _ _ A2) eq_refl)as(u3 & R3 & To3 & D3).
assert(V3:reached QG.entry_call initial (direct_union 40) u2)by(eapply reached_child;[exact A2|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8) ow
M V3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T2 F2 R3)as(h3 & o3 & L3 & T3 & F3).
pose proof(reached_trans _ _ _ _ _ _ A2 To3)as A3.
destruct(reached_outer_prefix _ _ _ _ D3 (path_code _ _ (proj1 M) _ _ A3) eq_refl)as(u4 & R4 & To4 & D4).
assert(V4:reached QG.entry_call initial (direct_union 16) u3)by(eapply reached_child;[exact A3|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32) ow
M V4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T3 F3 R4)as(h4 & o4 & L4 & T4 & F4).
pose proof(reached_trans _ _ _ _ _ _ A3 To4)as A4.
destruct(reached_outer_prefix _ _ _ _ D4 (path_code _ _ (proj1 M) _ _ A4) eq_refl)as(u5 & R5 & To5 & D5).
assert(V5:reached QG.entry_call initial (direct_union 48) u4)by(eapply reached_child;[exact A4|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8) ow
M V5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T4 F4 R5)as(h5 & o5 & L5 & T5 & F5).
pose proof(reached_trans _ _ _ _ _ _ A4 To5)as A5.
destruct(reach_first _ _ _ _ D5)as[(_ & <-)|(p & u & E & Rest)].
- exists ts,ow;split;[exact(proj1(proj2(proj2(proj2(proj2 T5)))))|].
split;[split;[rewrite(reached_domain _ _ _ _ (reached_trans _ _ _ _ _ _ To1 (reached_trans _ _ _ _ _ _ To2 (reached_trans _ _ _ _ _ _ To3 (reached_trans _ _ _ _ _ _ To4 To5)))));exact Dom|exact(proj1 F5)]|exact(proj2 F5)].
- inversion E;subst;pose proof(excluded_reach _ _ (proj1 storage_decl_checks) _ _ _ _ (path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ A5 E)) (proj2 storage_decl_checks) Rest)as Bad;discriminate Bad.
Qed.
End QdHp.

Module QaRm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qib Qh8 Qcy QN QT QJ Qaf Qay QAh QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbbU QN4 QaD Qys Qaj Qbq.
Import QbjE QGt QeT Qdg Qau Qbp Qcz.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QSq QaRI QaJ QaR Qys Qam QZ QaA Qau Qah.
Import Qid QHh QagY QaT QaL Qgu QwR Qh2 QAh.
Import Qac.
Import Qaph QQ QbJ QawZ Qd4 Qar Qbe QbK QaH Qa2 QaX QcE.

Local Opaque guest_table evaluate.

Import QqH Qaz QfS Qbd QbT QaH Qb2 Qe0 QSQ.
Import QdHn QdHp Qaq8 QbTo QG Qf4 Qab.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:
mapped initial ->reached QG.entry_call initial merge_program x ->
active_block_transaction_tables x bs pl rows n bo arr tx log builder ->withdrawal_empty_outer x ->
work_at x merge_program 812197114648575819775.
Proof.
intros M A Tables Empty.
destruct(withdrawal_top x bs pl rows n bo arr tx log builder Tables)as(hp & old & fresh & Top & _).
pose proof(wd_union_zero initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(direct_union_sites initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(merge_counted_work x 3145727 0 (path_mapped _ _ _ _ M A) ltac:(vm_compute;reflexivity) Sites Zero).
Qed.
End QaRm.

Module Qc31.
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
Import Qaj QaD Qcf QQB Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QU QY QsB QcR Qbt Qac QaM Qau QaY Qaum Qbx Qcs QER QaL Qcz QaA QaZ Qod QaE QaG Qae QaI Quw QBA Qos QaDd Qar QoH Qbj Qa2 QbX QaV Qay Qan Qck QiL Qao5 ProtectedGlobal Qah QnX Qa4m QaOW QaRL QaN0 QaF QaO Qab Qbm.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa QFC QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaci.
Import QFv QaV6 Qap9 QyE QaLK QPy Q0Y Q2c QaU8 QaPu Qaeo QaEP QaV7 Qvt QDl Qwv Qyj QHt.
Open Scope N_scope.
Import Qb3 Qhh QaEP QaZ3 QaIl QwY Qbs QHt Qaa QdG QvK QFC QQ4 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXj QiL Qa4n QaE QaN0 QaOW QaRL ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNi.
Import QbQ QaA Qxh.
Import QaFD Qays.

Import QaNj.
Import QauB Q7W Q0L QL1 Qcg QbR QcB Qay QgU QaN QG.
Import Qtd QaFF.
Import QCn Qbn QMR QqN Qfx QaL Qa9g Qaj QZ.

Import QHr Qxo QtU Qf4 Qi4 QL4 Qd0 Qcs QaM QaOK QdQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadR QqN Qys QaFx QMR.
Theorem wd_destroy {F}(s:state 64 F) bo arr idx w addr:
mapped s ->withdrawal_tables s bo arr idx w ->has_word s(strlit "addr")addr ->
Qf4.work_at s (function_body guestFn_destroy_storage) 8000000000000.
Proof.
intros M W A.
destruct(withdrawal_tables_empty _ _ _ _ _ W)as(tx & tab & Ts & (_ & Slot) & Root).
apply(counted_destroy_work s 0 M);[|vm_compute;reflexivity].
exists tx,tab,addr;exact(conj Ts(conj Slot(conj A(or_introl Root)))).
Qed.
End Qc31.

Module Qb6B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qc31 Qaph QPr Qajq Qaae Qay Qaf Qaa Qdb Qf4.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Definition wd_allow f:=in_list commit_family f &&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
Example wd_closed:forallb(excluded_entry destroy_mark wd_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_no {F} p(s t:state 64 F):code s=guest_table ->excludes_site destroy_mark wd_allow p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(excluded_reach _ _ wd_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Theorem wd_commit {F}(s e:state 64 F)bo arr idx w addr val:
mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
reached commit s clear_storage e ->
Qf4.work_at e clear_storage 8000000000000.
Proof.
intros M S Lo Hi A V Run.
destruct(commit_destroy_address _ _ (proj1 M) Run)as(key & Key).
refine(wd_destroy e bo arr idx w key (path_mapped _ _ _ _ M Run) _ Key).
destruct(seq_head _ _ _ _ _ Run)as[(Bad & _)|[Lft|(u & Write & Rest)]];[discriminate Bad|avoid_wd (proj1 M) Lft|].
pose proof(set_account_call_tables s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached (DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0) _ _ _ =>
destruct(step_call key0 sh0 f0 xs0 tail0 u destroy_mark clear_storage e ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Rest)
as[(body & ls & rt & Ent & At)|(pc & ls & sh & v & mid & (vs & Args & L & _) & Call & _ & _ & Tail)] end.
{ pose proof(Qdb.entry_body _ _ _ _ _ _ (proj1 Mu) Ent)as E;change(body=function_body guestFn_acct_is_empty)in E;subst body;avoid_wd (proj1 Mu) At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
set(b:=set_var (strlit "e") v(set_locals(locals u)mid))in Tail.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w u b Mem G D B U)).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad & _)|[Test|(z & E & Done)]];[discriminate Bad| |avoid_wd (proj1(mapped_preserved _ _ _ _ E Mb)) Done].
destruct(reached_step _ _ _ _ Test)as[(Bad & _)|(q & x & Edge & Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached (if ?cond then _ else _) _ _ _=>destruct cond;[|avoid_wd (proj1 Mb) Later] end.
destruct(discard_head _ _ _ _ _ Later)as[(Bad & _)|(body & ls1 & rt & Ent & At)];[discriminate Bad|].
pose proof(Qdb.entry_body _ _ _ _ _ _ (proj1 Mb) Ent)as Eq;change(body=function_body guestFn_destroy_account)in Eq;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad & _)|[First|(z & E & Done)]];[discriminate Bad| |avoid_wd (proj1(mapped_preserved _ (set_locals ls1(dec_clock b)) _ _ E Mb)) Done].
destruct(discard_head _ _ _ _ _ First)as[(Bad & _)|(bb & ls2 & rt2 & Ent2 & At2)];[discriminate Bad|].
destruct(destroy_binds (set_locals ls1(dec_clock b)) _ _ _ _ (proj1 Mb) Ent2)as(-> & _).
destruct(destroy_entry_only (set_locals ls2(dec_clock(set_locals ls1(dec_clock b)))) _ _ (proj1 Mb) At2 ltac:(vm_compute;reflexivity))as(_ & ->).
exact Up.
Qed.
End Qb6B.

Module QdHq.
Import QdO Qbvy Qas Qby.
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
Import QasH Qbp QaA QT Q0z QU QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import QaAJ Qbtm QbnI QaQU QaPU QaQP Qatt Qfk Qys Qai QG Qaf QbF Qak Qau QarG QY QZ Qaj Qfw QLQ Qtv QaI Qfx.
Import QUr.
Import QbnJ QbnK.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import QbwK Qb6B Qajq QPr QaBw Qalh QadR Qbk QLY Qan Qaae Qay Qdb Qaa Qf4 QaV.
Local Abbreviation getter:=(function_body guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F) addr:=
(forall en loaded value,reached credit_body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
forall x,reached credit_body s writer_commit x ->
exists en loaded value hp next,
reached credit_body s getter en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
has_word x(strlit "addr")addr /\has_word x(strlit "a")hp /\fresh_output loaded x hp next /\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in family_of credit_body.
Example wd_paths:
forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy wd_reach))(functions guestAst)=true /\
excludes_site destroy_mark(no_destroy wd_reach)credit_body=true /\
forallb(excluded_entry other_commit(in_list wd_reach))(functions guestAst)=true /\
excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->has_word s(strlit "addr")ca ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
wd_writer_ready s ca ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out
(reached_trans _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run (N.le_0_l _)). }
destruct wd_paths as(Cl & Cr & Sites & Root).
refine(cheap_through [strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qdb.entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qay.excluded_reach _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QayP.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros g z val V E Arg Get.
destruct(proj1(Read g z val V E Arg Get))as(ptr & aa & dd & ee & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Ready Pos x Ac)as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh & Frame).
set(u:=set_locals ls0(dec_clock x))in *.
assert(A:has_word u(strlit "addr")ca /\has_word u(strlit "a")hp).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn [extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(path_code _ _ (proj1 M) _ _ Ac),wd_call in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(tables_across_journal_frame z x bo arr idx w hp top (proj1(Read g z val Visit E Arg Get)) H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
apply (N.le_trans j 8000000000000);[|apply N.le_add_r].
exact(wd_commit u e bo arr idx w ca hp (path_mapped _ _ _ _ M At)
(tables_at_frame x u _ _ _ _ eq_refl After) Lo HiKey (proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdHq.

Module QaQu.
Import Qaqo QaGt QTT QgM Qao0.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qk6 QjH Qatz Qatk QWi Qahq Qavf QauT Qu2 QR5 Qjm QxY Qdd QT0 QEZ QfL Qas QT Qym QU QalX Qap QaU Qak QIo QQ QcZ Qtp Qp6 Qab Qai QJ Qde Qac Qag Qaqn QatB Qwa Qsq QGz Qpr Qaa QN Qam Qhr QG Qaz.
Import QaDy Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwu Qbr QaV Qaf.
Open Scope N_scope.
Import QH5 QzG Qar.
Import QJ QFL QGe QeM QdO Qapy Qaae Qawy QPr.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbH Qae.
Import QN.

Import QLY QaM.
Import QU QZ Qej QaBw QayP QaPM QasW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Qgt Qajq.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Definition account_reach:=Eval vm_compute in family_of commit++(strlit "modify_state_commit"::family_of(function_body guestFn_create_ether)).
Local Example commit_point_table:forallb(Qay.excluded_entry writer_point(in_list account_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_tail:writer_tail(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & _ & In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1 & s1 & E & Later)];[apply changed_copy_refl|exfalso].
pose proof(Qay.excluded_reach _ _ commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _ |-_=>exact(Qdb.entry_body _ _ _ _ _ _(proj1 M)H) end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
Qed.
Lemma store_tail off W e T:off+W<=56 ->(forall F(s:state 64 F)w,amount_shaped s ->eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->
writer_tail T ->writer_tail(Seq(Store(field off)e)T).
Proof.
intros Fit Width Tail F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & Run & In)].
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
- pose proof(changed_store s m hp off e W Fit Room Ptr(fun w=>Width F s w Shape)Run)as C.
refine(changed_copy_trans hp s m u C(Tail F m u hp(mapped_preserved _ _ _ _ Run M)_ Room _ In)).
+ unfold has_word;rewrite(copy_pointer _ _ _ C);exact Ptr.
+ destruct Shape as(A & B & D);split;[|split];intros v V;[rewrite(copy_amount _ _ _ C)in V;exact(A v V)|rewrite(copy_hash _ _ _ C)in V;exact(B v V)|rewrite(copy_names _ _ _ C)in V;exact(D v V)].
Qed.
Lemma flat_width(v:panSem.v 64)sh:shape_of v=sh ->sh=One \/sh=Comb[One;One;One;One] ->8*N.of_nat(length(flatten v))<=match sh with One=>8|_=>32 end.
Proof.
intros E K;assert(L:N.of_nat(length(flatten v))=size_of_shape sh).
{ rewrite<-LENGTH_length,<-E;apply length_flatten_eq_size_of_shape;rewrite E;destruct K as[->| ->];reflexivity. }
rewrite L;destruct K as[->| ->];vm_compute;discriminate.
Qed.
Lemma balance_tail:writer_tail(Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish)).
Proof.
refine(store_tail 8 32 _ _ ltac:(lia)_ finish_tail);intros F s w(A & _)E.
exact(flat_width w _(A w E)(or_intror eq_refl)).
Qed.
Lemma nonce_tail:writer_tail(Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish)).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_ finish_tail);intros F s w _ E.
cbn[eval extra.OPT_MMAP]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end;try(injection E as <-;cbn;lia).
Qed.
Lemma hash_tail:writer_tail(Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish)).
Proof.
refine(store_tail 48 8 _ _ ltac:(lia)_ finish_tail);intros F s w(_ & A & _)E.
exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma cleared_tail:writer_tail(Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish))).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_(store_tail 48 8 _ _ ltac:(lia)_ finish_tail)).
- intros F s w _ E;cbn[eval]in E;injection E as <-;cbn;lia.
- intros F s w(_ & _ & A)E;exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma nb_store {F}(s t:state 64 F)hp v:w2n hp+56<=2952790016 ->has_word s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
evaluate(Store(field 8)(Var Local(strlit "nb")),s)=(None,t) ->changed_copy hp s t.
Proof.
intros Room Ptr Nb Sh Run;refine(changed_store s t hp 8 _ 32 ltac:(lia)Room Ptr _ Run).
intros w E;change(FLOOKUP(locals s)(strlit "nb")=Some w)in E;rewrite Nb in E;injection E as <-;exact(flat_width v _ Sh(or_intror eq_refl)).
Qed.
Lemma create_tail:writer_tail(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b & ls & rt & En & In)|(b & ls & rt & v & m & En & Run & Sh & _ & In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qay.excluded_body _ _ commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=guest_table)by exact(proj1 M).
pose proof(Qay.excluded_reach _ _ commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs & _ & L & _);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=guest_table)by exact(proj1 M).
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in *.
assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2 & Run2 & I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E]. }
assert(Px:has_word x(strlit "a")hp)by(unfold has_word;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(finish_tail F m2 u hp(mapped_preserved _ _ _ _ Run2 Mx)_ Room _ I2)).
+ unfold has_word;rewrite(copy_pointer _ _ _ C3);exact Ptr.
+ destruct Shape as(A1 & B1 & D1);split;[|split];intros w V;[rewrite(copy_amount _ _ _ C3)in V;exact(A1 w V)|rewrite(copy_hash _ _ _ C3)in V;exact(B1 w V)|rewrite(copy_names _ _ _ C3)in V;exact(D1 w V)].
Qed.
 
Definition nonce_rest:prog 64:=Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish).
Example nonce_through:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy account_reach))(functions guestAst)=true /\
Qay.excludes_site destroy_mark(no_destroy account_reach)(writer_body nonce_rest)=true /\
forallb(Qay.excluded_entry other_commit(in_list account_reach))(functions guestAst)=true /\
Qay.excludes_site other_commit(in_list account_reach)(writer_body nonce_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition nonce_pinned_destroys cacheTag:=indexed_writer_destroys cacheTag nonce_rest account_reach (fun _=>false) nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through))).
Example nonce_body:function_body guestFn_increment_nonce=writer_body nonce_rest.
Proof. reflexivity. Qed.








Definition create_rest:prog 64:=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish)).
Example create_through:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy account_reach))(functions guestAst)=true /\
Qay.excludes_site destroy_mark(no_destroy account_reach)(writer_body create_rest)=true /\
forallb(Qay.excluded_entry other_commit(in_list account_reach))(functions guestAst)=true /\
Qay.excludes_site other_commit(in_list account_reach)(writer_body create_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example create_body:function_body guestFn_create_ether=writer_body create_rest.
Proof. reflexivity. Qed.
Definition code_rest:prog 64:=Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish).
Example code_through:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy account_reach))(functions guestAst)=true /\
Qay.excludes_site destroy_mark(no_destroy account_reach)(writer_body code_rest)=true /\
forallb(Qay.excluded_entry other_commit(in_list account_reach))(functions guestAst)=true /\
Qay.excludes_site other_commit(in_list account_reach)(writer_body code_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Definition cleared_rest:prog 64:=Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish)).
Example cleared_through:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy account_reach))(functions guestAst)=true /\
Qay.excludes_site destroy_mark(no_destroy account_reach)(writer_body cleared_rest)=true /\
forallb(Qay.excluded_entry other_commit(in_list account_reach))(functions guestAst)=true /\
Qay.excludes_site other_commit(in_list account_reach)(writer_body cleared_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaQu.

Module Qc32.
Import Qaqo QaGt QTT QgM Qao0.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qk6 QjH Qatz Qatk QWi Qahq Qavf QauT Qu2 QR5 Qjm QxY Qdd QT0 QEZ QfL Qas QT Qym QU QalX Qap QaU Qak QIo QQ QcZ Qtp Qp6 Qab Qai QJ Qde Qac Qag Qaqn QatB Qwa Qsq QGz Qpr Qaa QN Qam Qhr QG Qaz.
Import QaDy Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwu Qbr QaV Qaf.
Open Scope N_scope.
Import QH5 QzG Qar.
Import QJ QFL QGe QeM QdO Qapy Qaae Qawy QPr.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbH Qae.
Import QN.

Import QLY QaM.
Import QU QZ Qej QaBw QayP QaPM QasW.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Qgt Qajq.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QaQu.
 
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation copy:=(copy_local_account(strlit "a")).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition writer_tail_free(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->has_word s(strlit "a")hp ->w2n hp+56<=2952790016 ->
reached T s writer_commit u ->changed_copy hp s u.


Lemma finish_tail_free:writer_tail_free(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & _ & In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1 & s1 & E & Later)];[apply changed_copy_refl|exfalso].
pose proof(Qay.excluded_reach _ _ QaQu.commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _ |-_=>exact(Qdb.entry_body _ _ _ _ _ _(proj1 M)H) end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
Qed.
Lemma create_tail_free:writer_tail_free(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b & ls & rt & En & In)|(b & ls & rt & v & m & En & Run & Sh & _ & In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qay.excluded_body _ _ QaQu.commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=guest_table)by exact(proj1 M).
pose proof(Qay.excluded_reach _ _ QaQu.commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs & _ & L & _);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=guest_table)by exact(proj1 M).
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in *.
assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2 & Run2 & I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E]. }
assert(Px:has_word x(strlit "a")hp)by(unfold has_word;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(finish_tail_free F m2 u hp(mapped_preserved _ _ _ _ Run2 Mx)_ Room I2)).
unfold has_word;rewrite(copy_pointer _ _ _ C3);exact Ptr.
Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail_free T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit_free {F}(s w:state 64 F)addr:
mapped s ->has_word s(strlit "addr")addr ->
(forall en loaded value,reached body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
reached body s writer_commit w ->
exists en loaded value hp next,
reached body s getter en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
has_word w(strlit "addr")addr /\has_word w(strlit "a")hp /\fresh_output loaded w hp next /\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter /\has_word(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs & Args & Lookup & _);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
destruct(QbP.unary_entry_value _ _ _ _ _ _ _ _ (proj1 Qajq.writer_callees) Lookup)as(x & E & Name & ->).
injection E as <-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b & ls & rt & En & In)|(b & ls & rt & value & loaded & En & ReadRun & Shape & Ret & AtCopy)].
{ destruct(Arg _ _ _ En)as(-> & _);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> & AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp & Heap & Align & Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var (strlit "a") value (set_locals(locals s)loaded)))
by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var (strlit "a") value (set_locals(locals s)loaded))in *.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied & Copy & Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(local_account_copy_globals before copied (strlit "a")hp Mb Heap Align Cap Copy)as(Ptr & Fit & NamesCopy & Frame & HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy (seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n heap_limit)with 2952790016 in Limit;lia).
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Later)as[Names Dm By La Lp _ _ Other].
assert(Address:has_word w(strlit "addr")addr).
{ unfold has_word;rewrite La,(framed_sound (strlit "addr") copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:has_word w(strlit "a")hp)by(unfold has_word;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(heap_next hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn [set_locals dec_clock globals memory].
+ exact OldPtr.
+ change(heap_ptr_at w (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+ exact High.
- constructor.
+ exact OldPtr.
+ change(heap_ptr_at w (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+ change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
 
Definition create_to_commit {F}:=@writer_to_commit_free create_rest create_tail_free F.
End Qc32.

Module QcfR.
Import QdO Qbvy Qas Qby.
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
Import QasH Qbp QaA QT Q0z QU QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import QaAJ Qbtm QbnI QaQU QaPU QaQP Qatt Qfk Qys Qai QG Qaf QbF Qak Qau QarG QY QZ Qaj Qfw QLQ Qtv QaI Qfx.
Import QUr.
Import QbnJ QbnK.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import QbwK Qb6B Qajq QPr QaBw Qalh QadR Qbk QLY Qan Qaae Qay Qdb Qaa Qf4 QaV.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import QdHq Qc32.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->has_word s(strlit "addr")ca ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(create_to_commit s x ca M Akey Pos R).
Qed.
End QcfR.

Module Qcq5.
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
Import QasH Qbp QaA QT Q0z QU QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import QaAJ Qbtm QbnI QaQU QaPU QaQP Qatt Qfk Qys Qai QG Qaf QbF Qak Qau QarG QY QZ Qaj Qfw QLQ Qtv QaI Qfx.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import QbwK QaBd Qa8k Qgu Qhc Qa0 Qd0 QaL Q5J QcR.
Import Qaa.
Import QUr.
Import QbnJ QbnK.
Import QcfR QPr QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")] credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P (vs & Args & L & Tick).
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
lazymatch goal with |- cheap_destroys _ ?e=>set(en:=e)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path (complete_tables_at_frame_layout s en _ _ _ _ eq_refl State) Order Begin End eq_refl U P).
Qed.
End Qcq5.

Module QbZl.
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
Import QasH Qbp QaA QT Q0z QU QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import QaAJ Qbtm QbnI QaQU QaPU QaQP Qatt Qfk Qys Qai QG Qaf QbF Qak Qau QarG QY QZ Qaj Qfw QLQ Qtv QaI Qfx.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import QbwK QaBd Qa8k Qgu Qhc Qa0 Qd0 QaL Q5J QcR.
Import Qaa.
Import QUr.
Import QbnJ QbnK.
Import QcfR QPr QJ.
Import Qcq5 Qa9 Qls QdR Qbp Qdb.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,
QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")] credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Run))as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site))as C.
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad & _)|(raw & V & B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(Qls.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad & _)|(amt & _ & B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?entry_state _ _=>set(b:=entry_state)in * end.
destruct(QdR.lreach_deccall _ _ _ _ _ _ _ _ B2)as[(Bad & _)|(pc & ls & rt & val & mid & (vs & Args & Look & _) & Get & _ & Tail)];[discriminate Bad|].
assert(Cb:code b=guest_table)by exact C.
rewrite Cb in Look;pose proof(arithmetic_reader_sound 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look (set_locals ls(dec_clock b)) mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(QdR.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Left|(last & _ & Right)]];[discriminate Bad| |pose proof(Qdb.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(QdR.lreach_plain2 _ _ _ _ _ _ Left)as(_ & ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with |- withdrawal_complete_tables_layout ?g _ _ _ _ =>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte (complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold has_word,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbZl.

Module Qcq6.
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
Import QasH Qbp QaA QT Q0z QU QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import QaAJ Qbtm QbnI QaQU QaPU QaQP Qatt Qfk Qys Qai QG Qaf QbF Qak Qau QarG QY QZ Qaj Qfw QLQ Qtv QaI Qfx.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import QbwK QaBd Qa8k Qgu Qhc Qa0 Qd0 QaL Q5J QcR.
Import Qaa.
Import QUr.
Import QbnJ QbnK.
Import QcfR QPr QJ.
Import Qcq5 Qa9 Qls QdR Qbp Qdb.
Import QbZl QWY Qbxj.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
lreach (While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached output_init out (While withdrawal_guard withdrawal_iteration)x /\
withdrawal_complete_tables_layout x bo arr idx w /\has_word x(strlit "wd")rows /\has_word x(strlit "nwd")(n2w n) /\exists j,has_word x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag (Site & W & Rows & Nw & j & Iw & Bound) G Nz Tick Body [->| ->].
2:{ pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n 0 D Out Here ((complete_tables_at_frame_layout) s (dec_clock s) bo arr idx w eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(lreach_while_ck _ _ _ I _ _ Base Step Run)as[(Bad & _)|(s & flag & (Site & W & Rows & Nw & j & Iw & Bound) & G & Nz & Tick & Lex)];[discriminate Bad|].
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out (dec_clock s)t bo arr idx w rows j n D Out Here (complete_tables_at_frame_layout s (dec_clock s) bo arr idx w eq_refl W) Order Lo Size Live Rows Iw U P Lex).
Qed.
End Qcq6.

Module QaTt.
Import Qba.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qbv.
Import Parameters.
Import Qbb Qbr QG Qau QQ Qa1.
Import Qaa QaV Qcz.
Import SourceSemantics.
Import Qab Qak.
Import lemmas.
Import Qav QY Qap.
Import QaA.
Import Qdr.
Import Qb2.
Import Qcd.
Import alignment.
Import Qfx.
Import extra.
Import option.
Import QbZ Qas.
Import QoG.
Import asm.
Import list.
Import alist.
Import Qcb Qhe.
Import ffi.


Import QFO.
Import QfL.
Import QCg.

Import QgA.

Import QLQ.
Import QUC.
Import QcR.
Import QVI.
Import QVs.
Import Qn5.
Import QPm.
Import QWp.
Import QSf Qd4.
Import QH3 QWq.
Import Qpv QV1.
Import QUZ.
Import QMJ.

Import QWT.


Import QK4 QVu QRJ QRC QVV QHg.
Import QXg QWS Qhe Qfl QXJ.
Import QS5 QdY QtK Qqn Qb3 Qao Qcj Qab QaP QaY QdW Qdr Qdu Qcw QnA Qac QMe Qbx Qcz Qbc QcV QdM Qc4.
Import Qkt QfS Qbe Qlg Qho QaG.
Import Qsm QT Qah QU QbZ Qap QlX QQ Qaf QcC QJ QN Qdh Qi6 Qau.
Import Qfk Qys Qar Qam Qcq QbW QbJ QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx QeD Qm8 QaX Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QcA QmJ QbT Qbd QhY Qae Qlf Qrh QtA Qsw QaN Qcx QxE Qp4 Qso QXK QXW QjM Qbr.
Import HostMemory.
Import QLK QWH QMo.

Import QdH QoG Qds QK4.
Import QXB QUr QWY Qgo Qd1 Qh3 Qbi.


Import QRh Qaph.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


Import QaF5 Qcq6 QbZl Qa9 Qls QdR Qdb Qgo QaBd.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start withdrawal_stmt u ->reached withdrawal_stmt u wb s ->
state_frame s=state_frame u ->has_word s(strlit "pl")pl ->prior_withdrawal_catalog u bo arr pl rows n bs cell ->linked_block_index u bs ->
lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(observed_block_allocation withdrawal_call_site withdrawal_stmt start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0 & out & _ & Out & _ & CallSite).
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(prior_withdrawal_catalog_frame u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Csx:code s=guest_table)by exact(path_code _ _ (proj1 Mu) _ _ AtBody).
rewrite wb_shape in Way.
destruct(QdR.lreach_seq _ _ _ _ _ Way)as[(E & _)|[In|(mid & New & Rest)]];[discriminate E|apply QdR.lreach_plain2 in In as(Bad & _);discriminate Bad|].
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(fresh_passive_withdrawal_state start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid 0 M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At,Rest.
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Rest)as[(E & _)|(cnt & ReadN & Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E & _)|(ptr & ReadP & Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply bind_other;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot) ReadP)as -> end.
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E & _)|(i & Zv & Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as <-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in * end.
destruct(QdR.lreach_seq _ _ _ _ _ Rest3)as[(E & _)|[In|(last & _ & Later)]];[discriminate E| |pose proof(Qdb.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s (While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1 (dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2 (dec_run (strlit "i") One (panLang.Const(n2w 0)) _ (set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0)) eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(tables_at_frame mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Rw:has_word b(strlit "wd")rows)by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:linked_withdrawal b w).
{ apply(block_index_frame mid b (w_bs w) eq_refl);rewrite<-Eq.
apply(linked_across_fresh s mid bs base mid_heap ltac:(lia) ltac:(rewrite Eq,Ts;lia) H Hm ltac:(rewrite Ts;lia) Dom Byte (fun a L E=>Older a ltac:(lia) ltac:(lia)));exact(block_index_frame u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows (w2n n) D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend) Nlim U P b en 0 Here (conj Wb LinkM) Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) In).
Qed.
End QaTt.

Module QaSr.
Import QaJe.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.

Import QaRE QbkW QaND Qayl Qauu QaEJ.


Import QatE QaYz QaoN Qbll Qau.


Import Qa9 QJ Qat QaPK QaRE.


Import QbX Qay QMg QaF5 QaBd.
Local Abbreviation enc:=(function_body guestFn_process_withdrawals).
Local Abbreviation bl:=(function_body guestFn_create_ether).
Definition wc_root(p:prog 64):bool:=match p with
| DecCall a _ f [Var Local k] (Seq (panLang.Call _ g _) (DecCall j _ h _ _))=>bool_decide(a=strlit "a" /\ f=strlit "get_account" /\ k=strlit "addr" /\ g=strlit "acct_copy" /\ j=strlit "nb" /\ h=strlit "u256_add")
| _=>false end.
Definition wc_name(f:funname):=bool_decide(f=strlit "create_ether").
Definition wc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>wc_name f|_=>false end.
Definition wc_allow f:=below_inc f.
Example wc_checks:
forallb(declaration_origin wc_root wc_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent wc_root (fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent wc_root (fun _=>false))(fun _=>true)enc=true /\
forallb(excluded_entry wc_call wc_allow)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)wc_allow)(functions guestAst)=true /\
excludes_site(fun _=>false)wc_allow enc=true /\
List.filter wc_call (Qdb.subs enc)=[withdraw_credit_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem wd_credit_origin {F}(s t:state 64 F):
code s=guest_table ->reached enc s bl t ->
exists u ls rt,lreach enc s withdraw_credit_call u /\
QJ.entry_call u(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")] bl ls rt /\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct wc_checks as(D & P & Top & T & Fm & H & Only).
destruct(reached_incoming wc_root (fun _=>false)wc_name D P enc s t bl C Top eq_refl At eq_refl)
as(p & u & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
unfold wc_name in N;apply bool_decide_spec in N;subst f.
assert(Mk:wc_call p=true)by(destruct p;try contradiction;destruct Here as(-> & _);reflexivity).
pose proof(reached_mark_is_lexical wc_call wc_allow enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter wc_call (Qdb.subs enc)))by(apply List.filter_In;split;[exact(Qdb.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_ & <-).
exists u,ls,rt;auto.
Qed.
End QaSr.

Module QaRn.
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
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc QarA.
Import QT2 Qalh QPr QJ QQ QN QT Qaa Qf4.
Open Scope N_scope.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Definition wd_clear:=[(strlit "destroy_storage",heap_destroy_price)].
Definition wd_cost P (p:prog 64):option N:=option_map QM4.rc (QXQ.cost (QM4.known (upper_map P) sharp_rows) sharp_loops 40 p []).
Definition wd_credit_quote:=wd_cost wd_clear credit_body.
Definition wd_credit_price:N:=186512071819953123387.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root (start:state 64 F) P p n:
List.Forall (given_on root start) P ->wd_cost P p=Some n -> reached_budget root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(QXQ.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as <-|discriminate Q].
exact(QXQ.reached_body root start sharp_low sharp_loops low_env sharp_loops_ok sharp_rows _ 40 _ o (sharp_rows_ok F) (upper_env _ _ _ G) C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):
mapped s ->cheap_destroys credit_body s ->work_at s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall (given_on credit_body s) wd_clear).
{ constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as <- <- <-.
intros u r t k At _;exact(D u At r t k). }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k (reached_root _ _) M).
Qed.
End QaRn.

Module QaSs.
Import Qba.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qbv.
Import Parameters.
Import Qbb Qbr QG Qau QQ Qa1.
Import Qaa QaV Qcz.
Import SourceSemantics.
Import Qab Qak.
Import lemmas.
Import Qav QY Qap.
Import QaA.
Import Qdr.
Import Qb2.
Import Qcd.
Import alignment.
Import Qfx.
Import extra.
Import option.
Import QbZ Qas.
Import QoG.
Import asm.
Import list.
Import alist.
Import Qcb Qhe.
Import ffi.


Import QFO.
Import QfL.
Import QCg.

Import QgA.

Import QLQ.
Import QUC.
Import QcR.
Import QVI.
Import QVs.
Import Qn5.
Import QPm.
Import QWp.
Import QSf Qd4.
Import QH3 QWq Qa9 QaXi.
Import Qpv QV1.
Import QUZ.
Import QMJ.

Import QWT.


Import QK4 QVu QRJ QRC QVV QHg.
Import QXg QWS Qhe Qfl QXJ.
Import QS5 QdY QtK Qqn Qb3 Qao Qcj Qab QaP QaY QdW Qdr Qdu Qcw QnA Qac QMe Qbx Qcz Qbc QcV QdM Qc4.
Import Qkt QfS Qbe Qlg Qho QaG.
Import Qsm QT Qah QU QbZ Qap QlX QQ Qaf QcC QJ QN Qdh Qi6 Qau.
Import Qfk Qys Qar Qam Qcq QbW QbJ QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx QeD Qm8 QaX Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QcA QmJ QbT Qbd QhY Qae Qlf Qrh QtA Qsw QaN Qcx QxE Qp4 Qso QXK QXW QjM Qbr.
Import HostMemory.
Import QLK QWH QMo.

Import QdH QoG Qds QK4.
Import QXB QUr QWY Qgo Qd1 Qh3 Qbi.


Import QRh Qaph.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


Import QaOB QbgG Ql9 QaF5 QcHr QavO QHh QaMl Qaa QXY QhQ Qbz QbY Qh2 QbJ Qqn QaMi Qan Qid QAh QGt Qaqr QHg.
Local Opaque evaluate.
Import QbZ QQ Qab.
Theorem wd_shifted input ctxt s0 k high u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start high ->saved_pair_words QG.entry_call start high ->
payment_seeds start high ->later_transaction_returns start(high+1) ->
reached QG.entry_call start wb u ->high+1<=clock u ->
exists bo arr pl rows n bs cell,has_word u(strlit "pl")pl /\prior_withdrawal_catalog u bo arr pl rows n bs cell /\linked_block_index u bs.
Proof.
intros D start U0 P0 Seeds Txs At Cut.
destruct withdraw_once as(Once & Lex & Mark & Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
destruct(block_call_site start u _ _ _ Once Lex Mark C At)as(bb & caller & args & ls & rt & Rb & R & Site & Enter & ->).
rewrite Shape in R,Site.
change(high+1<=clock caller-1)in Cut.
destruct(history_crossed_at bb (strlit "process_withdrawals") withdrawal_stmt caller args eq_refl R Site)as(z1 & v1 & h & t0 & E1 & V & E2 & E3 & Lh & Lt & R1).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ R1))as T5.
destruct(history_done_at input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo & arr & pl & rows & n & bs & cell & nib & Pl & Bs & Cat & Ch & Done).
destruct(later_counted input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")withdrawal_stmt caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs & Ms & Pls & Nu & Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.

pose proof(proj1(proj2(proj2(proj1(proj1 Cs)))))as Link.
exists bo,arr,pl,rows,n,bs,cell.
split;[|split;[exact(prior_withdrawal_catalog_frame caller (set_locals ls(dec_clock caller)) bo arr pl rows n bs cell Ms eq_refl Cu)|exact(block_index_frame caller (set_locals ls(dec_clock caller)) bs eq_refl Link)]].
unfold calls_here in Site;cbn in Site;destruct Site as(_ & <-).
destruct Enter as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Pls;rewrite Pls in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
Qed.
End QaSs.

Module QaSt.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QaFl.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPx QaPy QaMl QaPz QavO Qaph QaF5 QaV Qay Qck QbX Qbr QHh QagY QatN Qaf QbY Qbz.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRl QaRm Qw4 Qaq8 Qac QGt QbJ Qf4 QQ.
Import QaTt QaSr QaRn QaSs QaOB QaMi Qaqr QRh QbZ Qgo Qab Qa9 Qqn QaBd Qbb Qan.
Import QPr Qay QdO Qvt QFv.
Definition before_destroy (f:mlstring):bool:=negb(named (List.map strlit ["clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"destroy_account";"destroy_storage";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"increment_nonce";"modify_state_commit";"move_ether";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_selfdestruct";"op_staticcall";"process_create_message";"process_message";"process_message_call";"run_frames";"set_account_balance";"set_code";"set_delegation";"start_child"]) f).
Import Qbf Qalh QadR.
Definition top_targets:=[strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals"].
Example top_paths:forallb(through_entry top_targets destroy_mark before_destroy)(functions guestAst)=true /\
excludes_site destroy_mark before_destroy QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Definition inside_round (start e:S):=exists h,reached QG.entry_call start frame_iteration h /\reached frame_iteration h clear_storage e.
Definition outside_price (start:S) p (s:S):=forall e,reached p s clear_storage e ->
inside_round start e \/Qf4.work_at e counted_destroy_body heap_destroy_price.
Definition outside_body (start:S) p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Definition cheap_outside (start:S):=outside_price start QG.entry_call start.
Theorem outside_split start:mapped start ->
outside_body start(function_body guestFn_process_transaction) ->
outside_body start(function_body guestFn_process_unchecked_system_transaction) ->
(forall s,reached QG.entry_call start wb s ->cheap_destroys wb s) ->
cheap_outside start.
Proof.
intros M Tx Sys Wd e Path.
destruct(through_calls top_targets destroy_mark before_destroy (proj1 top_paths) _ _ _ _ (proj1 M) (proj2 top_paths) Path ltac:(vm_compute;reflexivity))
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QdO.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold top_targets,named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- pose proof(Qaqr.named_body x _ args b ls rt (function_body guestFn_process_transaction) Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Tx _ Body e Inside).
- pose proof(Qaqr.named_body x _ args b ls rt (function_body guestFn_process_unchecked_system_transaction) Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Sys _ Body e Inside).
- pose proof(Qaqr.named_body x _ args b ls rt (function_body guestFn_process_withdrawals) Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
right;exact(Wd _ Body e Inside).
Qed.
End QaSt.

Module QaZ6.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QaFl.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPx QaPy QaMl QaPz QavO Qaph QaF5 QaV Qay Qck QbX Qbr QHh QagY QatN Qaf QbY Qbz.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRl QaRm Qw4 Qaq8 Qac QGt QbJ Qf4 QQ.
Import QaTt QaSr QaRn QaSs QaOB QaMi Qaqr QRh QbZ Qgo Qab Qa9 Qqn QaBd Qbb Qan.
Import QPr Qay QdO Qvt QFv.
Definition wd_targets:=[strlit "create_ether"].
Definition wd_only (f:mlstring):bool:=named (List.map strlit ["_decode_step";"_decode_witness_node";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"_rlp_validate_items_body";"add_balance_change";"add_code_change";"add_nonce_change";"add_storage_write";"alloc";"bal_ensure_account";"bal_list_remove_idx";"bal_remove_change";"bswap64";"compact_to_nibbles";"create_ether";"decode_account_from_leaf";"decode_witness_to_mpt";"get_code";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"htab_union_into";"idx_start_account";"idx_start_storage";"incorporate_tx_into_block";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"lst_new";"lst_push";"lst_upsert_idx";"memcpy";"memeq";"memzero";"merge_tx_into_block";"mpt_fail";"mul64x64";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"nodedb_lookup";"process_withdrawals";"record_pre_state_read";"remove_storage_write";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"st_le32";"st_le64";"state_fresh_tx";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_eq";"u256_from_be";"u256_mul";"update_builder_from_tx";"ws_account_leaf";"ws_get_account_optional";"ws_get_code";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"]) f.
Example wd_paths:forallb(through_entry wd_targets destroy_mark wd_only)(functions guestAst)=true /\
excludes_site destroy_mark wd_only wb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem withdrawal_destroy_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0) wb sys ->
cheap_destroys wb sys).
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts)(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k ((D & Un) & Facts & Meter & Runs & _) sys Root.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+2) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
assert(Seeds:payment_seeds(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts (N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0 (N.le_0_l _) U1 P1)as(Txs & _).
pose proof(more_reached 2 _ _ _ _ Root)as R.
pose proof(path_code _ _ (proj1 M) _ _ R)as C.

destruct(wd_shifted input ctxt s0 (k+2) (0+1) _ D U1 P1 Seeds Txs R (N.le_add_l _ _))as(bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
unfold start_facts in Un;cbv zeta in Un;destruct Un as(M0 & Sites0 & _).
destruct(checked_pair_order (set_clock k s0) M0 B(live_saved_pairs_sound _ (proj1 M0) Sites0))as(U0 & P0).
destruct withdraw_once as(Once & Lex & Mark & Shape).
destruct(block_call_site _ sys _ _ _ Once Lex Mark (proj1 M0) Root)as(bb & caller & args & ls & rt & Rb & At & Site & Enter & Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call (set_clock k s0) withdrawal_stmt caller)by exact(reached_trans _ _ _ _ _ _ Rb(lreach_reached _ _ _ _ At)).
assert(Body:reached withdrawal_stmt caller wb sys).
{ rewrite Eq;unfold calls_here in Site;cbn in Site;destruct Site as(_ & <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:state_frame sys=state_frame caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(more_clock 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:state_frame caller=state_frame(more_clock 2 sys))by exact(eq_sym Frame).
refine(cheap_through wd_targets wd_only wb sys (proj1 wd_paths)(proj2 wd_paths) C _).
intros f q x args1 b ls1 rt1 N Ac Here En.
unfold wd_targets,named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Ac))as Mx.
pose proof(Qaqr.named_body x _ args1 b ls1 rt1 (function_body guestFn_create_ether) Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as Ebody;subst b.
pose proof(QdO.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Path.
set(st:=set_locals ls1(dec_clock x))in *.
destruct(wd_credit_origin sys st C Path)as(en & locals & ret & L & Ent & Esite).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl
(prior_withdrawal_catalog_frame _ _ _ _ _ _ _ _ _ Ms Back Prior)
(block_index_frame _ _ _ Back Link) L locals ret Ent)as Cheap.
rewrite Esite;exact Cheap.
Qed.
End Facts.
End QaZ6.

Module Qa1l.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QaFl.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPx QaPy QaMl QaPz QavO Qaph QaF5 QaV Qay Qck QbX Qbr QHh QagY QatN Qaf QbY Qbz.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRl QaRm Qw4 Qaq8 Qac QGt QbJ Qf4 QQ.
Import QaTt QaSr QaRn QaSs QaOB QaMi Qaqr QRh QbZ Qgo Qab Qa9 Qqn QaBd Qbb Qan.
Import QPr Qay QdO Qvt QFv.
Import Qbf QbM Qalh QadR QaSt QaZ6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Lemma driver_path (start s:S) p u:
reached QG.entry_call start driver s ->reached driver s p u ->
p=driver \/p=Seq frame_loop stop \/p=frame_loop \/p=stop \/
exists h,reached QG.entry_call start frame_iteration h /\reached frame_iteration h p u.
Proof.
intros Root Path;induction Path as[|q t p u Before IH Child];[now left|].
destruct IH as[->|[->|[->|[->|(h & At & Way)]]]].
- change(child_run (Dec (strlit "go") One (Const(n2w 1)) (Seq frame_loop stop)) t p u) in Child.
inversion Child;subst;right;left;reflexivity.
- inversion Child;subst;[right;right;left|right;right;right;left];reflexivity.
- unfold frame_loop in Child;inversion Child;subst.
+ right;right;right;right;exists(dec_clock t);split;[exact(reached_trans _ _ _ _ _ _ Root(reached_child _ _ _ _ _ _ Before Child))|apply reached_root].
+ right;right;left;reflexivity.
- inversion Child.
- right;right;right;right;exists h;exact(conj At(reached_child _ _ _ _ _ _ Way Child)).
Qed.
Lemma outside_driver start:outside_body start driver.
Proof.
intros s Root e Way;left;destruct(driver_path start s _ _ Root Way)as[E|[E|[E|[E|J]]]];try discriminate E;exact J.
Qed.
Theorem outside_covered:
covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(function_body guestFn_process_transaction)) ->
covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(function_body guestFn_process_unchecked_system_transaction)) ->
covered_starts(fun _ _ s0 k=>cheap_outside(set_clock k s0)).
Proof.
intros Tx Sys;refine(covered_map _ _ _ (covered_both _ _ covered_facts
(covered_both _ _ Tx (covered_both _ _ Sys (withdrawal_destroy_price covered_facts covered_histories))))).
intros input ctxt s0 k ((M & _) & T & S0 & W);exact(outside_split _ M T S0 W).
Qed.
End Qa1l.

Module Qblp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import QbuV QT QN QU QaT Qaj Qat Qev QUW Qag QaM Qe6 QaWm QQ QY Qbl2 Qhb Qg8 Qac.
Import lemmas.
Import SourceSemantics.
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import Qhb Qc0.
Import QbL.
Import Base.
Import Parameters.
Import panSem.
Import QiC Qhb QT Qay QaV QbX Qkr Qbc QcH QQ QaS QgY Qai Qdy Qac Qag Qaf Qan QJ Qck Qco QbN QN QG Qit Qax.

Import QqP Qev QbpM Qc1O QaZ Qdz QoU Qof QZ Qkc QU Qaj QaB.
Import panLang.
Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition startup_name (f:funname) := bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark (p:prog 64) :=
match p with Dec k _ _ (Dec d _ _ (Seq(Call _ f _) _)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
| _=>false end.
Local Definition startup_call_mark p := discard_named(strlit "frame_start")p.
Local Definition startup_tail_mark p := at_start_tail p || child_start_tail_mark p.
Local Example startup_origins_checked:
origins_checked startup_body_mark no_origin startup_name /\
origins_checked startup_call_mark startup_tail_mark no_origin /\
excludes_site(disallowed_parent startup_body_mark no_origin)(fun _=>true)QG.entry_call=true /\
excludes_site(disallowed_parent startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true /\
startup_body_mark QG.entry_call=false /\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup (p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>startup_name f |_=>false end.
Local Example only_startup_call:
List.forallb startup_call_mark(guest_sites invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark start_body=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:
child_start_tail_mark p=true ->p=Qhb.start_frame_call.
Proof.
unfold child_start_tail_mark;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call & Zero).
apply discard_named_exact in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Definition prologue_name (f:funname) := bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark (p:prog 64) :=
match p with Seq _ (Dec k _ _ (Seq (If _ (Dec v _ _ _) _) _)) =>
bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v")
| _=>false end.
Local Definition invokes_prologue (p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>prologue_name f |_=>false end.
Local Definition prologue_call:prog 64:=match start_body with Dec _ _ _ (Dec _ _ _ (Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:
origins_checked prologue_mark no_origin prologue_name /\
excludes_site(disallowed_parent prologue_mark no_origin)(fun _=>true)QG.entry_call=true /\
prologue_mark QG.entry_call=false /\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:guest_sites invokes_prologue QG.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:
unique_route [declaration_tail;declaration_tail;seq_first] invokes_prologue start_body prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Theorem frame_start_caller_reached {F}(start entry:state 64 F):
code start=guest_table ->reached QG.entry_call start start_body entry ->
exists caller, state_frame entry=state_frame caller /\clock entry+1<=clock caller /\
(reached QG.entry_call start process_launch_tail caller \/
(reached QG.entry_call start Qhb.start_frame_call caller /\reached Qhb.start_frame_call caller start_body entry)).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0 & P0) & (D1 & P1) & E0 & E1 & Off0 & Off1).
destruct(reached_incoming _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs & _ & _ & Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(reached_selected invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply discard_named_exact in Exact.
change(p=start_call)in Exact;subst p.
destruct(reached_incoming _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent & pre & Path & InTail & [Tail|(g & a & l & r & Bad & _)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply start_tail_exact in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call driver_tail)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qhb.start_frame_call in InTail.
inversion InTail;subst;split;[exact Path|].
eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge].
Qed.

Import QbI.
Theorem prologue_start_reached {F}(start en:state 64 F):
code start=guest_table ->reached QG.entry_call start prologue en ->
exists entry,reached QG.entry_call start start_body entry /\
state_frame en=state_frame entry /\clock en+1<=clock entry /\reached start_body entry prologue en.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0 & P0) & E0 & Off0 & Mk).
destruct(reached_incoming _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)
as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(reached_selected invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(recover_route _ _ _ _ _ _ prologue_route_checked Code At)as(entry & Origin & Follow).
assert(Same:state_frame s=state_frame entry /\clock s=clock entry).
{ destruct Follow as(b1 & u1 & B1 & R1 & b2 & u2 & B2 & R2 & b3 & u3 & B3 & R3 & _ & <-).
cbn in B1;injection B1 as <-;cbn in B2;injection B2 as <-;cbn in B3;injection B3 as <-.
cbn[function_body guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs & _ & _ & Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
split;[rewrite <-(proj2 Same);change(clock s-1+1<=clock s);lia|].
exact(reached_child _ _ _ _ _ _ (route_reaches _ _ _ _ _ Follow) Edge).
Qed.
End Qblp.

Module Qblq.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QaFl.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPx QaPy QaMl QaPz QavO Qaph QaF5 QaV Qay Qck QbX Qbr QHh QagY QatN Qaf QbY Qbz.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRl QaRm Qw4 Qaq8 Qac QGt QbJ Qf4 QQ.
Import QaTt QaSr QaRn QaSs QaOB QaMi Qaqr QRh QbZ Qgo Qab Qa9 Qqn QaBd Qbb Qan.
Import QPr Qay QdO Qvt QFv.
Import Qbf QbM Qalh QadR QaSt QaZ6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhb Qa1l.
Definition child_cut(p:prog 64):bool:=match p with
| Seq (panLang.Call(Some(None,None)) f [])(panLang.Return(Const _))=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition before_child (f:mlstring):bool:=negb(named (List.map strlit ["generic_call";"generic_create";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"start_child"]) f).
Example child_paths:forallb(through_entry [strlit "run_frames"] child_cut before_child)(functions guestAst)=true /\
excludes_site child_cut before_child QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma child_price (start s:S):mapped start ->
reached QG.entry_call start start_frame_call s ->
outside_price start start_frame_call s.
Proof.
intros M R e At.
destruct(through_calls _ _ _ (proj1 child_paths) _ _ _ _ (proj1 M) (proj2 child_paths) R ltac:(vm_compute;reflexivity))
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
unfold named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(Qaqr.named_body x _ args b ls rt driver (path_mapped _ _ _ _ M Ac) En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(outside_driver start _ (QdO.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En) e (reached_trans _ _ _ _ _ _ Inside At)).
Qed.
End Qblq.

Module QaRo.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QaFl.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPx QaPy QaMl QaPz QavO Qaph QaF5 QaV Qay Qck QbX Qbr QHh QagY QatN Qaf QbY Qbz.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRl QaRm Qw4 Qaq8 Qac QGt QbJ Qf4 QQ.
Import QaTt QaSr QaRn QaSs QaOB QaMi Qaqr QRh QbZ Qgo Qab Qa9 Qqn QaBd Qbb Qan.
Import QPr Qay QdO Qvt QFv.
Import Qbf QbM Qalh QadR QaSt QaZ6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q7F Qdb Qa1l.
Definition harmless f:=before_destroy f && negb(named (List.map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"verify_stateless_new_payload"]) f).
Lemma harmless_closed:forallb(excluded_entry destroy_mark harmless)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition routes p names:=forallb(fun q=>negb(destroy_mark q))(Qdb.subs p) &&
forallb(fun f=>harmless f ||named names f)(Qdb.callees p).
Local Opaque harmless destroy_mark.
Definition route_price (start:S) p (s:S) f:=forall q x args b ls rt,
lreach p s q x ->calls_here q f args ->QJ.entry_call x f args b ls rt ->
outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:destroy_mark clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names: mapped s ->routes p names=true ->
(forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(first_called_scope _ _ _ _ Visit)as[L|(q & x & f & args & b & ls & rt & L & H & E & Rest)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(excluded_body _ _ harmless_closed x f args b ls rt C E A)as Ex.
pose proof(excluded_reach _ _ harmless_closed b (set_locals ls(dec_clock x)) _ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:
mapped start ->reached QG.entry_call start p s ->
(exists ps sh,FLOOKUP guest_table f=Some(ps,(b,sh))) ->
outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(reached_trans _ _ _ _ _ _ R(lreach_reached _ _ _ _ L))as A.
pose proof(Qaqr.named_body x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _ (QdO.entry_reached _ _ _ _ _ _ _ _ _ A H E)).
Qed.


Lemma route_depth0_prepare start:mapped start ->
outside_body start(function_body guestFn_set_delegation) ->
outside_body start(function_body guestFn_depth0_prepare).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_depth0_prepare) s [strlit "set_delegation"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "set_delegation") (function_body guestFn_set_delegation) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
Lemma route_frame_prologue start:mapped start ->
outside_writer start(function_body guestFn_frame_prologue)(strlit "move_ether") ->
outside_body start(function_body guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_frame_prologue) s [strlit "move_ether"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->
outside_body start(function_body guestFn_frame_prologue) ->
outside_body start(function_body guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_frame_start) s [strlit "frame_prologue"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "frame_prologue") (function_body guestFn_frame_prologue) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
Lemma route_process_message start:mapped start ->
outside_body start(function_body guestFn_frame_start) ->
outside_body start(function_body guestFn_depth0_prepare) ->
outside_body start(function_body guestFn_process_message).
Proof.
intros M H1 H2 s R.
refine(outside_routes start (function_body guestFn_process_message) s [strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "run_frames") (function_body guestFn_run_frames) M R ltac:(vm_compute;do 2 eexists;reflexivity) (outside_driver start)).
- exact(delegate_body _ _ _ (strlit "frame_start") (function_body guestFn_frame_start) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(delegate_body _ _ _ (strlit "depth0_prepare") (function_body guestFn_depth0_prepare) M R ltac:(vm_compute;do 2 eexists;reflexivity) H2).
Qed.
Lemma route_process_create_message start:mapped start ->
outside_writer start(function_body guestFn_process_create_message)(strlit "create_finish") ->
outside_body start(function_body guestFn_process_message) ->
outside_writer start(function_body guestFn_process_create_message)(strlit "increment_nonce") ->
outside_writer start(function_body guestFn_process_create_message)(strlit "destroy_storage") ->
outside_body start(function_body guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start (function_body guestFn_process_create_message) s [strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _ (strlit "process_message") (function_body guestFn_process_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->
outside_body start(function_body guestFn_process_create_message) ->
outside_body start(function_body guestFn_process_message) ->
outside_body start(function_body guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start (function_body guestFn_process_message_call) s [strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "process_create_message") (function_body guestFn_process_create_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
- exact(delegate_body _ _ _ (strlit "process_message") (function_body guestFn_process_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
Qed.
Lemma route_process_transaction start:mapped start ->
outside_writer start(function_body guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->
outside_body start(function_body guestFn_process_message_call) ->
outside_writer start(function_body guestFn_process_transaction)(strlit "increment_nonce") ->
outside_writer start(function_body guestFn_process_transaction)(strlit "create_ether") ->
outside_writer start(function_body guestFn_process_transaction)(strlit "set_account_balance") ->
outside_body start(function_body guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start (function_body guestFn_process_transaction) s [strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _ (strlit "process_message_call") (function_body guestFn_process_message_call) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->
outside_body start(function_body guestFn_process_message_call) ->
outside_body start(function_body guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_process_unchecked_system_transaction) s [strlit "process_message_call"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "process_message_call") (function_body guestFn_process_message_call) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
End QaRo.

Module QbNV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qd3 Qj8 Qck Qbm QbX QaDH Qaf Qan QaV Qay QeQ QaS Qao Qyr.
Import Qag Q3S.
Local Opaque evaluate guest_table guestAst.
Lemma depth_snapshot_memory {F}(s t:state 64 F) v:evaluate(snapshot_body,s)=(Some(panSem.Return v),t) ->memory_globals t=memory_globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem preparation_origin {F}(start en:state 64 F):code start=guest_table ->
reached QG.entry_call start depth_prepare en ->exists prep,reached QG.entry_call start preparation prep /\reached preparation prep depth_prepare en /\memory_globals en=memory_globals prep.
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P QG.entry_call start en depth_prepare C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:invokes_depth p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(reached_selected _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(recover_sole_parent _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(recover_sole_parent _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(recover_sole_parent _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
exists u8;split;[exact P8|];split.
- eapply reached_child;[|exact Edge].
eapply reached_child;[|exact X5].
eapply reached_child;[|exact X6].
eapply reached_child;[|exact X7].
eapply reached_child;[apply reached_root|exact X8].
- change(memory_globals s=memory_globals u8).
assert(G5:memory_globals s=memory_globals u5)by(unfold error_binding in X5;inversion X5;subst;reflexivity).
assert(G6:memory_globals u5=memory_globals u6)by(unfold reservoir_binding in X6;inversion X6;subst;reflexivity).
assert(G7:memory_globals u6=memory_globals u7).
{ pose proof(path_code _ _ C _ _ P7) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
unfold snapshot_arm in X7;inversion X7;subst;
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(depth_snapshot_memory _ _ _ H)end. }
assert(G8:memory_globals u7=memory_globals u8)by(inversion X8;subst;reflexivity).
now rewrite G5,G6,G7,G8.
Qed.
End QbNV.

Module QbJd.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QaFl.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPx QaPy QaMl QaPz QavO Qaph QaF5 QaV Qay Qck QbX Qbr QHh QagY QatN Qaf QbY Qbz.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRl QaRm Qw4 Qaq8 Qac QGt QbJ Qf4 QQ.
Import QaTt QaSr QaRn QaSs QaOB QaMi Qaqr QRh QbZ Qgo Qab Qa9 Qqn QaBd Qbb Qan.
Import QPr Qay QdO Qvt QFv.
Import Qbf QbM Qalh QadR QaSt QaZ6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q7F Qdb Qa1l.
Import QMR QU QaRo QbNV QaS Qd3 Qn4 QbtM QaSb.
Definition storage_name(f:funname):=bool_decide(f=strlit "destroy_storage").
Lemma storage_origins:forallb(declaration_origin destroy_mark storage_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent destroy_mark (fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent destroy_mark (fun _=>false))(fun _=>true)QG.entry_call=true /\
destroy_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_destroy_empty (start e:S):mapped start ->
reached QG.entry_call start clear_storage e ->
empty_transaction_storage e ->Qf4.work_at e counted_destroy_body heap_destroy_price.
Proof.
intros M R (tx & tab & Ts & (_ & Slot) & Root).
destruct storage_origins as(D & P & Top & Off).
destruct(reached_incoming destroy_mark (fun _=>false)storage_name D P QG.entry_call start e clear_storage (proj1 M) Top Off R destroy_matches)
as(p & u & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
unfold storage_name in N;apply bool_decide_spec in N;subst f.
destruct(destroy_binds u _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) En)as(_ & a & A).
refine(counted_destroy_work e inner_limit(path_mapped _ _ _ _ M R) _ ltac:(vm_compute;reflexivity)).
exists tx,tab,a;refine(conj Ts(conj Slot(conj _ (or_introl Root))));rewrite E;exact A.
Qed.
Theorem covered_writer_one:covered_starts(fun _ _ s0 k=>ready_timed_writer_sites(set_clock k s0)1).
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts)covered_histories)).
intros input ctxt s0 k ((D & Facts) & Meter & _).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _).
destruct(Inside (N.le_0_l _))as((_ & (Sys & Tx & Res & _) & _) & _).
exact(proj2(writers_from_residuals input ctxt s0 k 0 D U1 P1 Res (fun _=>conj Sys Tx))(N.le_0_l _)).
Qed.
Theorem covered_depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0) depth_prepare).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (covered_more 1 _ covered_writer_one))).
intros input ctxt s0 k ((M & _) & Writers) depth Site.
destruct(preparation_origin _ _ (proj1 M) Site)as(prep & At & Step & Same).
refine(outside_routes _ depth_prepare depth [strlit "set_delegation"] (path_mapped _ _ _ _ M Site) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
intros q x args b ls rt L H E e R.
pose proof(lreach_reached _ _ _ _ L)as Lex.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Lex))as Mx.
pose proof(Qaqr.named_body x _ args b ls rt deleg_body Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
pose proof(QdO.entry_reached _ _ _ _ _ _ _ _ _ Lex H E)as V.
destruct(Writers _ _ _ (more_reached 1 _ _ _ _ At)(more_reached 1 _ _ _ _ Step) Same (more_reached 1 _ _ _ _ V))as(_ & _ & _ & Empty & _).
right;refine(reached_destroy_empty _ _ M (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ V R)) _).
exact(Empty _ (more_reached 1 _ _ _ _ R) ltac:(change(1<=clock e+1);lia)).
Qed.
End QbJd.

Module QbZm.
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
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF.
Import Q4x Q57 Qy4 Qcy.
Import Q17.
Import QasH Q0z Qa0J Qpx Qbk.
Import QaOY Qa7k.
Import Qbkr Qbf8 Q7n QaE Qn5 Qcf.
Import Qa84 Q4M QS6 QKx Qdv Qcj QLg Q3s QaJm.
Local Definition edit_name (balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Definition edit_site (flag:bool)(p:prog 64):bool:=match p with
| Seq (panLang.Call(Some(None,None)) f _) _ =>bool_decide(f=edit_name flag)
| _=>false end.
Section Edit.
Variable flag:bool.
Local Abbreviation cut := (before_mark (edit_site flag) second_account_tail).
Local Definition edit_args (balance:bool):list(exp 64):=if balance then [Var Local(strlit "sender");Var Local(strlit "bal")] else [Var Local(strlit "sender")].
Local Definition edit_params (balance:bool):=if balance then [(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])] else [(strlit "addr",One)].
Local Definition allowed f := bool_decide(f=edit_name false) || bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control fee_primitive allowed cut=true /\
(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true.
Proof. destruct flag;vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=(if flag && negb balance then [edit_args balance] else []) /\
FLOOKUP guest_table(edit_name balance)=Some(edit_params balance,(sender_edit_body balance,One)).
Proof. destruct flag,balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance (caller:state 64 F) args body ls rt key:
code caller=guest_table ->args=edit_args balance ->has_word caller(strlit "sender")key ->
QJ.entry_call caller(edit_name balance)args body ls rt ->
body=sender_edit_body balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S (vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold has_word in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem sender_prefix_regions target (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path (edit_site flag) target e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->watch u ->watch v) ->
(forall u v r,reached admission_binding price blob_price_body u ->evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e /\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu);split;[|exact(Wdata u v (f_equal(@memory _ _)Fr)Wu)]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins (edit_site flag) second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct (flag && negb balance)%bool;[destruct Actual as[Eq|[]]|contradiction].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 edits_checked) At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia) SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner (proj1(Names _ _ Inner)) Name (conj L(conj Scan Empty)) Exec ltac:(lia) JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split;[|exact(Wdata en z (f_equal fst Data) Wu)]. split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1 edits_checked) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init StartW))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.

End Edit.
End QbZm.

Module QdHr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF.
Import Q4x Q57 Qy4 Qcy.
Import Q17 Qpx.
Local Abbreviation mark:=(binding_name "acct").
Import Q4M QbZm.
Section Site.
Variable flag:bool.
Variable target:prog 64.
Local Example shape_checks:first_before mark (edit_site flag) after_check=Some second_account_site /\
arithmetic_prefix mark after_check=true /\spine_slot mark(strlit "sender")after_check=true /\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]second_account_tail.
Proof. destruct flag;vm_compute;repeat split;reflexivity. Qed.

Import QaOY QLg Qcf.
Theorem sender_second_regions input ctxt s0 k out p e lower key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out after_check p ->
caller_path (edit_site flag) target e after_check p ->lower<=clock e ->
has_word p(strlit "sender")key ->
exists bound,reached after_check p second_account_tail bound /\
caller_path (edit_site flag) target e second_account_tail bound /\
has_word bound(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor (regions:word 64->N->Prop),
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\
(forall b len a,regions b len ->contained_word b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark (edit_site flag) _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge (edit_site flag) target e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+ intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+ intros storage Below Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia) Below Above Ee).
Qed.

End Site.
End QdHr.

Module Qc33.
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
Import QasH Qbp QaA QT Q0z QU QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaAJ Qej Qbx Qcs QZ.
Import QaJm Qt6.
Import Qajq Qb6B QPr Qaph Qay Qdb Qaa Qaae.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Definition edit_safe f:=copy_allow f ||in_list point_reach f.
Example edit_closed:forallb(excluded_entry destroy_mark edit_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma edit_no {F} p(s t:state 64 F):code s=guest_table ->excludes_site destroy_mark edit_safe p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(excluded_reach _ _ edit_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Theorem sender_destroy_arguments {F} root(start b t:state 64 F) balance hp:
mapped start ->reached root start(sender_edit_tail balance)b ->heap_ptr_at b hp ->w2n hp<=w2n heap_limit ->
sender_amount_width b balance ->reached(sender_edit_tail balance)b clear_storage t ->
exists mid,reached root start commit_balance mid /\reached commit_balance mid clear_storage t /\
fresh_allocation_frame b mid hp(heap_next hp(n2w 56)) /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\
has_word mid(strlit "a")hp /\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(seq_head _ _ _ _ _ Run)as[(Bad & _)|[Bad|(u & Copy & Rest)]];[discriminate Bad|exfalso;refine(edit_no _ _ _ (proj1 Mb) _ Bad);vm_compute;reflexivity|].
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(A & Room & G & Old).
destruct(seq_head _ _ _ _ _ Rest)as[(Bad & _)|[Bad|(mid & Put & Commit)]];[discriminate Bad|exfalso;refine(edit_no _ _ _ (proj1(mapped_preserved _ _ _ _ Copy Mb)) _ Bad);destruct balance;vm_compute;reflexivity|].
assert(Width:forall v,eval u(sender_edit_value balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc & ls & sh & val & z & _ & _ & _ & Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn [restored_bindings]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(scalar_op_width u _ _ v Ev);lia. }
set(off:=sender_edit_offset balance);assert(Small:off<=8)by(unfold off,sender_edit_offset;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
destruct(bounded_store_effect _ _ u mid None _ 32 (increment_eval u _ hp (n2w off) A)
ltac:(rewrite At;pose proof(w2n_lt heap_limit);lia) Width Put)as(Gm & Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)
as(pc & ls & sh & val & z & _ & _ & _ & Bind).
pose proof(proj1(store_locals u mid _ _ Put))as L.
split;[unfold has_word;rewrite L;exact A|rewrite L,Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End Qc33.

Module QdHs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF.
Import Q4x Q57 Qy4 Qcy.
Import Q17.
Import QaJm QasH Q0z Qa0J Qpx Qbk.
Import QLg QaOY Qa7k.
Import QPr QaP Qc33 Qajq Qaph Qdb Qaa.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem sender_destroy_mutation input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
reached(sender_edit_body balance)s clear_storage t ->lower<=clock t ->
exists mid,reached(sender_edit_body balance)s commit_balance mid /\
reached commit_balance mid clear_storage t /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
(forall b len a,regions b len ->contained_word b len a ->memory mid a=memory s a) /\
has_word mid(strlit "addr")key /\ (exists copied,has_word mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(sender_edit_body balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(step_call (strlit "a") One (strlit "get_account") [Var Local(strlit "addr")] (sender_edit_tail balance) s destroy_mark clear_storage t ltac:(destruct balance;vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Run)
as[(pc & ls & rt & Ent & At0)|(pc & ls & rt & value & z & Ent & Get & Shape & Ret & Rest)].
{ pose proof(Qdb.entry_body _ _ _ _ _ _ (proj1 Ms) Ent)as E;change(pc=function_body guestFn_get_account)in E;subst pc.
exfalso;refine(edit_no _ (set_locals ls(dec_clock s)) _ (proj1 Ms) _ At0);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Self (bound_run _ _ _ _ _ _ _ _ _ Ent))as Enter.
pose proof(reached_child _ _ _ _ _ _ Self (continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Get Shape Ret))as Next.
destruct Ent as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with reached _ ?st _ _=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(path_clock_bound _ _ _ _ Rest)as Rem;change(clock t<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_destroy_arguments _ s b t balance h Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbg.reached_byte_order _ _ _ _ At);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid;split;[exact At|split;[exact Commit|split]].
- exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia) Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ intros base len a Inside W. destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_ & _ & Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside (conj Left Right)).
+ split.
* unfold has_word;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia) Ltx Above Empty)as Ez.
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez (fun a _ E=>Old a E)).
Qed.
End QdHs.

Module QdHt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qc31 Qaph QPr Qajq Qaae Qay Qaf Qaa Qdb Qf4.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import Qys Qfk Qb2 QaE Qfw QbJ Qcq Qbe Qb8 Qa3 QaR Qae Qad QZ Qbd QbT Qam QY QaD.
Open Scope N_scope.
Import QCg QbW Qar Qbj Qa2 QaX Qby Qbw.
Import QdH Q4Z QgA Qd7 Qds QNr Qcw QfF QalD QQ.
Import Parameters.

Import Qx3 QB9.
Import Ast.
Import Qbf7 Qhq Qxy QT QdH Qac QN QJ QU Qb6 Qaz QaJ Qab.
Import QbHV QbHW Qtv Qbx QaA Qdp QaR Qaf Qau.
Import extra.
Import QbRv QX2 QbG4 QMR Qcf QarG Qag.
Import Q0z QLQ Qat QaA Qcs Qfx.
Import Qbf8 Qb6B.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Theorem sender_commit_empty (s e:state 64 F) val:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
reached commit s clear_storage e ->empty_transaction_storage e.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q (Lu & Cu & J & Cap & Sl & Rt) A V Run.
destruct(seq_head _ _ _ _ _ Run)as[(Bad & _)|[Lft|(u & Write & Rest)]];[discriminate Bad|avoid_wd (proj1 M) Lft|].
destruct(withdraw_binary s u (strlit "set_account") (Var Local(strlit "addr")) (Var Local(strlit "a")) (function_body guestFn_set_account) key val (proj1 M)ltac:(vm_compute;reflexivity) A V Write)
as(en0 & fin0 & rv0 & Exec0 & K0 & Val0 & Entry0 & Exit0).
assert(Me0:mapped en0)by(change(mapped(state_frame en0));rewrite Entry0;exact M).
destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ en0 fin0 rv0 eq_refl Exec0)as(u0 & Put0 & End0).
pose proof(eq_trans Exit0(direct_return_frame _ _ _ _ End0))as Out0.
destruct(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en0 Entry0 (conj Lu(conj Cu(conj J(conj Cap(conj Sl Rt))))))as(L0 & C0 & J0 & Cap0 & Sl0 & Rt0).
destruct(ordinary_sender_write_call en0 u0 bs pl rows n bo arr tx log buf cell dir floor extra (Var Local(strlit "addr"))(Var Local(strlit "a")) key val
Me0 L0 C0 Low Past Tx Floor Cell Buf Code J0 Cap0 K0 Val0 Q Put0)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl0)as(Sv & Root).
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached (DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0) _ _ _ =>
destruct(step_call key0 sh0 f0 xs0 tail0 u destroy_mark clear_storage e ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Rest)
as[(body & ls & rt & Ent & At)|(pc & ls & sh & v & mid & (vs & Args & L & _) & Call & _ & _ & Tail)] end.
{ pose proof(Qdb.entry_body _ _ _ _ _ _ (proj1 Mu) Ent)as E;change(body=function_body guestFn_acct_is_empty)in E;subst body;avoid_wd (proj1 Mu) At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
set(b:=set_var (strlit "e") v(set_locals(locals u)mid))in Tail.
pose proof Lv as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q0 & ys & Eq & (Access & Field) & _).
assert(Up:empty_transaction_storage b).
{ exists tx,storage;unfold leaf_table_slot,root_known_empty,gas_cell;change(globals b=globals u)in G;change(memory b=memory u)in Mem;change(memaddrs b=memaddrs u)in D.
rewrite G,Mem,D;change(FLOOKUP(globals(state_frame u))(strlit "ts")=Some(ValWord tx) /\
(memaddrs(state_frame u)(tx+n2w 32)%w /\memory(state_frame u)(tx+n2w 32)%w=Word storage) /\memory(state_frame u)(storage+n2w 56)%w=Word(n2w 0)).
rewrite Out0;refine(conj Ts(conj(conj Access Sv) _));exact(eq_trans Root Rt0). }
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad & _)|[Test|(z & E & Done)]];[discriminate Bad| |avoid_wd (proj1(mapped_preserved _ _ _ _ E Mb)) Done].
destruct(reached_step _ _ _ _ Test)as[(Bad & _)|(q & x & Edge & Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached (if ?cond then _ else _) _ _ _=>destruct cond;[|avoid_wd (proj1 Mb) Later] end.
destruct(discard_head _ _ _ _ _ Later)as[(Bad & _)|(body & ls1 & rt & Ent & At)];[discriminate Bad|].
pose proof(Qdb.entry_body _ _ _ _ _ _ (proj1 Mb) Ent)as Eq1;change(body=function_body guestFn_destroy_account)in Eq1;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad & _)|[First|(z & E & Done)]];[discriminate Bad| |avoid_wd (proj1(mapped_preserved _ (set_locals ls1(dec_clock b)) _ _ E Mb)) Done].
destruct(discard_head _ _ _ _ _ First)as[(Bad & _)|(bb & ls2 & rt2 & Ent2 & At2)];[discriminate Bad|].
destruct(destroy_binds (set_locals ls1(dec_clock b)) _ _ _ _ (proj1 Mb) Ent2)as(-> & _).
destruct(destroy_entry_only (set_locals ls2(dec_clock(set_locals ls1(dec_clock b)))) _ _ (proj1 Mb) At2 ltac:(vm_compute;reflexivity))as(_ & ->).
exact Up.
Qed.
End SenderCommit.
End QdHt.

Module QdHu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF.
Import Q4x Q57 Qy4 Qcy.
Import Q17.
Import QaJm QasH Q0z Qa0J Qpx Qbk.
Import QLg QaOY Qa7k.
Import Qbkr Qbf8 Q7n QaE Qn5 Qcf.
Import QdHs QdHt Qc33 Qaph Qajq QaP Qdb QMR.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem sender_edit_empty input ctxt s0 k out price s t lower balance bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
reached(sender_edit_body balance)s clear_storage t ->lower<=clock t ->empty_transaction_storage t.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(sender_destroy_mutation input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Run Cut)
as(mid & Visit & Commit & Lm & Cm & Words & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(seq_head _ _ _ _ _ Commit)as[(Bad & _)|[Call|(u & Exec & Done)]];[discriminate Bad| |exfalso;refine(edit_no _ _ _ (proj1(mapped_preserved _ _ _ _ Exec Mm)) _ Done);vm_compute;reflexivity].
destruct(discard_head _ _ _ _ _ Call)as[(Bad & _)|(body & ls & rt & Ent & At)];[discriminate Bad|].
pose proof(Qdb.entry_body _ _ _ _ _ _ (proj1 Mm) Ent)as E;change(body=function_body guestFn_modify_state_commit)in E;subst body.
destruct Ent as(vs & Args & Look & _).
cbn [extra.OPT_MMAP eval]in Args;unfold has_word in A,V;rewrite A,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Arg:has_word(set_locals ls(dec_clock mid))(strlit "addr")key /\has_word(set_locals ls(dec_clock mid))(strlit "a")copied).
{ unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <-;split;reflexivity. }
exact(sender_commit_empty bs pl rows n bo arr tx log buf cell dir floor regions key storage (set_locals ls (dec_clock mid)) t copied Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Q
(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage mid (set_locals ls (dec_clock mid)) eq_refl
(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))) (proj1 Arg) (proj2 Arg) At).
Qed.
End QdHu.

Module QbZn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck.
Local Abbreviation mark:=(binding_name "sender").
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF.
Import Q4x Q57 Qy4 Qcy.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Q17 QafO QbW5 QakW QLg Q7n.
Import Qaeg QbW6 QbW7 QdJ Qkd.
Import QdHr QbZm QdHu Q4M QaJm QMR.
Definition edit_f(flag:bool):=if flag then strlit "set_account_balance" else strlit "increment_nonce".
Definition edit_x(flag:bool):list(exp 64):=if flag then [Var Local(strlit "sender");Var Local(strlit "bal")] else [Var Local(strlit "sender")].
Theorem price_sender_empty flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path (edit_site flag) target e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->
reached admission_binding p body (set_locals ls(dec_clock e)) ->
QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->
reached body (set_locals ls(dec_clock e)) (function_body guestFn_destroy_storage)t ->lower<=clock t ->empty_transaction_storage t.
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above (Lp & Cp & Ep) PathB Ent Destroy TimeT.
destruct(cut_binding_edge (edit_site flag) target e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls0 & rt0 & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Q17.check_decl Look)as ->.
set(en:=set_locals ls0(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q17.check_sender_argument p vs check ls0 rt0 C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt0);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia) SB ltac:(lia) Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz & Cz & Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
assert(Re:reached admission_binding p after_check bound)
by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:has_word bound(strlit "sender")key)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
assert(High:forall b len,regions b len ->w2n bs<=w2n b)by(intros b len [[_ Hi]|[-> ->]];lia).
destruct(sender_second_regions flag target input ctxt s0 k out bound e lower key D U P Out (reached_trans _ _ _ _ _ _ Site Re) Tail Cut Sb)
as(q & Seen & Way & Send & Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor regions SB ltac:(lia) Low Buf ltac:(lia) High Q Lz Cb)as(Lq & Cq & _ & Saved).
pose proof(Saved storage ltac:(lia) Above Ez)as Eq.
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(Jp & _);rewrite J in Jp;injection Jp as <-.
destruct(sender_prefix_regions flag target (fun _=>True) input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Out Site Second Way Cut Bo (proj1(Names _ _ Second)) SB Bs Arr Floor Tx Low Buf ltac:(lia) Fit Q Send Above High
ltac:(auto) ltac:(auto) ltac:(auto) (conj Lq(conj Cq Eq)) Logic.I)as((Le & Ce' & Ee) & _).
assert(Name:has_word e(strlit "sender")key).
{ unfold has_word;rewrite(QLP.spine_slot_sound _ _ _ _ _ (strlit "sender") Way ltac:(destruct flag;vm_compute;reflexivity));exact Send. }
pose proof(path_code _ _ C _ _ (cut_path_reaches _ _ _ _ _ Path))as CodeE.
destruct(QafO.sender_edit_entry flag e (edit_x flag) body ls rt key CodeE eq_refl Name Ent)as(-> & Addr).
set(ent:=set_locals ls(dec_clock e))in *.
exact(sender_edit_empty input ctxt s0 k out p ent t lower flag bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Out Site PathB Bo (proj1(Names _ _ PathB)) ltac:(intros en1 nib At1 Nib NB b len O;specialize(High b len O);lia)
SB Bs Arr Floor Tx Low Buf ltac:(lia) Fit Q Addr Le
(withdrawal_scan_catalog_frame e ent _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ce') Above Ee Destroy TimeT).
Qed.
End QbZn.
