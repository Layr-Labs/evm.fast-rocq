From Candidate Require Import ProofBatch0067 ProofBatch0047 ProofBatch0054 ProofBatch0040 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0002 ProofBatch0024 ProofBatch0003 ProofBatch0011 ProofBatch0051 ProofBatch0044 ProofBatch0006 ProofBatch0023 ProofBatch0045 ProofBatch0046 ProofBatch0055 ProofBatch0039 ProofBatch0036 ProofBatch0034 ProofBatch0014 ProofBatch0035 ProofBatch0021 ProofBatch0029 ProofBatch0053 ProofBatch0063 ProofBatch0038 ProofBatch0049 ProofBatch0032 ProofBatch0018 ProofBatch0037 ProofBatch0025 ProofBatch0001 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0022 ProofBatch0020 ProofBatch0057 ProofBatch0060 ProofBatch0026 ProofBatch0059 ProofBatch0005 ProofBatch0010 ProofBatch0061 ProofBatch0009 ProofBatch0056 ProofBatch0058 ProofBatch0041 ProofBatch0004 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
Module QDG.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qas7 Qat QhP Qek QoC QmI Qa9 Qau QQ QG QJ Qaf QY Qab Qac QU Qad Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance) (dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yo src).
Hypothesis Dst:Ya start(strlit "dst")(Yo dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:Yaw src=Yaw dst.
Hypothesis Unique:List.NoDup(map Yo(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Definition Ye4Y(s:state 64 F):=exists h a,Yn s h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\ Yeq s h owns(pre++Yd7 dst a::post) /\ forall b n x,Yop owns(pre++post)b n ->YD b n x ->memory s x=memory start x.
Lemma Ye4Z s t rv:reached union_body start setter s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->Ye4Y(Yj s) ->Ye4Y(Yj t).
Proof.
intros At Run(h&a&H&A& (Low&Hi) &Group&Same).
change(Yeq s h owns(pre++Yd7 dst a::post))in Group.
assert(Inside:List.In src(pre++Yd7 dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(Ye4X s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Yblg initial start s(Yo src)(Yo dst)_(proj1 M)Root Src Dst At Rows)as(key&value&T&K&V&Fit&Query).
assert(ND:List.NoDup(map Yo(pre++Yd7 dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
destruct(Ycy7 s t h owns pre(Yd7 dst a)post key value rv Group ND ltac:(intros b n O;specialize(Bounds b n O);lia)ltac:(change(Yaw(Yd7 dst a))with(Yaw dst);rewrite<-Width;intros x Q;destruct(Query x Q)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell])ltac:(change(Yaw(Yd7 dst a))with(Yaw dst);rewrite<-Width;exact Fit)H A Hi(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))T K V Run)as(stop&new&P&Al&Span&Kept&Keep).
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem Ye4a t rv:Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yeq start hp owns(pre++dst::post) ->evaluate(union_body,start)=(Some(panSem.Return rv),t) ->Ye4Y t.
Proof.
intros H A Hi G Run;apply(YblH start Ye4Y(YN _ _(proj1 M)_ _ Root)Ye4Z t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|intros;reflexivity]]]].
Qed.
End Union.
End QDG.
Module Qas8.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm Qcx QJ Qab Qad QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QdY.
Definition active_record_cells(bs tx:word 64)(members:list table_instance)(x:word 64):=YD bs 80 x \/YD tx 72 x \/exists r b len,List.In r members/\YV r b len/\YD b len x.
Lemma Ye4b {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:Ya6 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall old fresh,List.Forall2(YaU en bs) (block_rows++[YaL])old ->List.Forall2(YaU en tx)tx_rows fresh ->Yeq en hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall x,active_record_cells bs tx(old++fresh)x ->memory last x=memory en x) ->Ya6 last bs pl rows n bo arr tx log builder.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Old old fresh Block Tx Gr).
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(YyO en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End Qas8.
Module QKV.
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
Import Qkb QT QJ QZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QaL QED.
Definition Ypx {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\ Yan s ts 32 tab/\Yl s tab 24=Word(n2w 0).
Definition field_load name off:exp 64:=panLang.Load One(panLang.Op asm.Add[Var Global(strlit name);panLang.Const(n2w off)]).
Lemma Ye4c {F}(s:state 64 F)name base off tab:FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->Yan s base off tab ->eval s(field_load name off)=Some(ValWord tab).
Proof. intros G(D&V);cbn[field_load eval extra.OPT_MMAP];rewrite G;change(mem_load One(base+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold Yl in V;now rewrite V|contradiction]. Qed.
Definition YTb:=Dec(strlit "outer")One(field_load "ts" 32) (Dec(strlit "bouter")One(field_load "bs" 32)Ye02).
Definition Ye4d(p:prog 64):=match p with|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_get" /\k=strlit "bouter") |panLang.Call _ f[Var Local k;_]=>bool_decide(f=strlit "htab_union_into" /\k=strlit "binner") |_=>false end.
Section Selected.
Variable site:prog 64.
Hypothesis selected:Ye4d site=true.
End Selected.
End QKV.
Module Qas9.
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
Import Qkb QN QT QJ Qav Qbs.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QED QKV.
Definition Ye4e(p:prog 64):=match p with|Dec k _(panLang.Load _(panLang.Op asm.Add[Var Global g;panLang.Const off]))_=>bool_decide(k=strlit "outer" /\g=strlit "ts" /\off=n2w 32) |_=>false end.
Example storage_decl_checks:forallb(YaD Ye4e Ye01)(functions guestAst)=true/\ excludes_site Ye4e Ye01(Dec(strlit "bouter")One(field_load "bs" 32)Ye02)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ye4f {F}(s dest:state 64 F)p q:reached(Seq p q)s YTb dest ->code s=Yi ->excludes_site Ye4e Ye01 p=true ->exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t YTb dest.
Proof.
intros R C Closed;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaR _ _(proj1 storage_decl_checks)_ _ _ _ C Closed Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]].
Qed.
End Qas9.
Module QV6.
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
Import Qkb QT QJ QU QZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QED Qas9 QKV Qef.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qa1 Qab.
Lemma Ye4g {F}(s t:state 64 F)rv:Ypx s ->evaluate(YTb,s)=(Some(panSem.Return rv),t) ->Yj t=Yj s.
Proof.
intros(ts&tab&Ts&Slot&Count)Run;unfold YTb in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&A& ->);rewrite(Ye4c _ "ts" ts 32 tab Ts Slot)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(b&u1&_&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cap&u2&LoadedValue&D& ->).
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with Ya ?st _ _=>change(mem_load One(tab+(n2w 24+n2w 0))%w(memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yl in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(ix&last& [= <-] &Loop& ->).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
rewrite(evaluate_eqn(While _ _))in Loop;cbn[evaluate_body eval set_var set_locals locals]in Loop;rewrite !FLOOKUP_UPDATE in Loop.
cbn[negb]in Loop;rewrite evaluate_eqn in Loop;injection Loop as _<-;reflexivity.
Qed.
End QV6.
Module QasA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaax QhX QED QbV QT QU QQ Qae Qad QdY Qat Qau QaQ QaT.
Open Scope N_scope.
Theorem Ye4h {F}(s t:state 64 F)bo arr idx w dest key val ret hp a d e(owns:word 64->N->Prop):mapped s ->withdrawal_tables s bo arr idx w ->Yn s hp ->Yeq s hp owns(Ycya w a d e) -> (forall b n,Y0Y w bo arr b n ->owns b n) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop a' d' e',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yeq t stop owns(Ycya w a' d' e') /\ (forall b n cell,owns b n ->YD b n cell ->memory t cell=memory s cell).
Proof.
intros M State Hp Group RowIncluded Bounds Select Low Before T K V Run.
destruct State as(old&aa&dd&ee&P&Al&Fit&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&_).
unfold Yn in P;rewrite Hp in P;injection P as<-.
pose proof(Yd3C w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=YnT dest a \/target=YnT dest d \/target=YnT dest e -> (forall q,List.In q others ->Yo target<>Yo q) -> (forall q,List.In q(target::others) ->List.In q(Ycya w a d e)) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yeq t stop owns(Yd7 target new::others) /\(forall b n cell,owns b n ->YD b n cell ->memory t cell=memory s cell)).
{ intros target others Which Diff Included.
assert(Group':Yeq s hp owns(target::others))by(exact(Ycxz _ _ _ _ _ Included Group)).
assert(Addr:Yo target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:Yaw target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(YcUd s t hp owns target others key val ret Group' Diff Bounds ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b&n&O&C);exists b,n;split;[left;exact(RowIncluded _ _ O)|exact C])ltac:(rewrite Bytes;exact Span)Hp Al Fit M ltac:(rewrite Addr;exact T)K V Run)as(stop&new&H&A&R&Gr&Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Owned C;apply(Frame b n cell);[left;exact Owned|exact C]. }
Ltac withdrawal_suffix_diff:=intros q[<-|[<-|[]]]Eq;apply(f_equal w2n)in Eq;cbn[YnT Yo]in Eq;lia.
Ltac suffix_members:=intros q;cbn[Ycya List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work(YnT(w_bt w)a)[YnT(w_rd w)d;YnT(w_wr w)e](or_introl eq_refl)ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,new,d,e;auto 8.
- destruct(Work(YnT(w_rd w)d)[YnT(w_bt w)a;YnT(w_wr w)e](or_intror(or_introl eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,a,new,e;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply Ycxz;[|exact G];suffix_members.
- destruct(Work(YnT(w_wr w)e)[YnT(w_bt w)a;YnT(w_rd w)d](or_intror(or_intror eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,a,d,new;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply Ycxz;[|exact G];suffix_members.
Qed.
End QasA.
Module QasB.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qat Qa9 QgR.
Open Scope N_scope.
Lemma Ye4i {F}(s:state 64 F)h1 h2 tab key1 key2 stride1 stride2 a1 a2:Y0I s h1 tab key1 stride1 a1 ->Y0I s h2 tab key2 stride2 a2 ->a1=a2.
Proof.
destruct a1 as[k1 n1 o1 half1],a2 as[k2 n2 o2 half2].
intros(_&_&_&_&E1&pos1&next1&live1&slots1&L1&H1&_) (_&_&_&_&E2&pos2&next2&live2&slots2&L2&H2&_).
cbn[Yde array_keys array_nodes array_order array_half]in*.
destruct L1 as(_&_&_&_&_&_&_& (_&K1) & (_&N1) &_& (_&O1)).
destruct L2 as(_&_&_&_&_&_&_& (_&K2) & (_&N2) &_& (_&O2)).
pose proof(proj2(H1 80 _(or_intror(or_intror(or_introl eq_refl)))))as C1.
pose proof(proj2(H2 80 _(or_intror(or_intror(or_introl eq_refl)))))as C2.
rewrite C1 in C2;injection C2 as Eq.
change((2*half1)mod dimword 64=(2*half2)mod dimword 64)in Eq.
change(w2n o1+(2*half1+1)*8<=w2n h1)in E1;change(w2n o2+(2*half2+1)*8<=w2n h2)in E2.
rewrite !N.mod_small in Eq by(first[pose proof(w2n_lt h1);lia|pose proof(w2n_lt h2);lia]).
assert(half1=half2)by lia;congruence.
Qed.
End QasB.
Module QasC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaZg Qnb QcM QaE QaT Qa0 Qei QbV QeZ QaL QZ Qa9 Qat QgR QasB Qad QaQ Qan.
Open Scope N_scope.
Lemma Ye4j {F}(s:state 64 F)buf log bs bt bo arr ts hp:YzY s ts bs bt(journal_output_regions buf log bo arr) ->w2n buf+64<=w2n log ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->w2n(Yac ts(n2w 72))=w2n ts+72 ->records_in_order s ts(Yac ts(n2w 72))hp tx_rows ->exists rd wr storage a d e,Yan s ts 8 rd/\Yan s ts 16 wr/\Yan s ts 32 storage/\ w2n ts+72<=w2n rd/\w2n rd+88<=w2n wr/\w2n wr+88<=w2n storage/\w2n storage+88<=w2n hp/\ exists suffix,w2n wr+88<=w2n suffix/\w2n suffix<=w2n storage/\ (forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yan s ts(record_offset row)tab/\w2n suffix<=w2n tab/\w2n tab+88<=w2n hp/\Yl s tab 24=Word(n2w 0)) /\ Yeq s hp(fun b n=>YcyU buf log bs bo arr ts storage b n \/ (b=suffix/\n=w2n hp-w2n suffix))[YnT bt a;YnT rd d;YnT wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct(YcyV s buf log bs bt bo arr ts hp Block Key Log Out Buf Step Rows)as(rd&wr&storage&a&d&e&Read&Write&Slot&Lr&Lw&Ls&End& (Items&Pairs)).
pose proof Block as(_&_&Floor&OldGap&OldEnd&_).
change(w2n YG)with 2701132496 in Floor.
destruct Rows as(rd' &endr&Rlo& (Rslot&Rsize&Rt) &Rtop&wr' &endw&Wlo& (Wslot&Wsize&Wt) &Wtop&More).
destruct Read as(Rdom&Rword);destruct Write as(Wdom&Wword).
destruct Rslot as(_&RA);destruct Wslot as(_&WA).
change(Yl s ts 8=Word rd')in RA;change(Yl s ts 16=Word wr')in WA.
rewrite Rword in RA;injection RA as<-;rewrite Wword in WA;injection WA as<-.
assert(Span:forall tab h rr aa aa',YaB s h(YnT tab aa') ->YaB s hp(YnT tab aa) ->YV(YnT tab aa)rr=YV(YnT tab aa')rr).
{ intros tab h rr aa aa' (B1&W1&L1&C1)(B2&W2&L2&C2).
assert(Eq:aa=aa')by(eapply Ye4i;[apply YL9;exact C2|apply YL9;exact C1]).
now subst. }
destruct(Ycm4 _ _ _ _ _ Block)as(ab&BR&_).
destruct(Ycm3 _ _ _ _ Rt ltac:(unfold sourceBase;lia))as(ar&RR&_).
destruct(Ycm3 _ _ _ _ Wt ltac:(unfold sourceBase;lia))as(aw&WR&_).
assert(Later:forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yan s ts(record_offset row)tab/\w2n endw<=w2n tab/\w2n tab+88<=w2n hp/\Yl s tab 24=Word(n2w 0)).
{ intros row In;destruct(YcRs _ _ _ _ _ row In More)as(tab&end_&Lo& (Place&Size&ks&ns&ord&half&Layout&_) &Hi).
destruct Layout as(_&_&_&_&_&_&_&_&_& (_&Count) &_);exists tab;split;[exact Place|split;[exact Lo|split;[lia|exact Count]]]. }
assert(Suf:w2n endw<=w2n storage).
{ set(row:=Build_record_table 32 20 24 8).
destruct(Later row ltac:(unfold row;cbn[tx_rows List.tl List.In];tauto))as(x& (_&X) &Le&_).
change(Yl s ts 32=Word x)in X;rewrite(proj2 Slot)in X;injection X as<-;exact Le. }
exists rd,wr,storage,a,d,e;split;[exact(conj Rdom Rword)|split;[exact(conj Wdom Wword)|split;[exact Slot|split;[exact Lr|split;[exact Lw|split;[exact Ls|split;[exact End|]]]]]]].
exists endw;split;[lia|split;[exact Suf|split;[exact Later|]]].
split;[|exact Pairs];intros q In;destruct(Items q In)as(Ready&Apart).
split;[exact Ready|intros b n c k[Owned|(-> & ->)]Seg;[exact(Apart _ _ _ _ Owned Seg)|right]].
destruct In as[<-|[<-|[<-|[]]]];first[rewrite(Span _ _ _ _ _ BR Ready)in Seg;pose proof(Ydw _ _ _ _ _ BR Seg);lia|rewrite(Span _ _ _ _ _ RR Ready)in Seg;pose proof(Ydw _ _ _ _ _ RR Seg);lia|rewrite(Span _ _ _ _ _ WR Ready)in Seg;pose proof(Ydw _ _ _ _ _ WR Seg);lia].
Qed.
End QasC.
Module QasD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaZg QcM QaT Qa0 Qei QbV QaL QZ Qa9 Qat QaQ.
Open Scope N_scope.
Import QasC QED Qc4 QG QQ QJ Qai Q6s Qae QjP Qbz.
Lemma Ye4k {F}(start s t:state 64 F)lower bo arr idx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YE9 s bo arr idx ->exists hp buf log bs bt ts,FLOOKUP(globals s)sk_key=Some(ValWord buf) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yan t bs 72 bt/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\Yn t hp/\ exists rd wr storage a d e,Yan t ts 8 rd/\Yan t ts 16 wr/\Yan t ts 32 storage/\ w2n ts+72<=w2n rd/\w2n rd+88<=w2n wr/\w2n wr+88<=w2n storage/\w2n storage+88<=w2n hp/\ exists suffix,w2n wr+88<=w2n suffix/\w2n suffix<=w2n storage/\ (forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yan t ts(record_offset row)tab/\w2n suffix<=w2n tab/\w2n tab+88<=w2n hp/\Yl t tab 24=Word(n2w 0)) /\ Yeq t hp(fun b n=>YcyU buf log bs bo arr ts storage b n \/ (b=suffix/\n=w2n hp-w2n suffix))[YnT bt a;YnT rd d;YnT wr e].
Proof.
intros M B At U P Cut Run S;destruct S as(hp&buf&log&bs&bt&H&Sk&J&Cap&Low&Key&Past&Gap&Fields&Rows).
destruct(Ys3 start s t lower M B At U P Cut Run)as(base&Ptr&Ts&Frame).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPJ start s t M B At Run)as(owner&stop&Lo&Step&Tx&Q&Al&Span&New).
rewrite Ts in Tx;injection Tx as<-.
pose proof(Ycup s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_&_& (h&Ph&Fit&Hi) &_);rewrite H in Ph;injection Ph as<-.
exists stop,buf,log,bs,bt,hp;split;[exact Sk|split;[exact J|split;[exact(proj1 Old)|split;[exact(proj1(proj2 Old))|split;[exact Ts|split;[exact Q|]]]]]].
exact(Ye4j t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New).
Qed.
End QasD.
Module QasE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaax QhX QED QT QU QQ Qae Qat Qau QaQ QaT.
Open Scope N_scope.
Import QasA Qa0 QZ QaL Qaa.
Definition Ye4l {F}(s:state 64 F)tx(suffix stop:word 64):=forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yan s tx(record_offset row)tab/\w2n suffix<=w2n tab/\w2n tab+88<=w2n(stop:word 64) /\Yl s tab 24=Word(n2w 0).
Definition Ye4m w bo arr(suffix stop:word 64)b n:=Y0Y w bo arr b n \/(b=suffix/\n=w2n stop-w2n suffix).
Definition Ye4n {F}(s:state 64 F)w bo arr(suffix stop:word 64):=w2n(w_ts w)+72<=w2n suffix/\88<=w2n suffix/\w2n suffix+88<=w2n stop/\Ye4l s(w_ts w)suffix stop/\ exists hp a d e,Yn s hp/\w2n stop<=w2n hp/\ Yeq s hp(Ye4m w bo arr suffix stop)(Ycya w a d e).
Lemma Ye4o {F}(s t:state 64 F)w suffix stop:Ye4l s(w_ts w)suffix stop ->w2n(w_ts w)+72<dimword 64 ->memaddrs t=memaddrs s -> (forall b n cell,((b=w_ts w/\n=72) \/ (b=suffix/\n=w2n stop-w2n suffix)) ->YD b n cell ->memory t cell=memory s cell) ->Ye4l t(w_ts w)suffix stop.
Proof.
intros Rows Fit Domain Frame row In;destruct(Rows row In)as(tab& (D&W) &Lo&Hi&Count).
assert(Off:record_offset row+8<=72)by(cbn[tx_rows List.tl List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];lia).
assert(Ptr:Yl t(w_ts w)(record_offset row)=Yl s(w_ts w)(record_offset row)).
{ unfold Yl;apply(Frame(w_ts w)72);[left;auto|unfold YD;rewrite Yq by lia;lia]. }
assert(C:Yl t tab 24=Yl s tab 24).
{ unfold Yl;apply(Frame suffix(w2n stop-w2n suffix));[right;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt stop);lia);lia]. }
exists tab;split;[split;[rewrite Domain;exact D|now rewrite Ptr]|exact(conj Lo(conj Hi(eq_trans C Count)))].
Qed.
Theorem Ye4p {F}(s t:state 64 F)bo arr idx w suffix stop dest key val ret:mapped s ->withdrawal_tables s bo arr idx w ->Ye4n s w bo arr suffix stop -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ye4n t w bo arr suffix stop.
Proof.
intros M State(Order&Low&Room&Rows&hp&a&d&e&H&Top&Group)Select L Bound T K V Run.
pose proof(Yd3B s bo arr idx w hp State H)as Size.
set(owns:=Ye4m w bo arr suffix stop)in*.
assert(Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(intros b n[Old|(-> & ->)];[exact(Size _ _ Old)|lia]).
destruct(Ye4h s t bo arr idx w dest key val ret hp a d e owns M State H Group ltac:(intros;left;assumption)Bounds Select L Bound T K V Run)as(next&a' &d' &e' &N&Al&Span&G&Fm).
assert(End:w2n(w_ts w)+72<dimword 64).
{ destruct(Size(w_ts w)72 ltac:(apply YcyZ;unfold header_segment;auto));pose proof(w2n_lt hp);lia. }
split;[exact Order|split;[exact Low|split;[exact Room|split;[|]]]].
- apply(Ye4o s t w suffix stop Rows End(proj1(evaluate_invariants _ _ _ _ Run))).
intros b n x Sel C;apply(Fm b n x);[destruct Sel as[(-> & ->)|Suf];[left;apply YcyZ;unfold header_segment;auto|right;exact Suf]|exact C].
- exists next,a',d',e';split;[exact N|split;[lia|exact G]].
Qed.
End QasE.
Module QUI.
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
Import Qkb QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QED Qas9 QKV Qef.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QV6 QaT Qa0 QED.
Definition YNB off:=panLang.Call(Some(None,None))(strlit "htab_union_into")[field_load "bs" off;field_load "ts" off].
End QUI.
Module QM4.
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
Import Qkb QT QJ QZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QaL QED Qas9 QKV Qef.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QV6 QasE QaT Qa0 QUI QED.
Definition Yvp {F}(s:state 64 F)(ts:word 64)(pins:list(N*word 64)):=forall off tab,List.In(off,tab)pins ->Yan s ts off tab/\Yl s tab 24=Word(n2w 0).
Definition YFf(ts cell:word 64)(pins:list(N*word 64))(a:word 64):=a=cell \/a=(ts+n2w 16)%w \/exists off tab,List.In(off,tab)pins/\(a=(ts+n2w off)%w \/a=(tab+n2w 24)%w).
Lemma Ye4q {F}(s t:state 64 F)ts cell pins:Yvp s ts pins ->memaddrs t=memaddrs s -> (forall a,YFf ts cell pins a ->memory t a=memory s a) ->Yvp t ts pins.
Proof.
intros Rows D Keep off tab In;destruct(Rows off tab In)as((Dom&Slot) &Zero).
assert(Ptr:YFf ts cell pins(ts+n2w off)%w)by(right;right;exists off,tab;auto).
assert(Count:YFf ts cell pins(tab+n2w 24)%w)by(right;right;exists off,tab;auto).
split;[split;[now rewrite D|unfold Yl in*;now rewrite Keep by exact Ptr]|unfold Yl in*;now rewrite Keep by exact Count].
Qed.
Definition Ye4r {F}(s:state 64 F)w suffix stop:Ye4l s(w_ts w)suffix stop ->exists pins,map fst pins=[24;32;48] /\Yvp s(w_ts w)pins.
Proof.
intros Rows.
destruct(Rows(Build_record_table 24 52 56 32)ltac:(cbn[tx_rows List.tl List.In];tauto))as(x&A&_&_&B).
destruct(Rows(Build_record_table 32 20 24 8)ltac:(cbn[tx_rows List.tl List.In];tauto))as(y&C&_&_&D).
destruct(Rows(Build_record_table 48 32 32 8)ltac:(cbn[tx_rows List.tl List.In];tauto))as(z&E&_&_&G).
exists[(24,x);(32,y);(48,z)];split;[reflexivity|intros off tab[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];auto].
Qed.
End QM4.
Module QUC.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QED QiN Qcx QbE Qa0 Qae Qaa QbO Qc2 Qau QZ.
Open Scope N_scope.
Import QbV QaT Qat QaQ Qa9 QbE.
Import lemmas.
Import Parameters.
Import QM4.
Definition Y57(pins:list(N*word 64)):=forall off tab,List.In(off,tab)pins ->List.In off(map record_offset tx_rows).
Lemma Ye4s off:List.In off(map record_offset tx_rows) ->off+8<=72.
Proof.
cbn[tx_rows map record_offset List.In];intro H.
repeat(destruct H as[<-|H];[lia|]);contradiction.
Qed.
Lemma Ye4t pins:map fst pins=[24;32;48] ->Y57 pins.
Proof.
intros Off off tab In.
assert(H:List.In off[24;32;48])by(rewrite<-Off;exact(in_map fst pins(off,tab)In)).
destruct H as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.
Lemma Ye4u {F}(en:state 64 F)bs pl rows n bo arr tx log builder hp cell pins:Ya6 en bs pl rows n bo arr tx log builder ->Yn en hp ->88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs<=w2n tx ->Y57 pins -> (forall off tab,List.In(off,tab)pins ->Yl en tx off=Word tab) ->forall a,YFf tx cell pins a ->w2n cell<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&H&A&Hi&BsFit&TxFit&Bs&Ts&B&T&Unique&Gr&Bounds)Ptr Low High Order Offsets Slots a Pin.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct Pin as[->|[->|(off&tab&Pin&Sel)]];[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
pose proof(Offsets off tab Pin)as Row.
pose proof(Ye4s off Row)as Off.
destruct Sel as[->| ->];[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
apply in_map_iff in Row as(spec& <- &Member).
destruct(Ybv en tx _ _ spec T Member)as(pre&peer&post&Eq& (_&Field) &_).
rewrite(Slots _ _ Pin)in Field;injection Field as Addr.
assert(I:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer I)as(Ready&Apart).
assert(Head:YV peer(Yo peer)88)by(left;auto).
pose proof(proj2(Ydw en hp peer _ _ Ready Head))as Bound.
assert(Prefix:YdP(YbE bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
specialize(Apart _ _ _ _ Prefix Head);unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Base;rewrite<-Addr in*;rewrite Yq by(pose proof(w2n_lt hp);lia).
assert(88<=sourceBase)by(vm_compute;discriminate);lia.
Qed.
End QUC.
Module Qnr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas8 QM4 QbE Qa0 Qbi Qat QbV Qa9 Qaa Qau QCK QaT QUC.
Open Scope N_scope.
Definition YPu(bs tx:word 64)(members:list table_instance)b len:= (b=n2w 88/\len=w2n bs+80-88) \/(b=tx/\len=72) \/exists peer,List.In peer members/\YV peer b len.
Lemma Ye4v {F}(s:state 64 F)bs tx cell pins old fresh hp owns:88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->Y57 pins ->Yvp s tx pins ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall a,active_record_cells bs tx(old++fresh)a \/YFf tx cell pins a ->exists b len,YPu bs tx(old++fresh)b len/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YD b len a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group.
assert(Prefix:forall a,88<=w2n a ->w2n a+8<=w2n bs+80 ->exists b len,YPu bs tx(old++fresh)b len/\88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YD b len a).
{ intros a L R;exists(n2w 88),(w2n bs+80-88);split;[left;auto|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Tx:forall a,YD tx 72 a ->exists b len,YPu bs tx(old++fresh)b len/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YD b len a).
{ intros a W;exists tx,72;split;[right;left;auto|split;[lia|split;[lia|exact(conj Fit W)]]]. }
assert(Peer:forall r b len a,List.In r(old++fresh) ->YV r b len ->YD b len a ->exists base size,YPu bs tx(old++fresh)base size/\88<=w2n base/\24<=size/\w2n base+size<=w2n hp/\YD base size a).
{ intros r b len a In Seg W;destruct(proj1(proj1 Group r In))as(Base&Width&Wide&Content).
destruct(Yh1 s hp _ _ _ _ Content Base Wide b len Seg)as(L&Size&End).
exists b,len;split;[right;right;exists r;auto|auto]. }
intros a[[B|[T|(r&b&len&R&Seg&Cell)]]|[->|[->|(off&tab&Pin&Sel)]]].
- apply Prefix;unfold YD in B;lia.
- exact(Tx a T).
- exact(Peer r b len a R Seg Cell).
- apply Prefix;lia.
- apply Tx;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Off off tab Pin)as Row.
pose proof(Ye4s off Row)as Room.
destruct Sel as[->| ->].
+apply Tx;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply in_map_iff in Row as(spec& <- &Inside).
destruct(Ybv s tx _ _ spec Rows Inside)as(xs&r&ys&Seq& (_&Field) &_).
rewrite(proj2(proj1(Pins _ _ Pin)))in Field;injection Field as Eq;subst tab.
assert(R:List.In r(old++fresh))by(apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:YV r(Yo r)88)by(left;auto).
apply(Peer r(Yo r)88 _ R Seg);unfold YD.
pose proof(Ydw s hp r _ _(proj1(proj1 Group r R))Seg);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Ye4w {F}(s:state 64 F)bs tx cell pins old fresh hp owns h r:88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->Y57 pins ->Yvp s tx pins ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->w2n hp<=w2n h ->Yau(YPu bs tx(old++fresh))r ->forall a,active_record_cells bs tx(old++fresh)a \/YFf tx cell pins a ->Ydg2 h r a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group Grow Frame a Owned.
destruct(Ye4v s bs tx cell pins old fresh hp owns Low Prior Before Fit Off Pins Rows Group a Owned)as(b&len&Region&L&Size&End&Cell).
exists b,len;split;[exact L|split;[exact Size|split;[lia|split;[exact(proj1(YfV _ _)Frame b len Region)|exact Cell]]]].
Qed.
End Qnr.
Module QasF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbi Qat QbV Qa9 Qau QaT.
Open Scope N_scope.
Import Parameters.
Import Qas Qfi QfS Qb5 QbO Qnr Qeg.
Theorem Ye4x {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->initialized_builder_tables s builder buf builder_rows ->Yeq s hp(YbE bs pl rows n log bo arr(BuilderArena builder)hp)members ->exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) /\ Yaw r=28/\w2n builder<=w2n(Yo r) /\YaB s hp r/\Yau(YPu bs hp members)r/\ Yau(fun b len=>b=buf/\len=64)r.
Proof.
intros Low Before Fit Tables Group.
set(spec:=Build_builder_table(strlit "bal_idx_accts")28 32).
destruct(builder_table_at s builder buf builder_rows spec Tables ltac:(right;left;reflexivity))as(tab&last&Name&Lo&Bounds&Empty).
destruct(YcmB s tab last(Build_record_table 0 28 32 32)ltac:(lia)ltac:(split;[change(YlI 28);unfold YlI;tauto|split;[vm_compute;discriminate|reflexivity]])Empty)as(r&Addr&Size&Stride&Ready).
pose proof Ready as(Base&Width&Wide&Content).
assert(Span:forall b len,YV r b len ->w2n tab<=w2n b/\w2n b+len<=w2n last).
{ intros b len Seg;rewrite<-Addr;exact(Ydw s last r b len Ready Seg). }
exists r;split;[rewrite Addr;exact Name|split;[exact Size|split;[rewrite Addr;lia|split]]].
- split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu s s last hp _ _ _(table_lanes r)_ Content ltac:(lia)Width eq_refl eq_refl eq_refl _);reflexivity.
- assert(Slab:YbE bs pl rows n log bo arr(BuilderArena builder)hp builder(w2n hp-w2n builder))by(unfold YbE;cbn[YqB builder_base];tauto).
split.
+intros b len c k Own Seg;destruct(Span c k Seg)as(L&H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer&In&PeerSeg)]].
*left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
*right;lia.
*destruct(proj1 Group peer In)as(_&Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold YU in*;lia.
+intros b len c k(-> & ->)Seg;right;specialize(Span c k Seg);lia.
Qed.
End QasF.
Module QhF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY QgC Qab Qbi Qat QfS Qfi QbO Qqm QasF Qnr Qb5.
Import alignment.
Definition YJT {F}(s:state 64 F)bs pl rows n bo arr:=exists hp log buf items r,Yn s hp/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n hp/\ List.Forall2(YaU s bs)(block_rows++[YaL])items/\ Yeq s hp(YDn bs pl rows n log bo arr buf)items/\List.NoDup(map Yo items) /\ (forall b len,YDn bs pl rows n log bo arr buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) /\Yaw r=28/\w2n arr+128<=w2n(Yo r) /\ YaB s hp r/\Yau(YPu bs hp items)r/\Yau(fun b len=>b=buf/\len=64)r.
Theorem Ye4y {F}(s:state 64 F)bs pl rows n bo arr:sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->YVT s(w2n arr+128) ->YHZ s bs pl rows n bo arr ->YJT s bs pl rows n bo arr.
Proof.
intros Low Before(lo&key&stop&_&_&Align&_&Name&_) (hp&log&builder&buf&items&H&J&Buf&Tables&Start&Fit&Bl&Gr&ND&Bounds).
rewrite Buf in Name;injection Name as<-.
destruct(Ye4x s bs pl rows n log bo arr builder hp buf items Low ltac:(lia)Fit Tables Gr)as(r&Index&Width&Order&Ready&Apart&Scratch).
pose proof(Ycxx s builder_rows buf builder Tables)as B.
exists hp,log,buf,items,r;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Align|split;[lia|split;[exact Fit|split;[exact Bl|]]]]]]].
split;[exact(Ye4W s bs pl rows n log bo arr builder hp buf items B Fit Gr)|split;[exact ND|split;[|exact(conj Index(conj Width(conj(N.le_trans _ _ _ Start Order)(conj Ready(conj Apart Scratch)))))]]].
intros b len Own;destruct(Ye4V bs pl rows n log bo arr builder hp buf B Fit b len Own)as[(base&size&Cover&L&R&Min)|Same];[specialize(Bounds _ _ Cover);lia|exact(Bounds _ _ Same)].
Qed.
End QhF.
Module QcC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbi Qat Qa9 QaT.
Open Scope N_scope.
Import Parameters.
Import QfS QaJ QgR QcF.
Lemma YaQ {F}(s:state 64 F)hp r:YaB s hp r ->Ybl s hp r.
Proof.
intros(L&W&S&C);exact(conj L(conj W(conj S(YL9 _ _ _ _ _ _ C)))).
Qed.
Lemma Yv9 {F}(s:state 64 F)hp top base specs xs ys:List.Forall2(YaU s base)specs xs ->List.Forall2(YaU s base)specs ys -> (forall r,List.In r xs ->YaB s hp r) ->(forall r,List.In r ys ->YaB s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaU s base spec ?peer|-_=>assert(E:r=peer)by(apply(Yba s hp top r peer(YaQ s hp r(Rx r(or_introl eq_refl))) (YaQ s top peer(Ry peer(or_introl eq_refl))));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Lemma Yrs {F}(s:state 64 F)hp top bs tx bspec tspec old fresh xs ys owns frame:List.Forall2(YaU s bs)bspec old ->List.Forall2(YaU s tx)tspec fresh ->Yeq s hp owns(old++fresh) ->List.Forall2(YaU s bs)bspec xs ->List.Forall2(YaU s tx)tspec ys ->Yeq s top frame(xs++ys) ->old=xs/\fresh=ys.
Proof.
intros B T G B' T' G';split.
- refine(Yv9 s hp top bs _ old xs B B' _ _);intros q In.
+exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In)))).
+exact(proj1(proj1 G' q(in_or_app _ _ _(or_introl In)))).
- refine(Yv9 s hp top tx _ fresh ys T T' _ _);intros q In.
+exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In)))).
+exact(proj1(proj1 G' q(in_or_app _ _ _(or_intror In)))).
Qed.
End QcC.
Module QasG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaL QaJ Qat Qau Qa9.
Open Scope N_scope.
Definition Ypu {F}(s:state 64 F)cap bo out bs r:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72(Yo r) /\ 88<=w2n bs/\w2n bs+80<=w2n cap/\88<=w2n bo/\Ybl s cap r/\Qat.table_stride r=24/\ (let ar:=table_arrays_at r in YoY bo 72(Yo r)(array_keys ar)(array_nodes ar)(array_order ar)(Yde ar)(Qat.table_stride r)) /\ (bs+n2w 72)%w<>(out+n2w 40)%w/\ forall b n a,YV r b n ->YD b n a ->a<>(out+n2w 40)%w.
End QasG.
Module QasH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QasG QaJ Qaa Qat Qau QaL Qa9.
Open Scope N_scope.
Theorem Ye4z {F}(s t:state 64 F)cap hp bs bo out r q:Ypu s cap bo out bs r ->Ybl t hp q ->Yo q=Yo r ->table_stride q=table_stride r ->w2n cap<=w2n hp ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->Yan t bs 72(Yo r) ->w2n bo+72<=w2n cap ->w2n out+48<=w2n cap -> (q=r \/w2n cap<=w2n(array_keys(table_arrays_at q))) ->Ypu t hp bo out bs q.
Proof.
intros(Bs&_&BL&BH&Lo&_&Stride&Outside&Miss&Sep)New Address Width Grow Name Slot Bo Out Placement.
split;[now rewrite Name|split;[now rewrite Address|split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|split;[congruence|]]]]]]].
destruct Placement as[->|Keys];[auto|].
pose proof New as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&_).
destruct Lay as((H&N&O) &Tk&Kn&_).
destruct Outside as(Header&_).
split.
- unfold YoY;split;[now rewrite Address|].
unfold YU;repeat split;left;lia.
- split;[exact Miss|].
intros b n a[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]Cell.
+eapply(Sep(Yo r)88 a);[left;auto|now rewrite<-Address].
+unfold YD in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
+unfold YD in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
+unfold YD in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
Qed.
End QasH.
Module QasI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ QbW Qav Qdc QbU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHp Qfm QbU Qdh.
Definition Ye50:list(exp 64):=[Var Local(strlit "key");Const(n2w 32);Var Local(strlit "h")].
Definition Ye51:=Call(Some(None,None))(strlit "keccak256")Ye50.
Definition Ye52:=match find_binding(strlit "h")(Yh guestFn_ws_get_storage)with|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition Ye53(p:prog 64):=match p with Call(Some(None,None))f[Var Local k;Const n;Var Local h]=>bool_decide(f=strlit "keccak256") &&bool_decide(k=strlit "key") &&bool_decide(n=n2w 32) &&bool_decide(h=strlit "h")|_=>false end.
Definition Ye54:=Seq Ye51 Ye52.
Definition Ye55(p:prog 64):=match p with Seq a _=>Ye53 a|_=>false end.
Definition Ye56(p:prog 64):=match p with DecCall _ _ _ _ b=>Ye55 b|_=>false end.
Example storage_hash_sources:Yq5 Ye53 Ye54/\Yq5 Ye55(YcvL(strlit "h")32 Ye54) /\ forallb(YaD Ye56 Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example merge_heap_track:YFd YaY=true.
Proof. vm_compute;reflexivity. Qed.
End QasI.
Module QasJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ Qow.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import string.
Import Ast.
Import Qdc QT QgV QiZ QaQ.
Definition Ye57(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")|_=>false end.
End QasJ.
Module QasK.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ Qav Qow.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import string.
Import Ast.
Import Qdc QT QgV QiZ QaQ.
Definition Ye58(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq")|_=>false end.
Example witness_decoder_observed:forallb(YaD Ye58 Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QasK.
Module QasL.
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
Import QT QN QJ QiB Qc1 Qbe QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH5 ProtectedGlobal Qdc.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Import Qael Qfc Qagw.
Definition Ye59:prog 64:=Call None(strlit "trie_walk")[Var Local(strlit "root");Var Global YaF;Const(n2w 64)].
Example walk_keeps_cells:checked_frame_control YdJG(frame_call(fun _=>false)8)Ye59=true.
Proof. vm_compute;reflexivity. Qed.
End QasL.
Module QasM.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QJ Qaf Qfm Qow Qai QG Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import string.
Import Ast.
Import Qdc Qad QY QdC QT Qae QgV Qar Qcc QiZ QaA QaQ QaNX QasK Q6S.
Example storage_suffix_tracks_floor:YFd Ycy=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye5A {F}(start suffix en t:state 64 F)cap a lower rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy suffix ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->88<=w2n a ->reached Ycy suffix(Yh guestFn_decode_witness_to_mpt)en ->evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return rv),t) ->lower<=clock en ->memory t a=memory en a.
Proof.
intros M B Root U P H Hi Old Low Here Run Time.
destruct(Yqf Ye58 Ycy suffix en _(w2n cap)witness_decoder_observed(YN _ _(proj1 M)_ _ Root)storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(hp&Ptr&Grow&Top).
pose proof(reached_trans _ _ _ _ _ _ Root Here)as At.
assert(A:YZ en).
{ eapply(Yld Ye58 start en(Yh guestFn_decode_witness_to_mpt)lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h&frame&sp&Ps&Ord);pose proof(proj1 Ps)as L;rewrite Ptr in L;injection L as<-.
apply(YcRZ en t hp frame sp rv a(path_mapped _ _ _ _ M At)Ps Ord Run);[lia|].
intro Eq;apply(f_equal w2n)in Eq;change(w2n a=24)in Eq;lia.
Qed.
Import QasJ QasL Qbe Qael QaM QaQ.
Theorem Ye5B {F}(start en t:state 64 F)a lower rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_rlp_validate_items)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n a+8<=w2n Yy ->lower<=clock en ->evaluate(Yh guestFn_rlp_validate_items,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros M B At U P Low Cut Run.
assert(A:YZ en).
{ eapply(Yld Ye57 start en(Yh guestFn_rlp_validate_items)lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h&frame&sp&Ptr&Ord).
destruct(YaCs en t h frame sp rv(path_mapped _ _ _ _ M At)Ptr Ord Run)as(_& (_&_&Cells) &_).
apply Cells;change(w2n a+8<=scratchStart)in Low;destruct Ord as(_&_&Floor&_);lia.
Qed.
Import extra.
Import Qyy QaB.
Lemma Ye5C {F}(s t:state 64 F)buf a rv:code s=Yi ->FLOOKUP(globals s)YRY=Some(ValWord buf) ->w2n buf+64<=w2n a ->evaluate(Yh guestFn_trie_lookup,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C K Low Run;pose proof(w2n_lt a)as Fit.
destruct(YaG(Call(Some(None,None))(strlit "key_to_nibbles")YbpJ)Ye59 s t rv eq_refl Run)as(u&Put&Walk).
pose proof(evaluate_code_invariant _ _ _ _ Put)as Cu.
assert(After:memory t a=memory u a).
{ exact(YdJJ Ye59 u(Yjx a(memory u a)) (fun _=>false)8 _(eq_trans Cu C)ltac:(intros f vs b ls rt Bad;discriminate Bad)walk_keeps_cells u t rv(reached_root _ _)Walk eq_refl). }
rewrite After.
destruct(YbP _ _ _ _ _ Put Logic.I)as(vs&b&ls&rt&val&z&Args&Look&Done&_& ->).
change(FLOOKUP(globals s)YRY=Some(ValWord buf))in K.
cbn[YbpJ extra.OPT_MMAP eval]in Args;rewrite K in Args;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[x|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Done with evaluate(_,?st)=_=>destruct(YaGK st z buf(n2w 32)val eq_refl eq_refl ltac:(change(36<18446744073709551616);lia)ltac:(change(w2n buf+64<=dimword 64);lia)Done)as(_&Keep)end.
apply Keep;right;change(w2n buf+64<=w2n a);exact Low.
Qed.
End QasM.
Module QasN.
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
Import QT QN QJ Qaf Qaq QiB QcT Qae QG QY QQ QU Qbe QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qad QHL QbP QHS QCr Qai QC8 QAl Qzx QIE Q7A Qagv Qar QaM Qcc Qeq QdD QdC Qah7 QgV QasM Q6S.
Theorem Ye5D {F}(start suffix u t:state 64 F)cap a lower rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy suffix ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall key,List.In key YBY ->YiN start key) ->Yn suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->reached Ycy suffix decoder_body u ->evaluate(decoder_body,u)=(Some(panSem.Return rv),t) ->lower<=clock u ->memory t a=memory u a.
Proof.
intros M B Root U P Constants Hp Hi Old At Run Cut.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Floor:YkB(YlB(w2n cap))suffix)by(exists cap;split;[exact Hp|lia]).
destruct checked_decoder_header as(Decl&Parents&Mark).
destruct(Ygm YdJ0(fun _=>false)YdJ1 Decl Parents Ycy suffix u decoder_body C eq_refl eq_refl At Mark)as(site&v&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
assert(Mat:YJK site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybpp _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
assert(Fresh:exists dst,Ya v(strlit "a")dst/\w2n cap<=w2n dst/\w2n dst+56<=w2n Yy).
{ apply(YdUZ Ycy suffix v(w2n cap)Yw0 decode_tail(strlit "a")56 YJK YcOg YcOh);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj2 decode_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&A&Low&End).
pose proof(YdVP v args _ ls rt dst(YN _ _ C _ _ Visit)A Here Enter)as Name.
pose proof Enter as(vs&Args&Look&Tick).
assert(Arenas:YZ v).
{ refine(Yld YJK start v Yw0 lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl All _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- change(lower<=clock v-1)in Cut;lia. }
destruct Arenas as(h&f&sc&Ps&O).
destruct(Yqf YJK Ycy suffix v Yw0 _ decoder_call_allocations C storage_suffix_tracks_floor Floor Visit eq_refl)as(hp&Heap&Above&Top).
pose proof(proj1 Ps)as Ph;rewrite Heap in Ph;injection Ph as<-.
refine(YcvZ start v t Yw0 args decoder_body ls rt rv a dst M B All Here Enter Constants Name ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Run).
exists hp,f,sc;split;[exact Ps|split;[exact O|lia]].
Qed.
End QasN.
Module QasO.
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
Import QT QN QJ Qaq Qav QDJ QiB QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdc.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QasI Qef QGc.
Definition Ye5E f:=existsb(fun k=>bool_decide(f=k))(map strlit["_decode_step";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"compact_to_nibbles";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"_decode_witness_node";"_rlp_validate_items_body";"alloc";"bswap64";"decode_account_from_leaf";"decode_witness_to_mpt";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_from_be";"ws_account_leaf";"ws_get_account_optional";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"]).
Definition Ye5F(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256") &&negb(hash_site p||Ye53 p)|_=>false end.
Example reader_hash_entries:forallb(YaD Ye5F Ye5E)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye5G {F} root(en caller:state 64 F)site args:code en=Yi ->excludes_site Ye5F Ye5E root=true ->reached root en site caller ->YJ site(strlit "keccak256")args ->hash_site site=true \/Ye53 site=true.
Proof.
intros C Check At Here;pose proof(YaR _ _ reader_hash_entries _ _ _ _ C Check At)as Good.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with Ye5F ?p=false=>change(negb(hash_site p||Ye53 p)=false)in Good end;apply Bool.negb_false_iff in Good;apply Bool.orb_true_iff;exact Good.
Qed.
End QasO.
Module QasP.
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
Import QT QN QJ QiB QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdc.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QGc.
Definition Ye5H(key:mlstring)(n:N):list(exp 64):=[Var Local key;Const(n2w n);Var Local(strlit "h")].
End QasP.
Module QasQ.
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
Import QT QN QJ QiB QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdc.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QasI Qef QasO QasP QGc.
Lemma Ye5I p:Ye53 p=true ->p=Ye51.
Proof.
destruct p;try discriminate 1;unfold Ye53;repeat match goal with| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F&A) &N) &O);apply bool_decide_spec in F,A,N,O;subst;reflexivity.
Qed.
End QasQ.
Module QasR.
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
Import QT QN QJ Qaf Qaq Qav QcT QDJ Qad QaY QDB Qfe QgF QcB Qan Qae QG QiB QY QQ QU QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHN Qagv QmQ Qeq QdD Qdc.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QasI QGc QasQ QasO QasP Q6S QasM QDJ Qav Qbs QmQ QcB QeQ Qu3 Qmo.
Example early_storage_hash_exclusion:forallb(YaD Ye53 YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye5J {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site Ye53 YL6 a=true ->Ye53 p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ early_storage_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ye5K {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ye53 p=true ->reached QG.entry_call s p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye5J YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye5J YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye5J Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Lemma Ye5L {F}(caller t:state 64 F)key n dst a ls rt ret:code caller=Yi ->n<2^64 ->Ya caller(strlit "h")dst ->w2n a+8<=w2n dst ->w2n dst+32<=w2n Yy ->w2n YG<=w2n a ->Yb5 caller YcZ YcY YG ->QJ.entry_call caller(strlit "keccak256")(Ye5H key n)hash_body ls rt ->evaluate(hash_body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->memory t a=memory(set_locals ls(dec_clock caller))a.
Proof.
intros C Len Out Low End Floor(St&Pad&As_&Ap&Rs&Rp)(vs&A&L&Tick)Run.
cbn[Ye5H extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)key)as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybnf entry t YcZ YcY dst n ret C St Pad eq_refl eq_refl Len As_ Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yy);lia)Run(Yjx a(memory entry a)))end.
- unfold YzR,YiR,Yok;cbn[Yjx cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem Ye5M {F}(start suffix u t:state 64 F)cap a rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy suffix ->Yn suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->w2n YG<=w2n a ->reached Ycy suffix hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Floor:YkB(YlB(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Ygm YdJ3(fun _=>false)YdJ4 Decl Parents Ycy suffix u hash_body C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
pose proof(YN _ _ C _ _ Visit)as Cc.
destruct(Ye5G Ycy suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply YdUd in Hsh;subst site;cbn[YJ]in Here;destruct Here as[_<-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst/\w2n cap<=w2n dst/\w2n dst+32<=w2n Yy).
{ apply(YdUZ Ycy suffix caller(w2n cap)YMO hash_tail(strlit "h")32 hash_site YbqB YbqC);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&D&New&Top).
exact(Ye5L caller t(strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(YbqH start caller YMO M B eq_refl All)Enter Run).
- apply Ye5I in Hsh;subst site;cbn[YJ]in Here;destruct Here as[_<-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst/\w2n cap<=w2n dst/\w2n dst+32<=w2n Yy).
{ apply(YdUZ Ycy suffix caller(w2n cap)Ye51 Ye52(strlit "h")32 Ye53 Ye55 Ye56);first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&D&New&Top).
exact(Ye5L caller t(strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(Ye5K start caller Ye51 M B eq_refl All)Enter Run).
Qed.
End QasR.
Module QasS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Qaq Quj Q8G QbX Qcs Qav Ql1 Q6S QarI QJQ QcT Qkl QU Qbs.
Import extra.
Definition Ye5N:=Eval vm_compute in grow_preparation 18[strlit "htab_get";strlit "decode_witness_to_mpt";strlit "htab_set"].
Definition Ye5O f:=existsb(fun k=>bool_decide(f=k))Ye5N.
Definition Ye5P(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YJi f|_=>false end.
Definition cache_operand(args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "t")|_=>false end.
Definition Ye5Q(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>YJi f&&negb(cache_operand args)|_=>false end.
Definition Ye5R:=match Yh guestFn_ws_storage_trie with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition Ye5S:=(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 32)]):exp 64).
Example cache_operands_checked:forallb(YaD Ye5P Ye5O)(functions guestAst)=true/\ forallb(YaD Ye5Q Ye5O)(functions guestAst)=true/\ excludes_site Ye5Q Ye5O Ywa=true/\local_path_check(strlit "t")Ye5O Ye5R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ye5T {F}(cache en:state 64 F):code cache=Yi ->reached Ywa cache(Yh guestFn_htab_set)en ->exists tab key value,eval cache Ye5S=Some(ValWord tab) /\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")value.
Proof.
intros Code Path.
destruct setter_incoming_checked as[Decl Parent].
destruct(Ygm YGh(fun _=>false)YJi Decl Parent Ywa cache en(Yh guestFn_htab_set)Code eq_refl eq_refl Path eq_refl)as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&Args&Lookup&Tick) & ->)]);[discriminate|].
unfold YJi in Name;apply bool_decide_spec in Name;subst fn.
destruct cache_operands_checked as(NoWriter&Safe&Root&Locals).
pose proof(YaR _ _ Safe _ _ _ _ Code Root Site)as Ok.
assert(Mark:Ye5P site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Arg:cache_operand args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Ye5Q YJi]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(YN _ _ Code _ _ Site)in Lookup.
destruct(Y2u _ _ _ Lookup)as(tab&key&value& -> &T&K&V).
assert(Bound:Ya caller(strlit "t")tab).
{ destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[cache_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as ->_|discriminate Args];exact E. }
exists tab,key,value;split;[|auto].
destruct(Ya3 _ _ _ _ Site)as[(<- &_)|(part&st&Step&Rest)];[discriminate Mark|].
change(child_run(Dec(strlit "t")One Ye5S Ye5R)cache part st)in Step;inversion Step;subst.
pose proof(YblA Ye5P Ye5O(strlit "t")Ye5R(set_var(strlit "t")val cache)NoWriter Code Locals site caller Rest Mark)as Same.
unfold Ya in Bound;rewrite Same in Bound;cbn[set_var set_locals locals]in Bound;rewrite FLOOKUP_UPDATE in Bound;injection Bound as<-;assumption.
Qed.
Theorem Ye5U {F}(s t:state 64 F):code s=Yi ->reached Ycy s(Yh guestFn_htab_set)t ->exists cache tab key value,reached Ycy s Ywa cache/\ eval cache Ye5S=Some(ValWord tab) /\Ya t(strlit "t")tab/\Ya t(strlit "key")key/\Ya t(strlit "value")value.
Proof.
intros C At.
destruct(Ye00 s t C At)as(cache&EnterCache&Path).
destruct(Ye5T cache t(YN _ _ C _ _ EnterCache)Path)as(tab&key&value&Read&T&K&V).
exists cache,tab,key,value;exact(conj EnterCache(conj Read(conj T(conj K V)))).
Qed.
End QasS.
Module QasT.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QJ Qef.
Definition Ye5V(f:funname):=existsb(fun k=>bool_decide(f=k)) (map strlit["htab_set";"decode_account_from_leaf";"trie_lookup";"keccak256";"decode_witness_to_mpt";"rlp_validate_items"]).
End QasT.
Module QasU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QaQ Qat ProtectedGlobal QT.
Import Ast.
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
Open Scope N_scope.
Import QJ.
Definition YFN bs r b n:Prop:=(b=bs/\n=80) \/YV r b n.
End QasU.
Module QasV.
Import Qau Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QdC QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah Qfq Qbm Qcq QeZ QaT QG Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdn Qdf Qac QhI Qan QgP Qag QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QeO Qdq Qc7 QmA.
Import alignment.
Import QaJ Qdf Qfu QasN QasM QasR Q6S QasS QarI QasT Qael Qef Qkl QQ Qs2 QdC QeQ QG Qab QbX QaQ Qn1 QgV QAl.
Local Abbreviation body:=Ycy.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Definition YFT {F}(suffix:state 64 F)regions:=forall origin en tab,reached body suffix Ywa origin ->eval origin Ye5S=Some(ValWord tab) ->reached body suffix setter en ->Ya en(strlit "t")tab ->exists hp cache,Yn en hp/\Yo cache=tab/\Ybl en hp cache/\Yau regions cache.
Theorem storage_suffix_word input ctxt s0 k sys s t rv bs cap a lower regions:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n bs ->w2n bs<=w2n a -> (exists b n,regions b n/\YD b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->YFT s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Bs Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdJJ body s(Yjx a(memory s a))Ye5V 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxt _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye5V in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye5U s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yqf YbkB body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ylk en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YfV _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye5D start s en z cap a lower val M Base Root U P(YXh _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
destruct(Ycvk input ctxt s0 k sys _ en D Sys(reached_trans _ _ _ _ _ _ At Here))as(owner&nib&B&N&Order).
rewrite(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init)body s _ en C eq_refl Here)),Bs in B;injection B as<-.
exact(Ye5C en z nib a val(YN _ _ C _ _ Here)N ltac:(lia)Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye5M start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye5A start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye5B start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End QasV.
Module QasW.
Import Qau Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qdf QhI Qan Qcw QgP Qag QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QhB Qaq Qci Qex Qcw.
Import alignment.
Import Qbh Qdf QasG Qfu QcU QlN QasV Q6S QasU.
Theorem Ye5W input ctxt s0 k sys en last lower bs bo out hp r rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypu en hp bo out bs r ->YaT en hp r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n bs+80<=w2n(Yo r) ->YFT en(YFN bs r) ->evaluate(Ycy,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->exists next,Yn last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ YaT last next r/\Ypu last next bo out bs r.
Proof.
intros D start Sys Here U P Row Link Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Row as(Bs& (SlotD&SlotV) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
assert(Old:forall b n a,YFN bs r b n ->YD b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower(YFN bs r)D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L&Width&Wide&Content);exact(YcE en hp _ _ _ _ Content L Wide b n Seg). }
destruct(Yie Ycy en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(New:YaT last next r).
{ apply(YrR last hp next r(proj1 Span));apply(Yfc en last hp r Link Dom Byte).
intros b n a Seg[Low End];destruct Ready as(L&Width&Wide&Content).
destruct(YcE en hp _ _ _ _ Content L Wide b n Seg)as(_&_&Fit).
apply(Old b n a(or_intror Seg)(conj Low End)). destruct Content as(_&_&_&_&_&pos&nx&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[exact New|]]]].
split;[rewrite(Yao _ _(proj1 Qdf.block_pointer_after_init) (Ycy,en)C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold Yl in*;rewrite(Old bs 80 _(or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold YD|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact(proj1 New)|auto]]]].
Qed.
End QasW.
Module QasX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qat Qa9.
Open Scope N_scope.
Import QasG Qab Qpl QZ.
Lemma Ye5X {F}(s t:state 64 F)cap bo out bs r:Yj t=Yj s ->Ypu s cap bo out bs r ->Ypu t cap bo out bs r.
Proof.
intros Frame(Bs& (D&W) &BL&BH&Lo& (Base&Width&Wide&Content) &Stride&Outside&Miss&Sep).
pose proof(f_equal(@memory 64 F)Frame)as Mem;change(memory t=memory s)in Mem.
pose proof(f_equal(@globals 64 F)Frame)as Gl;change(globals t=globals s)in Gl.
pose proof(f_equal(@memaddrs 64 F)Frame)as Dom;change(memaddrs t=memaddrs s)in Dom.
pose proof(f_equal(@be 64 F)Frame)as Byte;change(be t=be s)in Byte.
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold Yl in*;now rewrite Mem]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[|auto]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s t cap cap _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End QasX.
Module QasY.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QQ QJ Qaf Q3o QarL QarM.
Lemma Ye5Y {F} root(start:state 64 F)a buf rec p:mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->YvZ p ->Ye0W root start a buf rec p.
Proof.
intros M Fit Away Piece s t At K R Run.
destruct(YKo s t buf p Piece(YN _ _(proj1 M)_ _ At)K Fit Run)as(_&Words).
apply Words;exact Away.
Qed.
Theorem Ye5Z {F}(storage:bool)root(start:state 64 F)a buf rec:mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->w2n a+8<=w2n rec ->w2n rec+Ye0i storage<=dimword 64 -> (forall(vs:list(panSem.v 64))body ls rt en u val,lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->Ye0d root start a buf rec(Ye0h storage).
Proof.
intros M Buffer Key Old Fit Setter;destruct storage;cbn[Ye0i]in Fit;cbn[Ye0h Ye0g Yh guestFn_idx_start_account guestFn_idx_start_storage body].
all:repeat first[apply Ye0e;[reflexivity|reflexivity|reflexivity| |]|apply Ye0b;[reflexivity|reflexivity| |]|apply Ye0c|apply Ye0f|solve[apply(Ye5Y root start a buf rec _ M Buffer Key);unfold YvZ;auto 6]|solve[apply(Ye0a root start a buf rec M Setter)]|solve[eapply(Ye0X root start a buf rec _ M Old Fit 0);lia]|solve[eapply(Ye0X root start a buf rec _ M Old Fit 8);lia]|solve[eapply(Ye0X root start a buf rec _ M Old Fit 16);lia]|solve[eapply Ye0Y;first[exact M|exact Old|exact Fit|lia];lia]|solve[eapply Ye0Z;first[exact M|exact Key|exact Old|exact Fit|lia]]].
all:intros st t At K R Run.
all:first[exact(Ye0V st t rec a(YN _ _(proj1 M)_ _ At)R Fit Old Run)|eapply(Ye0T st t rec _ a(YN _ _(proj1 M)_ _ At)R Fit Old);exact Run].
Qed.
End QasY.
Module QHT.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ Qfv QJ Qaf Qef.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QzS.
Definition Ye5a(storage:bool):=if storage then strlit "get_pre_tx_storage" else strlit "get_pre_tx_account".
Definition YVm(storage:bool):=Yh(if storage then guestFn_get_pre_tx_storage else guestFn_get_pre_tx_account).
Definition Yq7(storage:bool):=DecCall(if storage then strlit "v" else strlit "pre")(if storage then Comb[One;One;One;One]else One)(Ye5a storage) (if storage then[Var Local(strlit "addr");Var Local(strlit "key")]else[Var Local(strlit "addr")])(YhT storage).
Theorem Ye5b {F}(storage:bool)root(start s t:state 64 F)addr buf rv:code start=Yi ->reached root start(Yq7 storage)s ->Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(Yq7 storage,s)=(Some(panSem.Return rv),t) ->exists getter mid pre last val,reached root start(YVm storage)getter/\ Yj getter=Yj s/\Ya getter(strlit "addr")addr/\ evaluate(YVm storage,getter)=(Some(panSem.Return val),mid) /\ reached root start(YhT storage)pre/\Yj pre=Yj mid/\ Ya pre(strlit "kb")buf/\evaluate(YhT storage,pre)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\clock t=clock last/\clock last<=clock mid.
Proof.
intros C At Addr Buf Run;unfold Yq7 in At,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(YN _ _ C _ _ At)in Look.
destruct storage;cbn[Ye5a]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args.
- destruct(FLOOKUP(locals s)(strlit "key"))as[key|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YVm true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
- injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_account")=Some([(strlit "addr",One)],(YVm false,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
Qed.
End QHT.
Module QasZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QgV.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
End QasZ.
Module Qasa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QgV.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YF5;eassumption]]. Qed.
End Qasa.
Module Qasb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QasG Qaa Qat Qau QZ Qa9 Qae QcU QT QQ QU.
Open Scope N_scope.
Import Q3o QaQ ProtectedGlobal QasU Qfu.
Theorem Ye5c {F}(s t:state 64 F)p buf hp bs bo out r:YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->Ypu s hp bo out bs r ->YaT s hp r ->Yn s hp -> (forall b n,YFN bs r b n ->YU b n buf 64) ->evaluate(p,s)=(None,t) ->locals t=locals s/\Yn t hp/\YaT t hp r/\Ypu t hp bo out bs r.
Proof.
intros Piece M K Fit Row Link H Apart Run.
destruct(YKo s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall b n a,YFN bs r b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Region[Low End];specialize(Apart b n Region);unfold YU in Apart;apply Around;lia. }
assert(Linked:YaT t hp r).
{ apply(Yfc s t hp r Link Dom Byte);intros b n a Seg Cell;exact(Keep b n a(or_intror Seg)Cell). }
split;[exact Loc|split;[unfold Yn;now rewrite Same|split;[exact Linked|]]].
destruct Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold Yl in*;rewrite(Keep bs 80 _(or_introl(conj eq_refl eq_refl)));[exact Old|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact(proj1 Linked)|auto]]]].
Qed.
End Qasb.
Module Qasc.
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
Import QN QT QU Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QQ Qae QJ Qef.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QzS QHT QasG QasX QcU QasU Qab Qau QaM.
Lemma Ye5d {F} root(start s t:state 64 F)g e p ret:reached root start(Seq(If g(panLang.Return e)Skip)p)s ->evaluate(Seq(If g(panLang.Return e)Skip)p,s)=(Some(panSem.Return ret),t) ->Yj t=Yj s \/(reached root start p s/\evaluate(p,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g(panLang.Return e)Skip,s))as[[z|]u]eqn:E in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E;destruct(negb _)in E; [pose proof(return_state _ _ _ _ E)as ->;reflexivity|rewrite(evaluate_eqn Skip)in E;discriminate E].
- assert(Eq:u=s).
{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E]. }
subst u;right;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))|exact Run].
Qed.
Section Prefix.
Context {F:Type}(storage:bool)(root:prog 64)(start:state 64 F)(hp bs bo out:word 64)(r:Qat.table_instance)(buf addr:word 64).
Definition Ye5e(s:state 64 F):=Yn s hp/\YaT s hp r/\Ypu s hp bo out bs r.
Lemma Ye5f s t:Yj t=Yj s ->Ye5e s ->Ye5e t.
Proof.
intros Frame(H&L&R);split;[change(Yn(Yj t)hp);now rewrite Frame|split;[exact(YiZ s t hp r Frame L)|exact(Ye5X s t hp bo out bs r Frame R)]].
Qed.
Definition Ye5g(t:state 64 F)rv:=Ye5e t \/exists en last,reached root start(Yq7 storage)en/\Ye5e en/\Ya en(strlit "addr")addr/\Ya en(strlit "kb")buf/\ evaluate(Yq7 storage,en)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\clock t=clock last.
Definition prefix_ok p:=forall(s t:state 64 F)rv,reached root start p s ->Ye5e s ->Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Ye5g t rv.
Context(M:mapped start)(Fit:w2n buf+64<=dimword 64)(Apart:forall b n,YFN bs r b n ->YU b n buf 64).
End Prefix.
End Qasc.
Module Qasd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QgV Qasc.
Definition builder_index_body(storage:bool):=Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
End Qasd.
Module Qase.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QasG QcU Qasc Qef QgV.
Definition Ye5h {F}(s:state 64 F)bs bo out tab:=exists hp r,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\Yo r=tab/\ YaT s hp r/\Ypu s hp bo out bs r/\w2n bo+72<=w2n hp/\w2n out+48<=w2n hp.
Definition Ye5i:=map strlit["get_code";"add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"].
End Qase.
Module Qasf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ QaQ Qav Ql1 Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qkl QhA.
Local Abbreviation getcode:= (Yh guestFn_get_code).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition Ye5j(p:prog 64) :=match p with Call _ f args|DecCall _ _ f args _=>YJi f&&negb(YcOU transaction_code args) |_=>false end.
Definition Ye5k:=Eval vm_compute in grow_preparation 14[strlit "get_code"].
Definition Ye5l f:=existsb(fun g=>bool_decide(f=g))Ye5k.
Example code_set_sites_checked:forallb(YaD Ye5j Ye5l)(functions guestAst)=true/\ excludes_site Ye5j Ye5l getcode=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qasf.
Module Qasg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import QasV Qasc Qef QgV Qase QhA.
Local Abbreviation body:=(Yh guestFn_get_code).
Definition Ye5m:=List.tl Ye5i.
End Qasg.
Module Qash.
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
Import QcT Qav QN QJ Qcv QT Qaf.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye5n(p:prog 64):=match p with|DecCall _ _ first _(DecCall _ _ second[_;Const width;_]_)=>bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?40) |_=>false end.
Definition Ye5o(f:funname):=bool_decide(f=strlit "add_balance_change").
Example balance_change_entry_checked:forallb(Yrq Ye5n Ye5o)(functions guestAst)=true/\ forallb(YaD(Yiw Ye5n(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ye5p {F}(s en:state 64 F):code s=Yi ->reached Ybb s(Yh guestFn_add_balance_change)en ->exists val,FLOOKUP(locals en)(strlit "post_balance")=Some val/\shape_of val=Comb[One;One;One;One].
Proof.
intros C At;destruct balance_change_entry_checked as(Decl&Parents).
destruct(Ygm Ye5n(fun _=>false)Ye5o Decl Parents Ybb s en _ C eq_refl eq_refl At eq_refl)as(site&caller&Visit&Edge& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate|].
unfold Ye5o in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(Yh guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in*;repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
eexists;split;[reflexivity|symmetry;assumption].
Qed.
End Qash.
Module Qasi.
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
Import QcT Qav QN QJ Qcv QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye5q(p:prog 64):=match p with|DecCall _ _ first _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ second[_;Const width]_))))))=>bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_push") &&(w2n width=?16) |_=>false end.
Definition Ye5r(f:funname):=bool_decide(f=strlit "add_nonce_change").
Example nonce_change_entry_checked:forallb(Yrq Ye5q Ye5r)(functions guestAst)=true/\ forallb(YaD(Yiw Ye5q(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ye5s {F}(s en:state 64 F):code s=Yi ->reached Ybb s(Yh guestFn_add_nonce_change)en ->exists idx val,Ya en(strlit "idx")idx/\ Ya en(strlit "new_nonce")val.
Proof.
intros C At;destruct nonce_change_entry_checked as(Decl&Parents).
destruct(Ygm Ye5q(fun _=>false)Ye5r Decl Parents Ybb s en _ C eq_refl eq_refl At eq_refl)as(site&caller&Visit&Edge& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate|].
unfold Ye5r in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(Yh guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in*;repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qasi.
Module Qasj.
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
Import QcT Qav QN QJ Qcv QT QU Qaf.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye5t(p:prog 64):=match p with|DecCall _ _ first _(DecCall _ _ second[_;Const width;_]_)=>bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?24) |_=>false end.
Definition Ye5u(f:funname):=bool_decide(f=strlit "add_code_change").
Example code_change_entry_checked:forallb(Yrq Ye5t Ye5u)(functions guestAst)=true/\ forallb(YaD(Yiw Ye5t(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ye5v {F}(s en:state 64 F):code s=Yi ->reached Ybb s(Yh guestFn_add_code_change)en ->exists c n,Ya en(strlit "code")c/\Ya en(strlit "code_len")n.
Proof.
intros C At;destruct code_change_entry_checked as(Decl&Parents).
destruct(Ygm Ye5t(fun _=>false)Ye5u Decl Parents Ybb s en _ C eq_refl eq_refl At eq_refl)as(site&caller&Visit&Edge& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate|].
unfold Ye5u in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in*;repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qasj.
Module Qask.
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
Import QN QJ QT.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye5w(p:prog 64):=match p with|DecCall _ _ first _(Dec _ _ _(DecCall _ _ second _(Dec _ _ _(Seq _(DecCall _ _ third[_;Const width;_]_)))))=>bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "htab_get") &&bool_decide(third=strlit "lst_upsert_idx") &&(w2n width=?40) |_=>false end.
End Qask.
Module Qasl.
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
Import QN QT QU Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QJ.
Import list.
Definition Ye5x:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "new_value"))(panLang.Return(Const(n2w 0))).
Definition storage_upsert:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]Ye5x.
End Qasl.
Module Qasm.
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
Import QN QT QU QaB Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcL Qf0 QaZ QaN Qab QaQ Qbj QJ Qaf.
Import list.
Import Qas1 Qef Qbj.
Section Storage.
Context {F:Type}(root:prog 64)(start:state 64 F)(frame:heap_assertion)(payload:panSem.v 64).
Hypothesis Code:code start=Yi.
Hypothesis Shape:shape_of payload=Comb[One;One;One;One].
Definition Ye5y f:=List.In f[strlit "bal_ensure_account";strlit "htab_get";strlit "lst_new";strlit "htab_set"].
Hypothesis Writers:forall f(vs:list(panSem.v 64))b ls rt en u val,Ye5y f ->lookup_code Yi f vs=Some(b,(ls,rt)) ->reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->forall a,cells frame a ->memory u a=memory en a.
Hypothesis Push:forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 40) ->evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye3w u v 40 frame rv.
Definition Ye5z p:=forall(s t:state 64 F)ret,reached root start p s ->FLOOKUP(locals s)(strlit "new_value")=Some payload ->evaluate(p,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Definition Ye60 p:=forall(s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->forall a,cells frame a ->memory t a=memory s a.
Lemma storage_call dst f args:Ye5y f ->Ye60(Call(Some(local_destination dst,None))f args).
Proof.
intros Member s t At Run a O;destruct(Ydh s t dst f args Run)as(b&ls&rt&val&u&Entry&E&End&Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs&Args&Look&Tick);rewrite(YN _ _ Code _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Writers _ _ _ _ _ _ _ _ Member Look Enter E a O)).
Qed.
Lemma storage_seq p q:Ye60 p ->Ye60 q ->Ye60(Seq p q).
Proof.
intros P Q s t At Run a O;destruct(Ya5 _ _ _ _ Run)as(u&L&R).
rewrite(Q u t(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L))R a O).
exact(P s u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L a O).
Qed.
Lemma storage_before p q:falls_through p=true ->framed(strlit "new_value")p=true ->Ye60 p ->Ye5z q ->Ye5z(Seq p q).
Proof.
intros Fall Fr P Q s t ret At V Run a O;destruct(YaG _ _ _ _ _ Fall Run)as(u&One&Two).
rewrite(Q u t ret(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ One)) (eq_trans(Ybg _ _ Fr _ _ _ One Logic.I)V)Two a O).
exact(P s u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))One a O).
Qed.
End Storage.
End Qasm.
Module Qasn.
Import Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qcv.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import QasU Qasc Qcv Qef QgV QhA Qas5 QaQ.
Local Abbreviation root:=Ybb.
Definition Ye61(bs:word 64)(r:table_instance) (old:YxU):heap_assertion.
Proof.
set(read:=fun a=>exists base n,YFN bs r base n/\YD base n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Qasn.
Module Qaso.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import QU QcQ Qdo Qbn QQ Qay Qao.
Open Scope N_scope.
Import QJ.
Import finite_map.
Definition Y6J i upper:exp 64:=Cmp Less(Var Local i) (Var Local upper).
Lemma Ye62 {F} (s:state 64 F)i upper x limit v:Ya s i x ->Ya s upper limit ->eval s(Y6J i upper)=Some(ValWord v) ->v<>n2w 0 ->YeS x<YeS limit.
Proof.
intros X U;unfold Y6J;cbn[eval];unfold Ya in X,U;rewrite X,U;cbn[ValWord word_cmp].
rewrite word_lt_Zs;destruct(Z.ltb_spec(Zs x) (Zs limit));intros[= <-]NZ;[|congruence].
pose proof(signed_index_Z x);pose proof(signed_index_Z limit);lia.
Qed.
Lemma Ye63 limit:YeS limit-YeS(n2w 0)<=w2n limit.
Proof.
pose proof(signed_index_Z limit)as L;change(YeS(n2w 0))with(INT_MIN 64).
unfold Zs in L;destruct(N.leb_spec(INT_MIN 64) (w2n limit));lia.
Qed.
Section Scan.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable i upper:panLang.varname.
Variable body:prog 64.
Let g:=Y6J i upper.
Let loop:=While g body.
Variable price:N.
Variable ready:state 64 F->Prop.
Hypothesis tick_ready:forall st,ready st ->ready(dec_clock st).
Hypothesis repeat_ready:forall st u,mapped st ->ready st ->evaluate(body,dec_clock st)=(None,u) ->ready u.
Hypothesis advance:nested_stride i body=Some 1.
Hypothesis preserve:nested_stride upper body=Some 0.
Lemma Ye64(s t:state 64 F)x bound r k:reached root start loop s ->mapped s ->ready s ->Ya s i x ->Ya s upper bound -> (forall st v,reached root start body st ->mapped st ->ready st ->Ya st i v ->Ya st upper bound ->YeS v<YeS bound ->forall result finish j,evaluate(body,st)=(result,finish) ->result<>Some TimeOut ->source_work YA body st=Some j ->j<=price) ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YA loop s=Some k ->k<=YA loop+(YA loop+price)*(YeS bound-YeS x).
Proof.
intros Reach M Initial Index Upper Pay E Good W.
set(inv:=fun st:state 64 F=>fun n:N=>exists v,Ya st i v/\ Ya st upper bound/\ reached root start loop st/\ mapped st/\ ready st/\ n=YeS bound-YeS v).
eapply(Yos YA g body inv price);[|exists x;exact(conj Index(conj Upper(conj Reach(conj M(conj Initial eq_refl)))))|exact E|exact Good|exact W].
intros st n v res u(idx&Idx&Up&Here&Map&Ready& ->)Test NZ Fuel Run OK.
pose proof(Ye62 _ _ _ _ _ _ Idx Up Test NZ)as Lt.
pose proof(YhI _ _ _ advance(dec_clock st)idx Idx)as Next.
pose proof(YhI _ _ _ preserve(dec_clock st)bound Up)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YeS(idx+n2w 1)%w=YeS idx+1).
{ apply(YO9 _ 1(YeS bound));[exact Lt|].
assert(YeS bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
split.
- intros j J;exact(Pay(dec_clock st)idx(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ Test NZ ltac:(lia)))Map(tick_ready _ Ready)Idx Up Lt res u j Run OK J).
- destruct res as[res|];[destruct res|];try solve[lia|contradiction].
all:exists(YeS bound-YeS(idx+n2w 1)%w);split;[rewrite Step;lia|].
all:exists(idx+n2w 1)%w;split;[exact Next|];split;[exact Held|];split; [eapply reached_child;[exact Here|eapply while_next_run;[exact Test|exact NZ|lia|exact Run|auto]]|split;[exact(YI _ _ _ _ Run Map)|split;[exact(repeat_ready _ _ Map Ready Run)|reflexivity]]].
Qed.
End Scan.
End Qaso.
Module Qgc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM Qao QT QN.
Open Scope N_scope.
Import Ast.
Import Qbq Qbx Qsy.
Local Opaque Yi.
Import Qaso QTS Qa5g Qe4 Qdo QaM QU QaL QZ.
Fixpoint declarations_for key(p:prog 64) :list(prog 64) :=match p with Dec k _ _ b=>if decide(k=key)then p::declarations_for key b else declarations_for key b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>declarations_for key b|Seq a b|If _ a b=>declarations_for key a++declarations_for key b|_=>[]end.
Definition YgN:=List.hd Skip(declarations_for(strlit "icap") (Yh guestFn_update_builder_from_tx)).
Definition Yg6:=match YgN with Dec _ _ _(Dec _ _ _(While _ b))=>b|_=>Skip end.
Definition Ye65:=Y6J(strlit "j") (strlit "icap").
Definition YJy:=While Ye65 Yg6.
Example storage_scan_shape:YgN=Dec(strlit "icap")One(panLang.Load One(increment(strlit "inner") (n2w 24))) (Dec(strlit "j")One(panLang.Const(n2w 0))YJy).
Proof. reflexivity. Qed.
Definition Ye66:=Ym4 Yatp 0 Yg6.
Import QJ.
Example storage_scan_checks: (nested_stride(strlit "j")Yg6,nested_stride(strlit "icap")Yg6,arena_check YXe Yg6)=(Some 1,Some 0,true).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YaI builder_table YXe Yg6.
Definition Ye67 n count:=YA YgN+2+(YA YJy+(YA YJy+n)*count).
Lemma YLq {F} (s:state 64 F)name tab pos v:Ya s name tab ->Yan s tab 24 pos ->eval s(panLang.Load One(increment name(n2w 24)))=Some v ->v=ValWord pos.
Proof.
intros Tab[_ Cell]E;cbn[eval]in E;rewrite(Ybj _ _ _(n2w 24)Tab)in E.
cbn[ValWord mem_load mem_load_f]in E;destruct(is_wf_shape _ _)in E;try discriminate E.
destruct(classical_dec _)in E;try discriminate E;unfold Yl in Cell;rewrite Cell in E;injection E;auto.
Qed.
Definition Ye68 {F} (s:state 64 F)key limit:=exists tab pos,Ya s key tab/\ Yan s tab 24 pos/\ w2n pos<=limit.
End Qgc.
Module QeN.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN QQ.
Open Scope N_scope.
Import Qar.
Import Ast.
Import Qbq Qsy.
Local Opaque Yi.
Import QKR Qaso QTS Qa5g Qdo QaM QU QdQ Qgc QkT QJ.
Definition Ye69:=39574808182400116173612634423837770635795690903279918597762178438791.
Definition Ye6A:=Ye67 Ye69(YDs 32).
Definition Ye6B(p:prog 64) :=match p with|Dec key _ _ _=>if decide(key=strlit "icap")then Some Ye6A else None|_=>None end.
Definition YLS:=List.hd Skip(declarations_for(strlit "cap") (Yh guestFn_update_builder_from_tx)).
Definition YbX:=match YLS with Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition Ybf:=match YLS with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YtJ:=match Ybf with Dec _ _ _ p=>p|_=>Skip end.
Definition YEf:=match YtJ with Seq _(Seq _(Seq(While _ b)_))=>b|_=>Skip end.
Definition outer_guard:=Y6J(strlit "i") (strlit "cap").
Definition Ye6C:=region_quote Ye6B(fun _ _=>None)Yatp.
Definition Ye6D b:= (nested_stride(strlit "i")b,nested_stride(strlit "cap")b,arena_check YXe b).
Example builder_outer_controls: (Ye6D YbX,Ye6D YEf) = ((Some 1,Some 0,true),(Some 1,Some 0,true)).
Proof. vm_compute;reflexivity. Qed.
Definition Ye6E {F} (s:state 64 F)key size stride:=exists tab keys nodes order pos cap,Ya s key tab/\ YdN s tab keys nodes order pos size stride cap.
Definition Ye6F {F} root(start:state 64 F)p key size stride:=forall st,reached root start p st ->mapped st ->YZ st ->Ye6E st key size stride.
Record builder_tables {F} root(start:state 64 F) :Prop:= {
account_rows_layout:Ye6F root start YLS(strlit "aw")20 24;outer_rows_layout:Ye6F root start YtJ(strlit "outer")20 24;inner_rows_layout:Ye6F root start YgN(strlit "inner")32 32 }.
Definition count_at_site {F} root(start:state 64 F)p key limit:=forall st,reached root start p st ->mapped st ->YZ st ->Ye68 st key limit.
Record builder_counts {F} root(start:state 64 F) :Prop:= {
account_count_bound:count_at_site root start YLS(strlit "aw") (YDs 24);outer_count_bound:count_at_site root start YtJ(strlit "outer") (YDs 24);inner_count_bound:count_at_site root start YgN(strlit "inner") (YDs 32) }.
Local Opaque YbX YEf region_quote Ye6B Ye6A.
Definition account_row_work:=4971464577897956904444706464591755261817862782776706785066877.
Definition Ye6G:=138323887874342188455935734082553391652535524425380038758746851950376662625.
End QeN.
Module QyL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN QQ.
Open Scope N_scope.
Import Qar QbT.
Import Ast.
Import Qbq Qsy.
Local Opaque Yi.
Import Qni QKR Qaso Qa5g QaM QU Qgc QJ QeN Qu6.
Definition Ye6H row limit b:=YA(While outer_guard b)+(YA(While outer_guard b)+row)*limit.
Lemma Ye6I {F} root(start s:state 64 F)b q pos row last limit:Ye6D b=(Some 1,Some 0,true) ->YDP(YPZ root start)b row ->YDP(YPZ root start)q last ->reached root start(Seq(While outer_guard b)q)s ->mapped s ->YZ s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")pos ->w2n pos<=limit ->Ybq s(Seq(While outer_guard b)q) (1+(Ye6H row limit b+last)).
Proof.
intros Check Body Tail R M A Zero Upper Fit.
set(loop:=While outer_guard b).
assert(S:arena_check YXe b=true)by exact(f_equal snd Check).
pose proof(YwS _(@YauE F)b S)as Effect.
apply Yxw.
- intros r t k Run Good W;unfold Ye6H.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye63 pos)Fit)].
eapply(@Ye64 F root start(strlit "i") (strlit "cap")b row(@YZ F)).
+intros;assumption.
+intros st u Map Ordered B;exact(Effect(dec_clock st)u None Map Ordered B I).
+exact(f_equal(fun x=>fst(fst x))Check).
+exact(f_equal(fun x=>snd(fst x))Check).
+exact(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _)).
+exact M.
+exact A.
+exact Zero.
+exact Upper.
+intros st v Rc Map Ordered _ _ _ r' t' j;exact(Body st r' t' j(conj Rc Ordered)Map).
+exact Run.
+exact Good.
+exact W.
- intros u Run r t k;apply(Tail u r t k);[split|exact(YI _ _ _ _ Run M)].
+exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run)).
+exact(YaD4 _ _ Effect s u None M A Run I).
Qed.
Definition Ye6J:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition Ye6K key:exp 64:=panLang.Load One(increment key(n2w 24)).
Definition Ye6L:prog 64:=Assign Local(strlit "cap") (Ye6K(strlit "outer")).
Definition Ye6M:prog 64:=Assign Local(strlit "i") (panLang.Const(n2w 0)).
Definition Ye6N:=Seq(While outer_guard YEf)Ye6J.
Example prep_shape:YtJ=Seq Ye6L(Seq Ye6M Ye6N).
Proof. reflexivity. Qed.
Definition Ye6O:=1+(YA Ye6L+ (1+(YA Ye6M+(1+(Ye6H Ye6G(YDs 24)YEf+YA Ye6J))))).
Local Opaque Yi YXe YEf YbX.
Local Opaque Ye66 Ye6C Ye69 Ye6G account_row_work.
Lemma Ye6P {F} root(start:state 64 F):YDP(YPZ root start)Ye6J(YA Ye6J).
Proof. intros s r t k _ _ _ _ W;rewrite YaO in W;cbn[Ye6J work_layer]in W;injection W as<-;reflexivity. Qed.
End QyL.
Module QNZ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM Qao QT QN.
Open Scope N_scope.
Import Ast.
Import Qsy.
Local Opaque Yi.
Import Qaso QaM QkT QJ QeN QyL.
Definition Ye6Q:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Example storage_tail_shape:Ybf=Dec(strlit "outer")One Ye6Q YtJ.
Proof. reflexivity. Qed.
Definition Ye6R:=YA Ybf+Ye6O.
Definition Y08:=Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While outer_guard YbX)Ybf).
Example account_scan_shape:YLS=Dec(strlit "cap")One(Ye6K(strlit "aw"))Y08.
Proof. reflexivity. Qed.
Local Opaque Ye6C YbX account_row_work region_quote Ye6R.
Definition Ye6S:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 16)]).
Definition YKn:=Dec(strlit "aw")One Ye6S YLS.
Definition YhQ:=Yh guestFn_update_builder_from_tx.
Example builder_entry_shape:YhQ=Dec(strlit "idx")One(Var Global(strlit "bal_index"))YKn.
Proof. reflexivity. Qed.
End QNZ.
Module QXB.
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
Import Qkb QT QJ QU QZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QaL QED Qas9 QKV Qef.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QV6 QaT Qa0 QED QaB QeN QyL QNZ Qa1 QaM Qab.
Lemma Ye6T {F}(s t:state 64 F)tx tab rv:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 32 tab ->Yl s tab 24=Word(n2w 0) ->evaluate(Ybf,s)=(Some(panSem.Return rv),t) ->Yj t=Yj s.
Proof.
intros Ts Slot Count Run;rewrite storage_tail_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Prep& ->).
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(Ye4c s "ts" tx 32 tab Ts Slot)in Read;injection Read as<-.
rewrite prep_shape in Prep.
destruct(YaG Ye6L _ _ _ _ eq_refl Prep)as(mid&AssignCap&Tail).
rewrite evaluate_eqn in AssignCap;cbn[Ye6L evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];assert(O:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold Ye6K in LoadedValue;cbn[eval]in LoadedValue;rewrite(Ybj _ _ _(n2w 24)O)in LoadedValue.
change(mem_load One(tab+n2w 24)%w(memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yl in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as<-|discriminate AssignCap].
destruct(YaG Ye6M _ _ _ _ eq_refl Tail)as(last&Reset&Finish).
rewrite evaluate_eqn in Reset;cbn[Ye6M evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate Reset].
unfold Ye6N in Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish;rewrite fix_clock_evaluate in Finish.
rewrite(evaluate_eqn(While _ _))in Finish;cbn[evaluate_body outer_guard Qaso.Y6J eval set_var set_locals locals]in Finish;rewrite !FLOOKUP_UPDATE in Finish;cbn[negb]in Finish.
rewrite evaluate_eqn in Finish;injection Finish as _<-;reflexivity.
Qed.
End QXB.
Module Qasp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QaY QRR Qab2 Qic QHD Qkt Qc7 QaU.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Lemma Ye6U {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaG(YGm BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply(YCq u t _ _ _ _(Ykz _ _ _ _ End));exact(Yd3V s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem Ye6V {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->withdrawal_tables last bo arr idx w) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(Yd3V s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(YCq u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(Yd3V m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm(YCq u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(YCq z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(Ye6U en f bo arr idx w addr r Me(YCq z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(YCq last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit(YCq f before _ _ _ _ Exit Ft)End Time)).
Qed.
End Qasp.
Module QyJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QY QaW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdf QaW QvK Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import QUH Qc1 QkH Qjp QmA QEK Qb9.
Theorem YGE input ctxt s0 k out p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out p u ->YcuQ u YaF 64.
Proof.
intros D start At Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycvj input ctxt s0 k st D Reach)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full;pose proof(YN _ _ C _ _ Reach)as Cs.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End QyJ.
Module Qasq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 QY.
Import SourceSemantics.
Import QmK Qasp QyJ Qb9 Qah.
Local Opaque guestAst Yi.
Theorem Ye6W input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account_optional)s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Ye6V s t bo arr idx w addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(YGE input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof W as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
exact(Yd3b input ctxt s0 k en last bo arr idx w nib lower v D(reached_trans _ _ _ _ _ _ Out Visit)W Order Nib Above U P End ltac:(lia)).
Qed.
End Qasq.
Module QIp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import Qbj.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 QhB Qaq Qci Qex.
Import SourceSemantics.
Import Qu2 QDE.
Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family Yg7)Yys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye6X {F}(start s t:state 64 F)bo arr idx w:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->withdrawal_tables s bo arr idx w ->evaluate(Yg7,s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M Base Site St Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgZ s).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Yg7,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWM(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yd3A s t bo arr idx w hp next St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(YcbN s t hp Ms Hp Hi Run);lia.
Qed.
End QIp.
Module QCg.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qae QaZU QJ QhJ QoV QeP QaO0.
Lemma Ye6Y {F}(s t:state 64 F)bo arr idx:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YLu s bo arr idx ->YLu t bo arr idx.
Proof.
intros W G D B(hp&buf&bs&tab&H&Sk&Lo&Gap&Fields&Rows).
exists hp,buf,bs,tab;split;[unfold Yn;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Lo|split;[exact Gap|split]]]].
- exact(Ycw3 s t bo _ _ G W D Fields).
- apply(YcUO s t hp bs tab _ Rows);try assumption;intros;now rewrite ?G,?W.
Qed.
Lemma Ye6Z {F}(s t:state 64 F)bo arr idx rv:mapped s ->YLu s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YLu t bo arr(idx+n2w 1)%w.
Proof.
intros M(hp&buf&bs&tab&H&Sk&Lo&Gap& (B&BoEnd& (old&Ptr&Fit&Hi) &Fields) &Rows)Count Run.
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&A).
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&I).
destruct(Ycxk s t rv Run)as(len&Len).
destruct(Ycxf s t hp bo arr idx bs tab(YLt buf bo arr)len rv M H Hi Len B A I ltac:(lia)Fit Count(or_intror(or_introl(conj eq_refl eq_refl))) (or_intror(or_intror(conj eq_refl eq_refl)))Rows Run)as(next&Hp&Size&G&Inc&Addr&Kept).
exists next,buf,bs,tab;split;[exact Hp|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Lo|split;[exact Gap|split;[|exact Kept]]]]].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v[E|[E|[]]];inversion E;subst;split;first[lia|assumption].
Qed.
End QCg.
Module Qasr.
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
Import QT QU QN Qbe QaZ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qix QaM QaB.
Definition Ye6a k(off:N):exp 64:=if off=?0 then Var Local(strlit k)else Op Add[Var Local(strlit k);Const(n2w off)].
Definition Ye6b:list(N*N*N):=[(0,192,48);(48,288,32);(80,352,8);(88,416,96);(184,544,8)].
Definition Ye6c(chunk:N*N*N):prog 64:=let '(dst,src,len):=chunk in copy_call(Ye6a "out" dst)(Ye6a "data" src)(Const(n2w len)).
Definition Ye6d chunks:prog 64:=List.fold_right(fun c q=>Seq(Ye6c c)q)(panLang.Return(Const(n2w 0)))chunks.
Lemma Ye6e {F}(s:state 64 F)k off base:Ya s(strlit k)base ->eval s(Ye6a k off)=Some(ValWord(base+n2w off)%w).
Proof.
intros V;unfold Ye6a;destruct(off=?0)eqn:E.
- apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact V.
- cbn[eval extra.OPT_MMAP];unfold Ya in V;rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Ye6f {F} chunks(s t:state 64 F)out rv:Forall(fun c:N*N*N=>fst(fst c)<192/\fst(fst c)+snd c<=192)chunks ->code s=Yi ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->evaluate(Ye6d chunks,s)=(Some(panSem.Return rv),t) ->Yeh s t(w2n out)192.
Proof.
intros Valid;revert s;induction Valid as[|[[dst src]len]more Fits All IH];intros s C Out Room Run.
- change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _<-;unfold Yeh;intros;reflexivity.
- cbn[fst snd]in Fits.
destruct(YaG(Ye6c(dst,src,len))(Ye6d more)s t rv eq_refl Run)as(u&Copy&Tail).
assert(Off:w2n(out+n2w dst)%w=w2n out+dst).
{ apply Yq;lia. }
destruct(Qix.copy_call_range s u(Ye6a "out" dst)(Ye6a "data" src)(Const(n2w len))_ len C(Ye6e s "out" dst out Out)eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Off;lia)Copy)as(L&Write).
pose proof(IH u(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)ltac:(unfold Ya;rewrite L;exact Out)Room Tail)as Rest.
intros a Away;rewrite Rest by exact Away;apply Write;rewrite Off;destruct Away;[left|right];lia.
Qed.
End Qasr.
Module Qass.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qbe Qbf Qaj QaN QMR QJ Qax Qae Qab.
Definition deposit_effect {F}(s t:state 64 F)(out:word 64):=globals t=globals s/\Yeh s t(w2n out)192.
Definition Ye6g(p:prog 64):=forall F(s t:state 64 F)hp out rv,code s=Yi ->Yn s hp ->Ya s(strlit "mark")hp ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Lemma Ye6h {F}(s t u z:state 64 F)out:Yx u=Yx s ->Yx t=Yx z ->deposit_effect u z out ->deposit_effect s t out.
Proof. intros A B(G&W);injection A as Mu Gu;injection B as Mt Gt;split;[congruence|intros a L;rewrite Mt,<-Mu;exact(W a L)]. Qed.
Lemma Ye6i p q:arithmetic_read_only(arithmetic_reader 8)p=true ->framed(strlit "mark")p=true ->framed(strlit "out")p=true ->Ye6g q ->Ye6g(Seq p q).
Proof.
intros Read Mark Output Tail F s t hp out rv C H K O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:Left;pose proof(YdJ _(Yb3 8)p Read s u _ C Left)as Data.
- injection Run as -> <-;injection Data as Mu Gu;split;[exact Gu|intros a _;rewrite Mu;reflexivity].
- apply(Ye6h s t u t out Data eq_refl);apply(Tail F u t hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Left)C)).
+unfold Yn;rewrite(f_equal snd Data:globals u=globals s);exact H.
+unfold Ya;rewrite(Ybg _ _ Mark _ _ _ Left Logic.I);exact K.
+unfold Ya;rewrite(Ybg _ _ Output _ _ _ Left Logic.I);exact O.
+exact Room.
+exact Run.
Qed.
Lemma Ye6j key sh e q:key<>strlit "mark" ->key<>strlit "out" ->Ye6g q ->Ye6g(Dec key sh e q).
Proof.
intros X Y Tail F s t hp out rv C H K O Room Run.
destruct(Yd2v _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&last&At&Body&Close).
apply(Ye6h s t(set_var key v s)last out eq_refl(f_equal(@Yx F)Close)).
apply(Tail F(set_var key v s)last hp out rv C H);try assumption;unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ye6k key sh f args q:key<>strlit "mark" ->key<>strlit "out" ->arithmetic_reader 8 f=true ->Ye6g q ->Ye6g(DecCall key sh f args q).
Proof.
intros X Y Allowed Tail F s t hp out rv C H K O Room Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Call&Body& ->).
rewrite C in Look;pose proof(Yb3 8 f Allowed vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Call)as Data.
set(mid:=set_var key v(set_locals(locals s)z))in*.
assert(M:Yx mid=Yx s)by exact Data.
apply(Ye6h s _ mid last out M eq_refl).
apply(Tail F mid last hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)).
- unfold Yn;rewrite(f_equal snd M:globals mid=globals s);exact H.
- unfold mid,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold mid,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact Room.
- exact Body.
Qed.
End Qass.
Module Qast.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaYw QG QJ QoV QaZc Qr7.
Import Qab QG QoV.
Section ReturningOutput.
Context {F}(start:state 64 F) (lower:N)(bo arr idx:word 64).
Local Abbreviation root:=QG.entry_call.
Local Abbreviation output s:=(YLu s bo arr idx).
End ReturningOutput.
End Qast.
Module Qasu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qaw Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 QbC Qic QY.
Import SourceSemantics.
Import QmK Qasp Qb9 Qah.
Local Opaque guestAst Yi.
Import Qasq QIp Qu2 Qfv.
Theorem Ye6l input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(Ye6W input ctxt s0 k out en z bo arr idx w addr lower v D Out Here(YCq s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(YCq z b _ _ _ _ eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(YCq mid t _ _ _ _(eq_trans Exit(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
exact(Ye6X start b mid bo arr idx w M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)B Call).
Qed.
End Qasu.
Module Qasv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QaY QRR Q3u Qab2 Qbf QbC Qic.
Lemma Ye6m {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_tables s bo arr idx w ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Run;pose proof(YSH s t ret M(Yd3Q _ _ _ _ _ S)Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Yd3S bo arr idx w s t Mem Gl D B S).
Qed.
Lemma Ye6n {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaG(YBA(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd3W s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(YCq fin u _ _ _ _ Exit(Ye6m en fin bo arr idx w v Me(YCq s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Clear);exact A).
destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(YCq z t _ _ _ _(Ykz _ _ _ _ End));exact(Yd3Z u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem Ye6o {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yd3Z s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Yd3S bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q b last ret eq_refl Tail)as(z&Test&End)end.
change(withdrawal_tables last bo arr idx w);apply(YCq z last _ _ _ _(Ykz _ _ _ _ End)).
destruct(YrC _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3W b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(YCq fin z _ _ _ _ Exit(Ye6n en fin bo arr idx w addr v0 Me(YCq b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End Qasv.
Module Qasw.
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
Import QN QT QU QQ Qae Qad Qaay Qab Qaaz QJ.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qagr.
Lemma Ye6p {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Y03,s)=(None,t) ->Ya t(strlit "a")hp/\w2n hp+56<=w2n(Yac hp(n2w 56))<=w2n Yy/\Yd3E s t hp(Yac hp(n2w 56)).
Proof. exact(YdUJ s t hp). Qed.
End Qasw.
Module Qasx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import Qbj QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 Qbf Qic.
Import SourceSemantics.
Import QmK Qasp Qb9 Qah.
Local Opaque guestAst Yi.
Import Qasq QIp Qfv Qaay QaB Qr7 Qbj.
Import QaB Qad Qic Qfv Qab Qbf Qaaz QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw QaO.
Theorem Ye6q input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd3J,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yd3J b)in Next.
assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(Ye6l input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter(YCq s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(YCq z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp&Ye6r&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaG Y03 YZJ b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(Ye6p b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yaq out YZJ u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUQ _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywk st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yaq out Ywk mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd3L st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:Yd3E b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G&Old);apply(Yd3A b mid bo arr idx w hp(Yac hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybr _ _ _ _ StoreRun))as Lmid.
destruct(YaG(YBA(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3X mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
exact(YCq f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(Ykz _ _ _ _ R)Exit)))(Ye6o en f bo arr idx w addr hp v Me(YCq mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Qasx.
Module Qasy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 Qab3 QEC QRR Qab2 Qbf.
Lemma Ye6s {F}(s t:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof S as(hp&a&d&e&H&Al&Hi&_).
apply(Yd3A s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yn;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Lemma Ye6t {F} root(start s t:state 64 F)key sh f args q:code s=Yi ->arithmetic_reader 8 f=true ->reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(None,t) ->exists v en last,reached root start q en/\locals en=locals(set_var key v s) /\ evaluate(q,en)=(None,last) /\memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s/\Yj t=Yj last/\clock t=clock last.
Proof.
intros C Read Site Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Nz;[discriminate Run|apply N.eqb_neq in Nz];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Get;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Sh;[apply andb_true_iff in Sh as[Sh Rt];apply bool_decide_spec in Sh,Rt|discriminate Run].
set(en:=set_var key v(set_locals(locals s)mid))in*;destruct(evaluate(q,en))as[r last]eqn:Tail;injection Run as -> <-.
exists v,en,last;split;[eapply reached_child;[exact Site|eapply continuation_run;[exists vs;exact(conj A(conj L Nz))|exact Get|exact Sh|exact Rt]]|].
split;[reflexivity|split;[exact Tail|]].
rewrite C in L;pose proof(Yb3 8 f Read vs pc ls rt L(set_locals ls(dec_clock s))mid _ C Get)as Data.
destruct(evaluate_invariants _ _ _ _ Get)as(D&_&B&_).
injection Data as Mem G;exact(conj Mem(conj G(conj D(conj B(conj eq_refl eq_refl))))).
Qed.
End Qasy.
Module Qasz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QaT Qab QU Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qaf QG Qt3 Qaa QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QaA QEC QRR Qab2 QY.
Import SourceSemantics.
Import QmK Qasp Qb9.
Local Opaque guestAst Yi.
Import Qasq QIp Qr7.
Import Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qdi Qasx QhC QaIw QaM.
Import alist.
Definition withdrawal_row_address rows j:=(Yg1 rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input(rows bs:word 64)j count:sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,Yg1;rewrite Yq by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=YBA(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Theorem Ye6u input ctxt s0 k out s t bo arr idx w rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(YkD _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change(withdrawal_tables z bo arr idx w);exact(Ye6q input ctxt s0 k out en z bo arr idx w addr lower v D Out Path(YCq s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
End Qasz.
Module QXC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 QY.
Import SourceSemantics.
Import QmK Qasp Qb9 Qah.
Local Opaque guestAst Yi.
Import Qasq QIp Qr7.
Import Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qasx QhC QaIw QaM.
Import alist.
Import Qasy Qasz Qk6 QaZ.
Definition withdrawal_iteration:=match Yh guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
Theorem Ye6v input ctxt s0 k out s t bo arr idx w rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YwI _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YwI _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YRx)=_=>set(b:=YRx)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out A2))).
destruct(Ye6t _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya5 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Yg1 rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w b en Mem G Dom Byte(YCq s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Ye6u input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya5 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(Ye6s mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
apply(YCq last _ _ _ _ _ Exit);exact(YCq after last _ _ _ _ F Cl).
Qed.
End QXC.
Module Qu4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QY QaW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdf QaW QvK Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import QEK Qb9 QvZ QED.
Theorem YwG input ctxt s0 k out p s bs buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out p s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)sk_key=Some(ValWord buf) ->w2n bs+168<=w2n buf.
Proof.
intros D start At Later B K;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good Bad At)as(q&st&Mark&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _ C Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YDq input ctxt s0 k st D Reach)as(key&Sk&owner&tab&Bs&Slot&Low&Gap&Fit&Empty).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full;pose proof(YN _ _ C _ _ Reach)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&All&_).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),Bs in B;injection B as<-.
rewrite(proj2(Yaf _ _ All _ _ _ _ Cs Stable Full)),Sk in K;injection K as<-;lia.
Qed.
Corollary Ye6w input ctxt s0 k out p s bo arr idx w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo.
Proof.
intros D start At Later(hp&a&d&e&H&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&_).
pose proof(YwG input ctxt s0 k out p s _ _ D At Later Bs Sk);lia.
Qed.
End Qu4.
Module Qat0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX Qaax.
Theorem Ye6x {F}(s t:state 64 F)bo arr idx w dest key val ret b n cell:mapped s ->withdrawal_tables s bo arr idx w -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y0Y w bo arr b n ->YD b n cell ->memory t cell=memory s cell.
Proof.
intros M State Select Low High T K V Run Owned Inside.
pose proof State as(hp&a&d&e&Hp&Al&Fit&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Gr).
assert(Sel:exists arrays,List.In(YnT dest arrays)(Ycya w a d e)).
{ destruct Select as[->|[->| ->]];[exists a|exists d|exists e];cbn[Ycya List.In];auto. }
destruct Sel as(arrays&In);set(tab:=YnT dest arrays)in*.
assert(G:Yeq s hp(Y0Y w bo arr)[tab])by(eapply Ycxz;[intros q[<-|[]];exact In|exact Gr]).
pose proof(Yd3B s bo arr idx w hp State Hp)as Bounds.
destruct(YcUd s t hp(Y0Y w bo arr)tab[]key val ret G ltac:(intros q[])Bounds ltac:(intros x Read;destruct(Yd3C w bo arr key Low High x Read)as(ptr&len&O&C);exists ptr,len;split;[left;exact O|exact C])ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia)Hp Al Fit M T K V Run)as(stop&new&H&A&Range&Group&Frame).
exact(Frame b n cell(or_introl Owned)Inside).
Qed.
Corollary Ye6y {F}(s t:state 64 F)bo arr idx w dest key val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Dest Low High T K V Run Base End.
apply(Ye6x s t bo arr idx w dest key val ret(n2w sourceBase)(w2n(w_bs w)-sourceBase)cell M W Dest Low High T K V Run).
- unfold Y0Y,YcyU;auto 8.
- unfold YD;change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in*;lia.
Qed.
Import QEC QaA.
Lemma Ye6z {F}(s t:state 64 F)bo arr idx w f key v addr val cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->f<>TransactionWrite ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];exact(Ye6y en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qat0.
Module Qat1.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QcH QQ QT QU Qae QbV Qad Qat Qau Qa9 QaQ.
Open Scope N_scope.
Theorem Ye70 {F}(s t:state 64 F)hp r key value ret:YaB s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->112<=w2n key ->w2n key+Yaw r+7<=w2n(Yo r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,88<=w2n cell ->w2n cell+8<=w2n(Yo r) ->memory t cell=memory s cell.
Proof.
intros Ready H Al Lim Low High M T K V Run.
set(tab:=Yo r)in*.
set(prefix:=fun(b:word 64)(n:N)=>b=n2w 88/\n=w2n tab-88).
assert(Base:w2n(n2w 88:word 64)=88)by reflexivity.
assert(End:w2n tab+88<=w2n hp)by(exact(proj2(Ydw s hp r tab 88 Ready(or_introl(conj eq_refl eq_refl))))).
assert(G:Yeq s hp prefix[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]]Ne;contradiction].
intros b n c k(-> & ->)Seg;left;destruct(Ydw s hp r c k Ready Seg);unfold tab in*;lia. }
destruct(YcUd s t hp prefix r[]key value ret G ltac:(intros q[])ltac:(intros b n(-> & ->);lia)ltac:(intros cell(j&Bound& ->);exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|];unfold YD;rewrite(YoW key(Yaw r)j)by(pose proof(w2n_lt tab);lia);lia)ltac:(pose proof(w2n_lt tab);lia)H Al Lim M T K V Run)as(stop&updated&_&_&_&_&Keep).
intros cell L R;apply(Keep(n2w 88)(w2n tab-88)cell);[left;split;reflexivity|unfold YD;lia].
Qed.
End Qat1.
Module Qat2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QasA Qaaw QhX QED QbV QaE Qac QlH QJ Qab QQ Qae Qat QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat1 QbV QiN Qaax.
Theorem Ye71 {F}(s t:state 64 F)bo arr idx w dest key val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->88<=w2n cell ->w2n cell+8<=w2n dest ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Floor End.
destruct State as(hp&a&d&e&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&First&Second&Rd&Wr&_&_&_&_&_&_&_&_&_&Gr).
assert(Sel:exists arrays,List.In(YnT dest arrays)(Ycya w a d e)).
{ destruct Dest as[->|[->| ->]];[exists a|exists d|exists e];cbn[Ycya List.In];auto. }
destruct Sel as(arrays&In).
pose proof(proj1(proj1 Gr _ In))as Ready.
apply(Ye70 s t hp(YnT dest arrays)key val ret Ready H Al Cap);try assumption.
- unfold sourceBase in Low;lia.
- change(w2n key+20+7<=w2n dest);destruct Dest as[->|[->| ->]];lia.
Qed.
Theorem Ye72 {F}(s t:state 64 F)bo arr idx w dest key val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->w2n(w_log w)+YP<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Start End.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&Blo&Log&Past&Gap&Fit&_&_&_&Rd&Wr&Sg&Top&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;repeat destruct Mem as[<-|Mem];try contradiction;rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as W.
change(memory(Yj t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell).
rewrite(Ye71 en fin bo arr idx w dest key val rv cell(path_mapped _ _ _ _ M Site)W(or_intror Dest)Low High Te Ke Ve Call ltac:(lia)ltac:(destruct Dest as[->| ->];lia)).
apply Write;lia.
Qed.
Import extra.
Import panLang.
Import QaB QRR QEC QaA Qic.
Lemma Ye73 {F}(s t:state 64 F)bo arr idx w key v addr val cell:let f:=TransactionWrite in mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->w2n(w_log w)+YP<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run After Before;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(Ye72 en z bo arr idx w _ addr val rv cell M S(or_intror eq_refl)Lo End eq_refl eq_refl eq_refl Body After Before).
Qed.
Lemma Ye74 {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->w2n(w_log w)+YP<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
change(memory(Yj t)cell=memory s cell);rewrite(Ykz _ _ _ _ End);exact(Ye73 s u bo arr idx w(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val cell M W Lo Hi A V Call After Before).
Qed.
Lemma Ye75 {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->w2n(w_log w)+YP<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;exact(Ye74 en fin bo arr idx w addr val rv cell Me(YCq s en _ _ _ _ Entry W)Lo Hi K Va E After Before).
Qed.
End Qat2.
Module Qat3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX Qaax Qat2 QEC QaA.
Lemma Ye76 {F}(s t:state 64 F)bo arr idx w f key v addr val cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->f<>TransactionWrite ->88<=w2n cell ->w2n cell+8<=w2n(YLO w f) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];exact(Ye71 en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qat3.
Module Qat4.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QasA Qaax QhX QED QbV QaE QQ Qae Qat Qau QU QT Qa9 QaQ.
Open Scope N_scope.
Definition Ye77 {F}(s:state 64 F)w(bo:word 64):=forall hp arrays,Yn s hp ->YaB s hp(YnT(w_bt w)arrays) ->forall b len,YV(YnT(w_bt w)arrays)b len ->w2n b+len<=w2n(w_log w) \/w2n bo<=w2n b.
Theorem Ye78 {F}(s t:state 64 F)bo arr idx w key val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->Ye77 s w bo ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")(w_bt w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Gap Low Bound T K V Run Before After.
pose proof State as(hp&a&d&e&Hp&Al&Fit&_&_&_&_&_&Buf&Log&Past&Out&Tx&_&_&_&Rd&Wr&Stor&Top&_&_&_&_&_&_&_&Gr).
set(r:=YnT(w_bt w)a).
assert(Member:List.In r(Ycya w a d e))by(left;reflexivity).
pose proof(proj1 Gr r Member)as(Ready&Old).
set(region:=fun(b:word 64)(n:N)=>Y0Y w bo arr b n \/(b=w_log w/\n=w2n bo-w2n(w_log w))).
assert(G:Yeq s hp region[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]]Ne;contradiction].
intros b n c k[O|(-> & ->)]S;[exact(Old b n c k O S)|].
destruct(Gap hp a Hp Ready c k S);unfold YU;lia. }
pose proof(Yd3B s bo arr idx w hp State Hp)as Bounds.
destruct(YcUd s t hp region r[]key val ret G ltac:(intros q[])ltac:(intros b n[O|(-> & ->)];[exact(Bounds b n O)|change YP with 16777216 in Past;lia])ltac:(intros x Read;destruct(Yd3C w bo arr key Low Bound x Read)as(b&n&O&C);exists b,n;split;[left;left;exact O|exact C])ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia)Hp Al Fit M T K V Run)as(stop&new&H&A&Range&Group&Frame).
apply(Frame(w_log w)(w2n bo-w2n(w_log w))cell);[left;right;auto|unfold YD;lia].
Qed.
Import extra.
Import panLang.
Import QEC QaA.
Lemma Ye79 {F}(s t:state 64 F)bo arr idx w key v addr val cell:let f:=BlockRead in mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->Ye77 s w bo ->w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Gap Base Before;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(Ye78 en z bo arr idx w addr val rv cell M S Gap Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qat4.
Module Qat5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeO QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qaf QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qac Qab1 QEC QaY QRR Qab2 Qic QHD Qkt Qc7 QaU QY.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qat0 Qasp Qat3 Qat4.
Theorem Ye7A {F}(s t:state 64 F)bo arr idx w addr cell rv:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->88<=w2n cell ->w2n cell+8<=w2n(w_rd w) -> (forall en f r,reached opt s(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->Ya en(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return r),f) ->memory f cell=memory en cell) -> (forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before BlockMark Witness Run.
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(Ye76 s u bo arr idx w TransactionRead keyexp one addr(n2w 1)cell M W Lo Hi A eq_refl Mark ltac:(discriminate)Base Before)as Keep.
rewrite<-Keep;pose proof(Yd3V s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- change(memory(Yj t)cell=memory(Yj u)cell);rewrite Frame;reflexivity.
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(YCq u m _ _ _ _ Frame U)as Wm.
pose proof(Ye76 m z bo arr idx w TransactionRead keyexp one addr(n2w 1)cell Mm Wm Lo Hi Key eq_refl Again ltac:(discriminate)Base Before)as KeepZ.
pose proof(Yd3V m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm Wm Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
change(memory(Yj t)cell=memory(Yj u)cell);rewrite Final,<-Frame;change(memory fin cell=memory m cell);rewrite<-KeepZ.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+change(memory(Yj fin)cell=memory(Yj z)cell);rewrite Same;reflexivity.
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(YCq z en _ _ _ _ Entry Zt)as We.
pose proof(Ye6U en f bo arr idx w addr r Me We Lo Hi Ae Record)as Ft.
pose proof(BlockMark en f r Site We Ae Record)as Marked.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
pose proof(Witness before last v Visit(YCq f before _ _ _ _ Exit Ft)End Time)as WLast.
change(memory(Yj fin)cell=memory(Yj z)cell);rewrite Last,<-Entry;change(memory last cell=memory en cell);rewrite WLast.
change(memory(Yj before)cell=memory en cell);rewrite Exit;exact Marked.
Qed.
Import SourceSemantics.
Import Qh9 QhW Qjp Qah Qc1.
Local Opaque guestAst Yi.
Theorem Ye7B input ctxt s0 k s t bo arr idx w addr cell nib rv lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start opt s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->w2n YG<=w2n cell ->w2n cell+8<=w2n bo ->w2n(w_log w)<=w2n cell -> (forall en,reached opt s(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->Ye77 en w bo) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Log Gaps Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&OutputTop&ArrayTop&_&_&_&ReadTop&_).
apply(Ye7A s t bo arr idx w addr cell rv Ms W Lo Hi Key); [change(w2n YG)with 2701132496 in Front;lia|lia| | |exact Run].
{ intros en f r Site Tables Addr Record.
destruct(YaG(YGm BlockRead keyexp one)_ en f r eq_refl Record)as(marked&SetIt&Done).
change(memory(Yj f)cell=memory en cell);rewrite(Ykz _ _ _ _ Done).
exact(Ye79 en marked bo arr idx w keyexp one addr(n2w 1)cell(path_mapped _ _ _ _ Ms Site)Tables Lo Hi Addr eq_refl SetIt(Gaps en Site Tables)Log Before). }
intros en last v Visit State End Time.
destruct State as(hp&a&d&e&H&Al&Limit&Sk&J&Cap&Bs&Ts&Low&Gap&Lg&Bo&Arr&Floor&Bt&Lr&Lw&Ls&Lst&Top&_).
assert(Ne:FLOOKUP(globals en)YaF=Some(ValWord nib))by(rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)opt s after_block_read en(proj1 Ms)ltac:(vm_compute;reflexivity)Visit));exact Nib).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
exact(YkW en last cell v(YN _ _(proj1 M)_ _ Site) (initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia)Ne Below Front U P End ltac:(lia))End).
Qed.
End Qat5.
Module Qat6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qaf QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 Qic Qc7 QY.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qat0 Qasp Qat5.
Theorem Ye7C {F}(s t:state 64 F)bo arr idx w addr cell rv:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) -> (forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before Witness Run.
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bt&Top&Rd&_).
apply(Ye7A s t bo arr idx w addr cell rv M W Lo Hi A); [change sourceBase with 2701131776 in Base;lia|lia| |exact Witness|exact Run].
intros en f r Site Tables Addr Record.
destruct(YaG(YGm BlockRead keyexp one)_ en f r eq_refl Record)as(marked&SetIt&Done).
change(memory(Yj f)cell=memory en cell);rewrite(Ykz _ _ _ _ Done).
exact(Ye6z en marked bo arr idx w BlockRead keyexp one addr(n2w 1)cell(path_mapped _ _ _ _ M Site)Tables Lo Hi Addr eq_refl SetIt ltac:(discriminate)Base Before).
Qed.
Import SourceSemantics.
Import Qh9 QhW Qjp Qah Qc1.
Local Opaque guestAst Yi.
Theorem Ye7D input ctxt s0 k s t bo arr idx w addr cell nib rv lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start opt s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Ye7C s t bo arr idx w addr cell rv Ms W Lo Hi Key);[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Front;lia|exact Before| |exact Run].
intros en last v Visit State End Time.
destruct State as(hp&a&d&e&H&Al&Limit&Sk&J&Cap&Bs&Ts&Low&Gap&Lg&Bo&Arr&Floor&Bt&Lr&Lw&Ls&Lst&Top&_).
assert(Ne:FLOOKUP(globals en)YaF=Some(ValWord nib))by(rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)opt s after_block_read en(proj1 Ms)ltac:(vm_compute;reflexivity)Visit));exact Nib).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
exact(YkW en last cell v(YN _ _(proj1 M)_ _ Site) (initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia)Ne Below Front U P End ltac:(lia))End).
Qed.
End Qat6.
Module Qat7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 QbC Qic QY.
Import SourceSemantics.
Import QmK Qasp Qb9 Qah.
Local Opaque guestAst Yi.
Import Qasq QIp Qu2 Qfv Qat6.
Theorem Ye7E input ctxt s0 k out s t bo arr idx w addr cell lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(w2n cell+8<=w2n bo \/w2n cell+8<=w2n(w_bs w)) -> (forall en z val,reached Yaq out(Yh guestFn_get_account_optional)en ->globals en=globals s ->withdrawal_tables en bo arr idx w ->Ya en(strlit "addr")addr ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return val),z) ->lower<=clock z ->memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time Upper Optional.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(Ye6W input ctxt s0 k out en z bo arr idx w addr lower v D Out Here(YCq s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Word:memory z cell=memory en cell).
{ apply(Optional en z v Here eq_refl(YCq s en _ _ _ _ eq_refl W)eq_refl Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(YCq z b _ _ _ _ eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
change(memory(Yj t)cell=memory s cell);rewrite Exit,(Ykz _ _ _ _ End);change(memory mid cell=memory en cell);rewrite<-Word;change(memory mid cell=memory b cell).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|reflexivity].
pose proof B as(hp&a&d&e&H&Al&Limit&Sk&J&Cap&Bs&Ts&Low&Gap&Lg&Bo&Arr&Floor&Bt&Lr&Lw&Ls&Lst&Top&_).
apply(YcbN b mid hp(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Next))H Limit Call);destruct Upper;lia.
Qed.
End Qat7.
Module Qat8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2 QY.
Import SourceSemantics.
Import Qc1 QmK Qasp Qb9.
Local Opaque guestAst Yi.
Import Qasq QIp Qat6 Qat7.
Theorem Ye7F input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Time Front Before Nib Below.
apply(Ye7E input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Time(or_intror Before)).
intros en z val Here Same Tables Key Get Cut.
apply(Ye7D input ctxt s0 k en z bo arr idx w addr cell nib val lower D(reached_trans _ _ _ _ _ _ Out Here)Tables Lo Hi Key Front Before);try assumption.
now rewrite Same.
Qed.
End Qat8.
Module Qat9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac Qat0.
Theorem Ye7G {F}(s t:state 64 F)bo arr idx w dest key val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M State Dest Lo Bound T K V Run Base Before Journal.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Ye6y en fin bo arr idx w dest key val rv cell(path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call Base Before)as Out.
change(memory(Yj t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell);rewrite Out.
pose proof State as(hp0&a0&d0&e0&H0&Al0&Lim0&_&_&_&_&_&_&_&_&_&_&_&Btop&Lr&Lw&Ls&Lst&Top&_).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-;apply Write;lia.
Qed.
Import Qic QRR QEC QaA.
Lemma Ye7H {F}(s t:state 64 F)bo arr idx w key v addr val cell:let f:=TransactionWrite in mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Base Before Journal;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);exact(Ye7G en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before Journal).
Qed.
Lemma Ye7I {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
change(memory(Yj t)cell=memory s cell);rewrite(Ykz _ _ _ _ End);exact(Ye7H s u bo arr idx w(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val cell M W Lo Hi A V Call Base Before Journal).
Qed.
Lemma Ye7J {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;exact(Ye7I en fin bo arr idx w addr val rv cell Me(YCq s en _ _ _ _ Entry W)Lo Hi K Va E Base Before Journal).
Qed.
End Qat9.
Module QatA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QaY QRR Q3u Qab2 Qbf QbC Qic Qasv Qat9 Qat2.
Definition Ye7K w(bo cell:word 64):= (sourceBase<=w2n cell/\w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/ (w2n(w_log w)+YP<=w2n cell/\w2n cell+8<=w2n bo).
Lemma Ye7L {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->Ye7K w bo cell ->memory t cell=memory s cell.
Proof.
intros M W Low Bound Arg Value Run[(L&B&J)|(L&B)].
- exact(Ye7J s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B J).
- exact(Ye75 s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B).
Qed.
Lemma Ye7M {F}(s t:state 64 F)bo arr idx w addr ret cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->Ye7K w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A Run Window.
destruct(YaG(YBA(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd3W s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(YCq fin u _ _ _ _ Exit(Ye6m en fin bo arr idx w v Me(YCq s en _ _ _ _ Entry S)E))as U.
pose proof(YSH en fin v Me(Yd3Q _ _ _ _ _(YCq s en _ _ _ _ Entry S))E)as Data;injection Data as Mem _.
assert(C:memory u cell=memory s cell)by(change(memory(Yj u)cell=memory(Yj s)cell);rewrite Exit,<-Entry;exact(f_equal(fun m=>m cell)Mem)).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Clear);exact A).
destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
rewrite<-C;change(memory(Yj t)cell=memory u cell);rewrite(Ykz _ _ _ _ End);exact(Ye7L u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1))cell(YI _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt Window).
Qed.
Theorem Ye7N {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Ye7K w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A V Run Window;destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yd3Z s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(Ye7L s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))cell M S Lo Hi A V Write Window)as Word.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Yd3S bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q b last ret eq_refl Tail)as(z&Test&End)end.
change(memory(Yj last)cell=memory s cell);rewrite(Ykz _ _ _ _ End),<-Word.
assert(Bword:memory b cell=memory u cell)by(change(memory mid cell=memory u cell);exact(f_equal(fun m=>m cell)Mem)).
rewrite<-Bword;change(memory z cell=memory b cell).
destruct(YrC _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|reflexivity].
destruct(Yd3W b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
change(memory(Yj z)cell=memory(Yj b)cell);rewrite Exit,<-Entry;exact(Ye7M en fin bo arr idx w addr v0 cell Me(YCq b en _ _ _ _ Entry Up)Lo Hi Addr E Window).
Qed.
End QatA.
Module QatB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import Qbj QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 Qbf Qic.
Import SourceSemantics.
Import QmK Qasp Qb9 Qah.
Local Opaque guestAst Yi.
Import Qasq QIp Qfv Qaay QaB Qr7 Qbj.
Import QaB Qad Qic Qfv Qab Qbf Qaaz QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw QaO Qat8 QatA.
Theorem Ye7O input ctxt s0 k out s t bo arr idx w addr cell lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->Ye7K w bo cell -> (forall en z ret,reached Yaq out(Yh guestFn_get_account)en ->globals en=globals s ->withdrawal_tables en bo arr idx w ->Ya en(strlit "addr")addr ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Before Window Getter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd3J,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yd3J b)in Next.
assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(Ye6l input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter(YCq s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
assert(Wz:memory z cell=memory s cell).
{ apply(Getter _ z ret Enter eq_refl(YCq s _ _ _ _ _ eq_refl Input)eq_refl Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(YCq z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp&Ye6r&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaG Y03 YZJ b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(Ye6p b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yaq out YZJ u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUQ _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywk st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yaq out Ywk mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd3L st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:Yd3E b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G&Old);apply(Yd3A b mid bo arr idx w hp(Yac hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x OldBound _;exact(Old x OldBound). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybr _ _ _ _ StoreRun))as Lmid.
destruct(YaG(YBA(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3X mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
assert(Bhp:w2n cell+8<=w2n hp).
{ pose proof State as(hp0&a0&d0&e0&H0&Al0&Lim0&_&_&_&_&_&_&_&_&Gap0&Fit0&_&_&Btop&Lr&Lw&Ls&Lst&Top&_).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-;lia. }
pose proof(proj2 Fm cell Bhp)as Wmid.
change(memory(Yj t)cell=memory s cell);rewrite End,Finish,(Ykz _ _ _ _ R),Exit.
change(memory f cell=memory s cell);rewrite<-Wz.
change(memory f cell=memory b cell);rewrite<-Wmid.
change(memory f cell=memory(Yj mid)cell);rewrite<-Entry.
exact(Ye7N en f bo arr idx w addr hp v cell Me(YCq mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev Window).
Qed.
End QatB.
Module QatC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2.
Import SourceSemantics.
Import Qc1 QmK Qasp Qb9.
Local Opaque guestAst Yi.
Import Qasq QIp Qr7.
Import Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qat8 QatB QatA.
Theorem Ye7P input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Front Before Journal Nib Below.
apply(Ye7O input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site Input Order Lo HiKey Akey U P Run Cut ltac:(lia)).
- left;split;[|exact(conj Before Journal)].
change(w2n YG)with 2701132496 in Front;change sourceBase with 2701131776;lia.
- intros en z ret Enter Name Tables Addr Look Time.
apply(Ye7F input ctxt s0 k out en z bo arr idx w addr cell nib lower ret D Out Enter Tables Order Lo HiKey Addr U P Look Time);try assumption.
now rewrite Name.
Qed.
End QatC.
Module QatD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2 QY.
Import SourceSemantics.
Import Qc1 QmK Qasp Qb9.
Local Opaque guestAst Yi.
Import Qasq QIp Qr7.
Import Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qat8 QatA QatB Qat7 Qat5 Qat4.
Theorem Ye7Q input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->w2n(w_log w)+YP<=w2n cell ->w2n YG<=w2n cell ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell -> (forall en,reached Yaq out(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->Ye77 en w bo) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Cut End Log Front Nib Below Gaps.
apply(Ye7O input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Cut End(or_intror(conj Log End))).
intros getter z ret Here Same Tables Key Get Time.
apply(Ye7E input ctxt s0 k out getter z bo arr idx w addr cell lower ret D Out Here Tables Order Lo Hi Key U P Get Time(or_introl End)).
intros en fin value At Ge Te Ae Read Tfin.
apply(Ye7B input ctxt s0 k en fin bo arr idx w addr cell nib value lower D(reached_trans _ _ _ _ _ _ Out At)Te Lo Hi Ae Front End ltac:(lia));try assumption.
- intros x Visit Wx;exact(Gaps x(reached_trans _ _ _ _ _ _ At Visit)Wx).
- now rewrite Ge,Same.
Qed.
End QatD.
Module QatE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qaf QG Qt3 QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qac Qab1 QaA QEC QRR Qab2 QY.
Import SourceSemantics.
Import Qc1 QmK Qasp Qb9 Qah.
Local Opaque guestAst Yi.
Import Qasq QIp Qr7.
Import Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qdi Qasx QhC QaIw QaM.
Import alist.
Import QatC Qasz QatD Qat4.
Definition Ye7R {F}(out:state 64 F)bo arr idx w(cell:word 64):= (w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/ (w2n cell+8<=w2n bo/\w2n(w_log w)+YP<=w2n cell/\ forall en,reached Yaq out(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->Ye77 en w bo).
Theorem Ye7S input ctxt s0 k out s t bo arr idx w rows j count lower cell nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->w2n YG<=w2n cell ->Ye7R out bo arr idx w cell ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time Front Window Nib Below.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(YkD _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change(memory z cell=memory en cell);destruct Window as[(Before&Journal)|(EndCell&Log&Gaps)].
- exact(Ye7P input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path(YCq s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time Front Before Journal Nib Below).
- exact(Ye7Q input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path(YCq s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time EndCell Log Front Nib Below Gaps).
Qed.
Import Qasy Qasz Qk6 QaZ Qdo QXC.
Theorem Ye7T input ctxt s0 k out s t bo arr idx w rows j n lower cell nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->w2n YG<=w2n cell ->Ye7R out bo arr idx w cell ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time Front Window Nib Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YwI _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YwI _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YRx)=_=>set(b:=YRx)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out A2))).
destruct(Ye6t _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya5 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Yg1 rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w b en Mem G Dom Byte(YCq s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(Ne:FLOOKUP(globals en)YaF=Some(ValWord nib))by(rewrite G;exact Nib).
pose proof(Ye7S input ctxt s0 k out en mid bo arr idx w rows j n lower cell nib D Out At We Order Lo Span Live R U P Credit Cut Front Window Ne Below)as Mid.
destruct(Ya5 _ _ _ _ Rest)as(after&Clear&Inc).
assert(Cm:memory after=memory mid).
{ rewrite evaluate_eqn in Clear;cbn[evaluate_body eval]in Clear;destruct(is_valid_value _ _ _ _)in Clear;[injection Clear as<-;reflexivity|discriminate Clear]. }
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
lazymatch type of Exit with Yj ?x=_=>change(memory(Yj x)cell=memory s cell)end;rewrite Exit,F;change(memory after cell=memory b cell);rewrite Cm,Mid,Mem;reflexivity.
Qed.
Import QXC Qd0 Qjp.
Theorem Ye7U input ctxt s0 k out bo arr idx w rows n lower cell nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n cell ->Ye7R out bo arr idx w cell ->w2n nib+64<=w2n cell ->forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Window Below s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time Nib;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;reflexivity].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(Ye6v input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here(YCq s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhI(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
pose proof(Ye7T input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower cell nib D Out Here(YCq s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia)Front Window Nib Below)as Keep.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code(dec_clock s)=Yi)by(exact(YN _ _ C0 _ _(reached_trans _ _ _ _ _ _ Out Here))).
assert(Nm:FLOOKUP(globals mid)YaF=Some(ValWord nib))by(rewrite(Yao _ _(proj1 nibble_key_checked)(withdrawal_iteration,dec_clock s)C eq_refl _ _ Body);exact Nib).
change(memory mid cell=memory s cell)in Keep;rewrite<-Keep;exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time Nm).
Qed.
End QatE.
Module QatF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 Qab3 QZ QEC QRR Qab2.
Import SourceSemantics.
Import QmK Qasp.
Local Opaque guestAst Yi.
Import Qasq QIp QaC Qr7.
Import Qab Qast QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qasx QaIw QaM.
Import alist.
Import Qasy Qasz QaZ QXC Qa1 Qe7 QfU.
Definition withdrawal_inputs {F} := @QfU.withdrawal_inputs F.
Definition withdrawal_merge:=YBA(strlit "incorporate_tx_into_block")[].
Lemma returning_input_decl {F} root(start s t:state 64 F)key sh e q ret:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->exists v z,eval s e=Some v/\reached root start q(set_var key v s) /\evaluate(q,set_var key v s)=(Some(panSem.Return ret),z) /\t=YcX s z key.
Proof.
intros Site Run;destruct(YDA _ _ _ _ _ _ _ _ _ Site Run)as(v&z&V&_&A&E).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x&y&X&Y& ->);rewrite V in X;injection X as<-;rewrite E in Y;injection Y as<-;exists v,z;auto.
Qed.
Lemma withdrawal_field_read {F}(s:state 64 F)pl off value v:Ya s(strlit "pl")pl ->Yl s pl off=panSem.Word value ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "pl");Const(n2w off)]))=Some v ->v=ValWord value.
Proof.
intros P W;cbn[eval extra.OPT_MMAP];rewrite P;change(mem_load One(pl+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v ->v=ValWord value).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _);[unfold Yl in W;rewrite W;intros[= <-];reflexivity|discriminate].
Qed.
Import QatE.
End QatF.
Module QRu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2.
Import SourceSemantics.
Import QmK Qasp.
Local Opaque guestAst Yi.
Import Qasq QIp Qr7.
Import Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qasx QaIw QaM.
Import alist.
Import Qasy Qasz QXC Qe7 QfU QatF.
Definition withdrawal_inputs {F} := @QatF.withdrawal_inputs F.
Definition withdrawal_merge:=QatF.withdrawal_merge.
Definition returning_input_decl {F} := @QatF.returning_input_decl F.
Definition withdrawal_field_read {F} := @QatF.withdrawal_field_read F.
End QRu.
Module QGx.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaQ Qu5 Qap.
Import Qef.
Local Opaque evaluate Yi.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation YcTh:= (Yh guestFn_update_builder_from_tx).
Import Qki QED QeN.
Definition YLL:=map strlit["idx_start_account";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition account_scan_writer f:=Ysy YcTi f||Ysy YLL f.
Import QaT.
End QGx.
Module QatG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import Qeh Qav Qkl QJ QT QN Qkb Qef QGx Qasg Qfm Qdc.
Definition Ye7V:=map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition YZB:=map Yh[guestFn_add_balance_change;guestFn_add_nonce_change;guestFn_add_code_change;guestFn_bal_remove_change].
Definition Ye7W:=Eval vm_compute in call_closure 5000[]Ye7V.
Definition Ye7X(f:funname):=existsb(fun g=>bool_decide(g=f))Ye7W.
Definition Ye7Y(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YJi f&&negb(match args with Var Global k::_=>bool_decide(k=strlit "bal_accounts")|_=>false end) |_=>false end.
Definition delete_start(p:prog 64):=match p with|Dec k _ _(Dec t _ _(DecCall l _ f _(Seq(If _ _ _)_)))=>bool_decide(k=strlit "klen") &&bool_decide(t=strlit "stride") &&bool_decide(l=strlit "leaf") &&bool_decide(f=strlit "htab_find_leaf") |_=>false end.
Definition vector_start(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "bal_ensure_account") ||bool_decide(f=strlit "htab_get") |_=>false end.
Example vector_calls_checked:forallb(YaD Ye7Y Ye7X)(functions guestAst)=true/\ forallb(YaD delete_start Ye7X)(functions guestAst)=true/\ forallb(YaD vector_start Qdc.writer_family)(functions guestAst)=true/\ delete_start(Yh guestFn_htab_del)=true/\ forallb(fun p=>excludes_site Ye7Y Ye7X p&&excludes_site delete_start Ye7X p&&vector_start p&&YFd p&&negb(YGh p))YZB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ye7Z:~List.In(strlit "idx_start_account")Ye5m.
Proof. intros[E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Lemma Ye7a:~List.In(strlit "get_code")Ye5m.
Proof. intros[E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Local Opaque functions guestAst Yi.
Lemma Ye7b f(vs:list(panSem.v 64))p ls rt:List.In f YLL ->List.In f Ye5m ->lookup_code Yi f vs=Some(p,(ls,rt)) ->List.In p YZB.
Proof.
intros Name V Look;destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(False_rect _(Ye7Z V)).
- exact(False_rect _(Ye7a V)).
- lookup_merge_table_body Look(Yh guestFn_add_balance_change);cbn[YZB List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_add_nonce_change);cbn[YZB List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_add_code_change);cbn[YZB List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_bal_remove_change);cbn[YZB List.map List.In];tauto.
Qed.
Lemma Ye7c p:List.In p YZB ->excludes_site Ye7Y Ye7X p=true/\excludes_site delete_start Ye7X p=true/\ vector_start p=true/\YFd p=true/\YGh p=false.
Proof.
intros I;destruct vector_calls_checked as(_&_&_&_&All);rewrite forallb_forall in All;specialize(All _ I).
repeat rewrite Bool.andb_true_iff in All;destruct All as((((A&B) &C) &D) &E);apply Bool.negb_true_iff in E;tauto.
Qed.
Lemma Ye7d {F} p(s u:state 64 F):List.In p YZB ->code s=Yi ->~reached p s(Yh guestFn_htab_del)u.
Proof.
intros P C At;destruct vector_calls_checked as(_&Safe&_&Yes&_).
destruct(Ye7c p P)as(_&Check&_).
pose proof(YaR _ _ Safe p s _ u C Check At);congruence.
Qed.
End QatG.
Module QatH.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qkb.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qu5.
Import words.
Import asm.
Import Qok.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition union_header(p:prog 64):=match p with|Dec k One(panLang.Load One(Op asm.Add[Var Local src;panLang.Const off])) (Dec i One _(Seq(While _ _)_)) =>bool_decide(k=strlit "cap" /\src=strlit "src" /\off=n2w 24/\i=strlit "i") |_=>false end.
Definition named_union f:=bool_decide(f=strlit "htab_union_into").
Local Opaque Yi evaluate guestAst.
End QatH.
Module QatI.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ Qkb.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qu5 QU.
Import words.
Import asm.
Import Qok QU.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QatH Qkl Qab QbX.
Import list.
Import QVb Qef QV6 QCK Qat Qae QaJ QU QQ Qad QUI QED QaQ QM4.
Definition Ye7e {F}(en:state 64 F)ts cell pins dst:=exists(hp:word 64)r,Yo r=dst/\Yn en hp/\w2n hp<=w2n Yy/\Ybl en hp r/\ forall a,YFf ts cell pins a ->Ydg2 hp r a.
Lemma Ye7f {F}(en z:state 64 F)ts cell pins dst key value ret:mapped en ->Ye7e en ts cell pins dst ->Ya en(strlit "t")dst ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(setter,en)=(Some(panSem.Return ret),z) ->forall a,YFf ts cell pins a ->memory z a=memory en a.
Proof.
intros M(hp&r& <- &H&Fit&Ready&Sep)T K V Run a Own.
exact(YJv en z hp r key value ret a Ready H Fit M T K V Run(Sep a Own)).
Qed.
End QatI.
Module QatJ.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ Qkb.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qu5.
Import words.
Import asm.
Import Qok.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QatH Qkl Qab QbX.
Import list.
Import QVb Qef QV6 QCK Qat Qae QaJ Qad QUI QED QaQ QM4 QatI Qbh Qa9 Qau.
Lemma Ye7g {F}(en:state 64 F)hp owns rows target ts cell pins:Yn en hp ->w2n hp<=w2n Yy ->Ydn en hp owns rows ->List.In target rows -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->owns ts 72 ->(exists b n,owns b n/\YD b n cell) -> (forall off tab,List.In(off,tab)pins ->off+8<=72/\tab<>Yo target/\ exists peer,List.In peer rows/\Yo peer=tab) ->Ye7e en ts cell pins(Yo target).
Proof.
intros Hp Fit(Ready&Apart)Member Bounds Tx(base&bytes&Prior&InCell)Pins.
destruct(Ready target Member)as(Live&Frame);exists hp,target;split;[reflexivity|split;[exact Hp|split;[exact Fit|split;[exact Live|]]]].
intros addr[->|[->|(off&tab&Pin& [->| ->])]].
- exists base,bytes;destruct(Bounds _ _ Prior)as(L&Size&Top);split;[exact L|split;[exact Size|split;[exact Top|split;[apply(proj1(YfV _ _)Frame);exact Prior|exact InCell]]]].
- destruct(Bounds _ _ Tx)as(L&Size&Top);exact(Ydg3 hp target owns ts 72 16 Frame Tx L Size Top ltac:(lia)).
- destruct(Bounds _ _ Tx)as(L&Size&Top);destruct(Pins _ _ Pin)as(Slot&_);exact(Ydg3 hp target owns ts 72 off Frame Tx L Size Top Slot).
- destruct(Pins _ _ Pin)as(_&Ne&peer&In& <-).
pose proof(proj1(Ready peer In))as(L&Width&Wide&Content).
assert(Head:YV peer(Yo peer)88)by(left;auto).
destruct(YcE en hp _ _ _ _ Content L Wide _ _ Head)as(Base&Size&Top).
exact(Ydg3 hp target(YV peer)(Yo peer)88 24(Apart target peer Member In ltac:(congruence))Head Base Size Top ltac:(lia)).
Qed.
End QatJ.
Module QWh.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ Qkb.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qu5.
Import words.
Import asm.
Import Qok.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QatH Qkl Qab QbX.
Import list.
Import QVb Qef QV6 Qat QZ QUI QED QaQ QM4 QUC QatI Qa9 QatJ Qbi Qa0 QaT Qbm.
Definition Ye7h {F}(en:state 64 F)base off:word 64:=match Yl en base off with Word ptr=>ptr end.
Lemma Ye7i {F}(en:state 64 F)base specs items:List.Forall2(YaU en base)specs items ->map(Ye7h en base)(map record_offset specs)=map Yo items.
Proof.
intros Rows;induction Rows as[|spec item rest more((Dom&Slot) &Width&Stride)Bind IH];[reflexivity|].
cbn[map];unfold Ye7h at 1;rewrite Slot,IH;reflexivity.
Qed.
Lemma Ye7j {A B:Type}(f:A->B)xs x y:List.NoDup(map f xs) ->List.In x xs ->List.In y xs ->f x=f y ->x=y.
Proof.
induction xs as[|h tl IH];cbn;[tauto|].
intros ND X Y E;inversion ND as[|? ? Fresh Rest];subst.
destruct X as[<-|X],Y as[<-|Y];auto.
- exfalso;apply Fresh;rewrite E;apply in_map;exact Y.
- exfalso;apply Fresh;rewrite<-E;apply in_map;exact X.
Qed.
Definition Ye7k(pins:list(N*word 64)):=forall off tab,List.In(off,tab)pins ->List.In off[24;32;48].
Lemma Ye7l pins:map fst pins=[24;32;48] ->Ye7k pins.
Proof.
intros Offsets off tab Present;rewrite<-Offsets;exact(in_map fst pins(off,tab)Present).
Qed.
Lemma Ye7m pins:Ye7k pins ->Y57 pins.
Proof.
intros Peers off tab Present.
destruct(Peers off tab Present)as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.
Lemma Ye7n {F}(en:state 64 F)tx pins fresh:List.Forall2(YaU en tx)tx_rows fresh ->List.NoDup(map Yo fresh) ->Ye7k pins -> (forall off tab,List.In(off,tab)pins ->Yl en tx off=Word tab) ->forall off tab,List.In(off,tab)pins ->off+8<=72/\tab<>Ye7h en tx 40/\exists peer,List.In peer fresh/\Yo peer=tab.
Proof.
intros Bind ND Offsets Slots off tab In.
pose proof(Ye7i en tx _ _ Bind)as Rows.
pose proof(Offsets off tab In)as O.
assert(Here:List.In off(map record_offset tx_rows))by(destruct O as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Val:Ye7h en tx off=tab)by(unfold Ye7h;now rewrite(Slots _ _ In)).
split;[destruct O as[<-|[<-|[<-|[]]]];lia|split].
- intros Same;rewrite<-Rows in ND.
assert(E:off=40)by(apply(Ye7j(Ye7h en tx) (map record_offset tx_rows)off 40 ND Here ltac:(vm_compute;tauto));congruence).
destruct O as[<-|[<-|[<-|[]]]];discriminate E.
- assert(Mem:List.In tab(map Yo fresh))by(rewrite<-Rows,<-Val;apply in_map;exact Here).
apply in_map_iff in Mem as(peer&Eq&Peer);exists peer;auto.
Qed.
End QWh.
Module QatK.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ Qkb.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qu5.
Import words.
Import asm.
Import Qok.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QatH Qkl Qab QbX.
Import list.
Import QVb Qef QV6 Qat Qae QaJ QZ Qad QUI QED QaQ QM4 QatI Qa9 Qau QatJ Qbi Qa0 QaT Qbm QWh QeO.
Lemma Ye7o {A:Type}(xs ys:list A):List.NoDup(xs++ys) ->List.NoDup ys/\(forall x,List.In x xs -> ~List.In x ys).
Proof.
induction xs as[|h tl IH];cbn;intros ND;[split;[exact ND|tauto]|].
inversion ND as[|? ? None Rest];subst;destruct(IH Rest)as(End&Disjoint).
split;[exact End|intros x[<-|In]Right;[apply None;apply in_or_app;auto|exact(Disjoint x In Right)]].
Qed.
Lemma Ye7p {F}(en:state 64 F)hp owns old fresh tx cell pins tab:Yn en hp ->w2n hp<=w2n Yy ->Ydn en hp owns(old++fresh) ->List.NoDup(map Yo(old++fresh)) ->List.Forall2(YaU en tx)tx_rows fresh -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->owns tx 72 ->(exists b n,owns b n/\YD b n cell) ->Ye7k pins ->(forall off p,List.In(off,p)pins ->Yl en tx off=Word p) -> (List.In tab(map Yo old) \/tab=Ye7h en tx 40) ->Ye7e en tx cell pins tab.
Proof.
intros Hp Fit G ND Rows Bounds Tx Prior Offsets Slots Dest.
rewrite map_app in ND;destruct(Ye7o _ _ ND)as(Fresh&Cross).
pose proof(Ye7n en tx pins fresh Rows Fresh Offsets Slots)as P.
assert(Bind:tab=Ye7h en tx 40 ->List.In tab(map Yo fresh)).
{ intros ->;rewrite<-(Ye7i en tx _ _ Rows);apply in_map;vm_compute;tauto. }
assert(Any:List.In tab(map Yo(old++fresh))).
{ rewrite map_app;apply in_or_app;destruct Dest as[D|D];[left;exact D|right;exact(Bind D)]. }
apply in_map_iff in Any as(target&E&Mem);rewrite<-E.
refine(Ye7g en hp owns _ target tx cell pins Hp Fit G Mem Bounds Tx Prior _).
intros off p Pin;destruct(P off p Pin)as(Size&Ne&peer&In&Ptr).
split;[exact Size|split;[|exists peer;split;[apply in_or_app;auto|exact Ptr]]].
intros Same;destruct Dest as[OldPtr|Code];[|congruence].
apply(Cross tab OldPtr);rewrite<-E,<-Same,<-Ptr;apply in_map;exact In.
Qed.
End QatK.
Module QatL.
Import Qas.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ Qkb.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qu5.
Import words.
Import asm.
Import Qok.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QatH Qkl Qab QbX.
Import list.
Import QVb Qef QV6 Qat Qae QaJ QZ Qad QUI QED QaQ QM4 QatI Qa9 Qau QatJ Qbi Qa0 QaT Qbm QWh Qcx Qc2 QbO QeO QatK.
Definition Ye7q {F}(en:state 64 F)bs tx cell:=exists hp owns old fresh,Yn en hp/\w2n hp<=w2n Yy/\Ydn en hp owns(old++fresh) /\ List.NoDup(map Yo(old++fresh)) /\List.Forall2(YaU en bs)(block_rows++[YaL])old/\ List.Forall2(YaU en tx)tx_rows fresh/\(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ owns bs 80/\owns tx 72/\(exists b n,owns b n/\YD b n cell).
Theorem Ye7r {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell:Ya6 en bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->Ye7q en bs tx cell.
Proof.
intros(hp&old&fresh&H&_&Hi&Order&_&_&_&B&T&Unique&Gr&Bounds)Low High.
exists hp, (YdP(YbE bs pl rows n log bo arr builder tx)tx),old,fresh.
split;[exact H|split;[exact Hi|split;[apply Y8M;exact Gr|split;[exact Unique|split;[exact B|split;[exact T|split;[exact Bounds|split;[|split]]]]]]]].
- left;left;auto.
- right;auto.
- exists(n2w 88),(w2n bs+80-88);split;[left;unfold YbE;right;right;right;right;right;auto|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Ye7s {F}(en:state 64 F)bs tx cell pins tab:Ye7q en bs tx cell ->Ye7k pins -> (forall off p,List.In(off,p)pins ->Yl en tx off=Word p) -> ((exists off,List.In off(map record_offset block_rows) /\Yl en bs off=Word tab) \/Yl en tx 40=Word tab) ->Ye7e en tx cell pins tab.
Proof.
intros(hp&owns&old&fresh&H&Fit&Group&ND&B&T&Bounds&Bs&Tx&Cell)Offsets Slots D.
apply(Ye7p en hp owns old fresh tx cell pins tab H Fit Group ND T Bounds Tx Cell Offsets Slots).
destruct D as[(off&In&Field)|Field].
- left;rewrite<-(Ye7i en bs _ _ B).
assert(Ptr:Ye7h en bs off=tab)by(unfold Ye7h;now rewrite Field).
rewrite<-Ptr;apply in_map;rewrite map_app;apply in_or_app;auto.
- right;unfold Ye7h;now rewrite Field.
Qed.
End QatL.
Module QatM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeO QU QQ QaT Qat QZ Qab Qa0 Qa9 QbE QWh Qcx Qaz QatL QM4 QatI.
Open Scope N_scope.
Lemma Ye7t {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->Ye7k pins -> (forall off tab,List.In(off,tab)pins ->Yl s tx off=Word tab) ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->forall a,YFf tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Low High Offsets Bind addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Slots:forall off tab,List.In(off,tab)pins ->Yl en tx off=Word tab).
{ intros off tab In;change(Yl(Yj en)tx off=Word tab);rewrite Entry;exact(Bind off tab In). }
pose proof(Ye7r en bs pl rows n bo arr tx log builder cell Ge Low High)as Group.
pose proof(Ye7s en bs tx cell pins(Yo item)Group Offsets Slots(or_intror Se))as Layout.
intros a Read;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Ye7f en fin tx cell pins _ addr(n2w 1)rv Me Layout T K V Body a Read).
Qed.
End QatM.
Module QatN.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QED QiN Qcx QbE Qa0 Qae Qaa QbO Qc2 QZ.
Open Scope N_scope.
Import QbV QaT Qat QaQ Qa9 QbE.
Import lemmas.
Lemma Ye7u {F}(en:state 64 F)bs pl rows n bo arr tx log builder(scratch:word 64)off tab hp:let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 en bs pl rows n bo arr tx log builder ->Yn en hp -> (exists b len,owns b len/\w2n b<=w2n scratch/\w2n scratch+64<=w2n b+len) ->w2n scratch+64<=w2n tx ->List.In off(map record_offset tx_rows) ->off+8<=72 ->Yl en tx off=Word tab ->forall a,a=(tx+n2w off)%w \/a=(tab+n2w 24)%w ->w2n a+8<=w2n hp/\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns(h&old&fresh&H&A&Hi&BsFit&TxFit&Bs&Ts&B&T&Unique&Gr&Bounds)Ptr0(b&len&Buf&Lo&E)High Row Off Slot a Sel.
unfold Yn in H;rewrite Ptr0 in H;injection H as<-;destruct Sel as[->| ->].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply in_map_iff in Row as(spec& <- &In).
destruct(Ybv en tx _ _ spec T In)as(pre&peer&post&Eq& (_&Field) &Size&Stride).
rewrite Slot in Field;injection Field as Ptr.
assert(Member:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer Member)as(Ready&Apart).
assert(Head:YV peer(Yo peer)88)by(left;auto).
destruct(Ydw en hp peer _ _ Ready Head)as(Start&End).
destruct(Apart b len _ _ Buf Head)as[Left|Right].
all:rewrite<-Ptr in*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QatN.
Module QatO.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QED QiN Qcx Qae Qaa QbO Qc2 QZ QUC.
Open Scope N_scope.
Import QaT Qat QaQ Qa9.
Import lemmas.
Import QM4 QatN.
Lemma Ye7v {F}(en:state 64 F)bs pl rows n bo arr tx log builder(scratch:word 64)hp cell pins:let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 en bs pl rows n bo arr tx log builder ->Yn en hp -> (exists b len,owns b len/\w2n b<=w2n scratch/\w2n scratch+64<=w2n b+len) ->w2n scratch+64<=w2n tx ->w2n cell+8<=w2n scratch ->Y57 pins -> (forall off tab,List.In(off,tab)pins ->Yl en tx off=Word tab) ->forall a,YFf tx cell pins a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns Gr H Buf Below Old Offsets Slots a[->|[->|(off&tab&Pin&Sel)]].
- destruct Buf as(b&len&O&L&R);destruct Gr as(h&_&_&P&_&_&_&E&_).
unfold Yn in P;rewrite H in P;injection P as<-;lia.
- destruct Gr as(h&_&_&P&_&_&_&E&_);unfold Yn in P;rewrite H in P;injection P as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Offsets off tab Pin)as Row.
exact(Ye7u en bs pl rows n bo arr tx log builder scratch off tab hp Gr H Buf Below Row(Ye4s off Row) (Slots off tab Pin)a Sel).
Qed.
End QatO.
Module QatP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QED QiN Qcx QZ.
Open Scope N_scope.
Import QaT Qat QaQ Qa9.
Import lemmas.
Import QM4 QUC QatO Qio Qaz.
Lemma Ye7w {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:let buf:=YE bs in Ya6 en bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->Y57 pins -> (forall off p,List.In(off,p)pins ->Yl en tx off=Word p) ->forall a,YFf tx cell pins a ->w2n a+8<=w2n buf \/w2n buf+52<=w2n a.
Proof.
intros buf Gr Low High Before Offsets Slots a Pin;pose proof Gr as(hp&old&fresh&Ptr&Rest).
destruct(Ye7v en bs pl rows n bo arr tx log builder buf hp cell pins Gr Ptr(ex_intro _ buf(ex_intro _ 64(conj(active_key_region bs pl rows n bo arr tx log builder)(conj(N.le_refl _)(N.le_refl _)))))High ltac:(lia)Offsets Slots a Pin)as(_&Away);lia.
Qed.
End QatP.
Module QatQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QeO QaB QU QZ QQ Qcx QD1 Qio Qaz QM4 QWh QatM QatP Qbf Q7M Qac Qaj QQJ Qax QbX QcZ Qak Qac6 Qeu Qbg.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Ye7x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->88<=w2n cell ->w2n cell+8<=w2n bs ->Ye7k pins -> (forall off tab,List.In(off,tab)pins ->Yl s tx off=Word tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,YFf tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Lc Hc Offsets Slots Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- intros a _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y9m entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
assert(BeforeWords:forall a,YFf tx cell pins a ->memory z a=memory s a).
{ intros a Pin;rewrite<-(f_equal fst Before:memory en=memory s);apply Around.
exact(Ye7w s bs pl rows n bo arr tx log builder cell pins G Lo Floor Hc(Ye7m pins Offsets)Slots a Pin). }
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
assert(SlotsU:forall off tab,List.In(off,tab)pins ->Yl u tx off=Word tab).
{ intros off tab I;unfold Yl;change(memory z(tx+n2w off)%w=Word tab);rewrite BeforeWords;[exact(Slots off tab I)|right;right;exists off,tab;auto]. }
pose proof(Ye7t u mid bs pl rows n bo arr tx log builder cell pins Mu Gz0 Lc Hc Offsets SlotsU ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as W.
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
intros a Pin;rewrite(f_equal fst All:memory t=memory mid),(W a Pin);exact(BeforeWords a Pin).
Qed.
Theorem Ye7y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->88<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] -> (forall off tab,List.In(off,tab)pins ->Yl s tx off=Word tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,YFf tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Key Lo High C Before Offsets Slots Run.
exact(Ye7x s t bs pl rows n bo arr tx log builder cell pins ret M G Key Lo High C Before(Ye7l pins Offsets)Slots Run).
Qed.
End QatQ.
Module QatR.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaQ Qu5 Qap.
Import Qef.
Local Opaque evaluate Yi.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation YcTh:= (Yh guestFn_update_builder_from_tx).
Import Qki QED QeN QGx QM4.
Definition Ye7z(ts cell:word 64)(pins:list(N*word 64)) (old:YxU):heap_assertion.
Proof.
refine {|cells:=YFf ts cell pins;holds:=fun m=>forall a,YFf ts cell pins a ->m a=old a|}.
intros m m' Same H a P;exact(eq_trans(Same a P)(H a P)).
Defined.
Open Scope N_scope.
End QatR.
Module QatS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qbg.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QaBC Qa7 QJ Qab QaBh Qiy QaL QaMi QaQ QlV Qfg QZ.
Import alignment byte.
Definition Ye80(tab keys stride nodes leaf key:word 64)(a:word 64):Prop:= (exists i,In i[0;8;32;40;56] /\a=(tab+n2w i)%w) \/a=Yb6 nodes leaf(n2w 24) \/exists i,i<20/\(a=byte_align(YcNW keys stride leaf+n2w i)%w \/a=byte_align(key+n2w i)%w).
Definition Ye81 {F}(s:state 64 F)tab keys stride nodes leaf key:=Yan s tab 0(n2w 20) /\Yan s tab 8 stride/\Yan s tab 32 keys/\ Yan s tab 40 nodes/\Yan s tab 56 leaf/\YkV s nodes leaf 24(n2w 160) /\ leaf<>n2w 0/\~YbZM s(YcNW keys stride leaf)key 20.
Lemma Ye82 {F}(s:state 64 F)tab keys stride nodes leaf key accept:Ye81 s tab keys stride nodes leaf key ->accept nodes leaf ->YcNX s tab key accept.
Proof.
intros(Size&Stride&Keys&Ns&Root&Tag&NZ&Same)Allowed.
exists keys,stride,nodes,leaf,(fun i=>i=leaf),(fun _:word 64=>n2w 160).
split;[exact Size|split;[exact Stride|split;[exact Keys|split;[exact Ns|split;[exact Root|split]]]]].
- intros i ->;split;[exact Tag|split;[lia|contradiction]].
- split;[reflexivity|intros i ->_;auto].
Qed.
Lemma Ye83 {F}(s t:state 64 F)tab keys stride nodes leaf key:memaddrs t=memaddrs s ->be t=be s -> (forall a,Ye80 tab keys stride nodes leaf key a ->memory t a=memory s a) ->Ye81 s tab keys stride nodes leaf key ->Ye81 t tab keys stride nodes leaf key.
Proof.
intros Dom Endian Keep(Size&Stride&Keys&Ns&Root& [Tag InDom] &NZ&Equal).
assert(Header:forall i v,In i[0;8;32;40;56] ->Yan s tab i v ->Yan t tab i v).
{ intros i v Listed[D W];split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact W|left;exists i;auto]]. }
unfold Ye81;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split]]]]].
- split;[unfold YfZ;rewrite Keep;[exact Tag|right;left;reflexivity]|rewrite Dom;exact InDom].
- split;[exact NZ|];intros(i&x&y&Bound&X&Y&D);apply Equal;exists i,x,y;split;[exact Bound|].
unfold Yio,mem_load_byte in*;rewrite Dom,Endian,Keep in X by(right;right;exists i;auto).
rewrite Dom,Endian,Keep in Y by(right;right;exists i;auto);auto.
Qed.
Definition Ye84(read:footprint)(old:YxU):heap_assertion.
Proof.
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End QatS.
Module QatT.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QQ Qad Qae Qax Qbg Qfv QJ Qaf QarM Qef.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QasY QzS.
Theorem Ye85 {F}(storage:bool)root(start s t:state 64 F)a buf hp rv:mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->Yn s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yy -> (forall(vs:list(panSem.v 64))body ls rt en u val,lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->reached root start(YhT storage)s ->Ya s(strlit "kb")buf ->evaluate(YhT storage,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Buffer Away H Old High Setter At K Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&ptr&mid&last&Args&Look&Enter&Get&Post&Tail&End&_).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yd8 _ mid(n2w(Ye0i storage))ptr(YN _ _(proj1 M)_ _ Enter)eq_refl Get)as(base&Ptr&Grow&Hi& -> &Mem&G).
change(Yn s base)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Grow High);assert(Fit:w2n hp+Ye0i storage<=dimword 64)by(destruct storage;cbn[Ye0i]in*;change(w2n(n2w 32:word 64))with 32 in* ||change(w2n(n2w 80:word 64))with 80 in*;pose proof(w2n_lt Yy);lia).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a).
transitivity(memory mid a);[|rewrite Mem;reflexivity].
refine(Ye5Z storage root start a buf hp M Buffer Away Old Fit Setter _ _ rv Post _(YaS _ _ _)Tail).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
End QatT.
Module QQ8.
Import Base.
Import words.
Import lemmas.
Import QbO.
Open Scope N_scope.
Import Qas.
Definition Ye86 bs pl rows n log bo arr region tx:=YbE bs pl rows n log bo arr(builder_base region)(YqB region tx).
Lemma active_key_region bs pl rows n log bo arr region tx buf:Ycy3 region buf ->w2n buf+64<=w2n tx ->exists b len,Ye86 bs pl rows n log bo arr region tx b len/\w2n b<=w2n buf/\w2n buf+64<=w2n b+len.
Proof.
intros Bind End;destruct(Ycy4 region tx buf Bind End)as(L&H).
exists(builder_base region),(w2n(YqB region tx)-w2n(builder_base region));split;[|lia].
unfold Ye86,YbE;tauto.
Qed.
End QQ8.
Module QWr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDG Qat QbV Qa9 Qau Qae Qc2 QbO Qa0 Qbi Qdq QaT Qbm Qcx QQ QG QJ Qab Qac QU Qad QT Qag QpZ QQ8 QUC.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ Qag Qex QhB Qaq Qci Qcw QG Qan QvW Qy0 QatT QzS Qb5 QatO QUC QCK QaJ.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Definition Ye87 {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall en tab,reached YhH s setter en ->FLOOKUP(globals en)(Yag false)=Some(ValWord tab) ->exists h r,Yn en h/\w2n h<=w2n Yy/\Yo r=tab/\Ybl en h r/\ forall a,(active_record_cells bs tx(old++fresh)a \/YFf tx cell pins a) ->Ydg2 h r a.
Theorem Ye88 {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder buf cell pins rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YhH s ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->Ycy3 builder buf ->w2n buf+64<=w2n tx ->Ya s(strlit "kb")buf ->Y57 pins ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->Ye87 s bs pl rows n bo arr tx log builder cell pins ->evaluate(YhH,s)=(Some(panSem.Return rv),t) ->Ya6 t bs pl rows n bo arr tx log builder/\forall a,YFf tx cell pins a ->memory t a=memory s a.
Proof.
intros M Base At Floor Prior Low Lo Hi K Off Group Pins Sites Run.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as C.
pose proof Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&_).
destruct(Yie YhH s t(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(stop&Ptr&Grow).
assert(Range:YgZ s).
{ exists hp;split;[exact H|unfold Yt2;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max A)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(YhH,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
rewrite Ptr in P;injection P as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:YdP(YbE bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
assert(Keep:forall xs ys,List.Forall2(YaU s bs)(block_rows++[YaL])xs ->List.Forall2(YaU s tx)tx_rows ys ->Yeq s hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(xs++ys) ->forall a,(active_record_cells bs tx(xs++ys)a \/YFf tx cell pins a) ->memory t a=memory s a).
{ intros xs ys X Y All a Owned.
assert(Geo:w2n a+8<=w2n hp/\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a)).
{ destruct Owned as[[Bound|[Bound|(r&b&len&R&Seg&Cell)]]|Pin].
- unfold YD in Bound;lia.
- unfold YD in Bound;lia.
- destruct(proj1 All r R)as(Ready&Apart);pose proof(Ydw s hp r b len Ready Seg)as Span.
pose proof(Apart _ _ _ _ Region Seg)as Away;unfold YU in Away;unfold YD in Cell;lia.
- refine(Ye7v s bs pl rows n bo arr tx log builder buf hp cell pins Group H _ Hi ltac:(lia)Off(fun off tab I=>proj2(proj1(Pins off tab I)))a Pin).
exists base0,size0;split;[exact Region|lia]. }
refine(Ye85 false YhH s s t a buf hp rv Ms ltac:(pose proof(w2n_lt tx);lia) (proj2 Geo)H(proj1 Geo)Max _(reached_root _ _)K Run).
intros vs cmd ls rt en fin val Look Site Do;lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye0n false s en C Site)as(tab&key&value&Name&Tab&Key&Val).
destruct(Sites hp xs ys H X Y All en tab Site Name)as(top&r&Hp&Lim& <- &Ready&Sep).
exact(YJv en fin top r key value val a Ready Hp Lim(path_mapped _ _ _ _ Ms Site)Tab Key Val Do(Sep a Owned)). }
split.
- refine(Ye4b s t bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+exact(Yao _ _(proj1 block_pointer_after_init)(YhH,s)C eq_refl _ _ Run).
+exact(Yao _ _(proj1 message_transaction_pointer)(YhH,s)C eq_refl _ _ Run).
+intros xs ys X Y All a Owned;exact(Keep xs ys X Y All a(or_introl Owned)).
- intros a Owned;exact(Keep old fresh B T Gr a(or_intror Owned)).
Qed.
End QWr.
Module QatU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qc2 QbO Qa0 Qbi Qdq QaT Qbm Qcx QJ Qab QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ QzS Qb5 QUC QaJ.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qnr QWr Qn1 QdC.
Definition Ye89 {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall en tab h,reached YhH s setter en ->FLOOKUP(globals en)(Yag false)=Some(ValWord tab) ->Yn en h ->exists r,Yo r=tab/\Ybl en h r/\Yau(YPu bs tx(old++fresh))r.
Theorem Ye8A {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:code s=Yi ->88<=w2n cell ->w2n cell+8<=w2n bs ->Y57 pins ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->Ye89 s bs pl rows n bo arr tx log builder ->Ye87 s bs pl rows n bo arr tx log builder cell pins.
Proof.
intros C Low Before Off G Pin Dest hp old fresh H Bl Tx Gr en tab At Name.
destruct G as(h&xs&ys&P&Al&Max&BFit&TFit&_).
unfold Yn in P;rewrite H in P;injection P as<-.
destruct(Yqf YbkB YhH s en setter(w2n hp)setter_floor_checked C ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))At eq_refl)as(next&Heap&Grow&Limit).
destruct(Dest hp old fresh H Bl Tx Gr en tab next At Name Heap)as(r&Key&Ready&Apart).
exists next,r;split;[exact Heap|split;[exact Limit|split;[exact Key|split;[exact Ready|]]]].
exact(Ye4w s bs tx cell pins old fresh hp _ next r Low Before BFit TFit Off Pin Tx Gr Grow Apart).
Qed.
End QatU.
Module QatV.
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
Import QN QT QU Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QQ QJ Qaf Q3o QaN QarL QarM Qef.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QasY QzS Qb5 Qkl Qav Qbs Qaf.
Definition Ye8B(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>YJi f|_=>false end.
Example fill_routines_no_setter:forallb(YaD Ye8B YQr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section BeforeSet.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64).
Hypothesis M:mapped start.
Definition Ye8C p:=forall(s en:state 64 F)site,reached root start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "rec")rec ->reached p s site en ->Ye8B site=true ->memory en a=memory s a.
Lemma Ye8D p q:excludes_site Ye8B YQr p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->Ye0W root start a buf rec p ->Ye8C q ->Ye8C(Seq p q).
Proof.
intros No K R P Q s en site Visit KB Rec At Mark.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(sub&mid&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ fill_routines_no_setter _ _ _ _(YN _ _(proj1 M)_ _ Visit)No Tail)as Bad;congruence.
- lazymatch goal with Run:evaluate(p,s)=(None,_)|-_=>rewrite<- (P _ _(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))KB Rec Run);apply(Q mid en site(reached_child _ _ _ _ _ _ Visit Edge));[unfold Ya;rewrite(Ybg _ _ K _ _ _ Run Logic.I);exact KB|unfold Ya;rewrite(Ybg _ _ R _ _ _ Run Logic.I);exact Rec|exact Tail|exact Mark]end.
Qed.
Lemma Ye8E args e:Ye8C(Seq(Call(Some(None,None))(strlit "htab_set")args)(panLang.Return e)).
Proof.
intros s en site Visit KB Rec At Mark;pose proof(YN _ _(proj1 M)_ _ Visit)as C.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(sub&mid&Edge&Tail)];[discriminate Mark|];inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(_& <-)|(body&u&E&Next)];[reflexivity|];inversion E;subst.
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(YaR _ _ fill_routines_no_setter _ _ _ _(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)E))No Next)as Bad;congruence.
- destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(p&u&E&_)];[discriminate Mark|inversion E].
Qed.
End BeforeSet.
Theorem Ye8F {F} storage root(start:state 64 F)a buf rec:mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->w2n a+8<=w2n rec ->w2n rec+Ye0i storage<=dimword 64 ->Ye8C root start a buf rec(Ye0h storage).
Proof.
intros M Fit Away Old Room;destruct storage;cbn[Ye0i]in Room;cbn[Ye0h Ye0g Yh guestFn_idx_start_account guestFn_idx_start_storage body].
all:repeat first[apply Ye8E;exact M|apply Ye8D;[exact M|reflexivity|reflexivity|reflexivity| |]|apply Ye0b;[reflexivity|reflexivity| |]|apply Ye0c|solve[apply(Ye5Y root start a buf rec _ M Fit Away);unfold YvZ;auto 6]|solve[eapply(Ye0X root start a buf rec _ M Old Room 0);lia]|solve[eapply(Ye0X root start a buf rec _ M Old Room 8);lia]|solve[eapply(Ye0X root start a buf rec _ M Old Room 16);lia]].
all:intros st t At K R Run.
all:first[exact(Ye0V st t rec a(YN _ _(proj1 M)_ _ At)R Room Old Run)|eapply(Ye0T st t rec _ a(YN _ _(proj1 M)_ _ At)R Room Old);exact Run].
Qed.
End QatV.
Module QatW.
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
Import QN QT QU Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QQ Qad Qae Qax Qbg QJ Qaf QarM Qef.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QzS Qkl Qav Qbs QatV Qaq QcT Qaf.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Theorem Ye8G {F}storage(s en:state 64 F)hp buf:let allocation:=YhT storage in mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->reached allocation s setter en ->forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof.
intros allocation M Hp Max KB Fit At a Old Away;pose proof(proj1 M)as C.
destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygm YGh(fun _=>false)YJi Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate|].
assert(Mark:Ye8B site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];exact Name).
change(memory caller a=memory s a).
destruct(Ya3 _ _ _ _ Site)as[(<- & <-)|(sub&y&E&Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)E)as Visit.
change(child_run(DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(Ye0i storage))](Ye0h storage))s sub y)in E;inversion E;subst.
- lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(YaR _ _ fill_routines_no_setter _ _ _ _(YN _ _ C _ _ Visit)No Next)as Bad;congruence.
- lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as Ebody Els Eshape;rewrite<-Ebody,<-Els in*|discriminate Look].
lazymatch goal with Run:evaluate(?p,?st)=(Some(panSem.Return ?v),?mid)|-_=>destruct(Yd8 st mid(n2w(Ye0i storage))v(eq_trans eq_refl C)eq_refl Run)as(base&Ptr&Grow&Hi& -> &Mem&G)end.
change(Yn s base)in Ptr;unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Grow Max).
assert(Width:w2n(n2w(Ye0i storage):word 64)=Ye0i storage)by(destruct storage;reflexivity).
rewrite Width in Grow.
lazymatch type of Next with reached _ ?st _ _=>transitivity(memory st a);[refine(Ye8F storage allocation s a buf hp M Fit Away Old ltac:(pose proof(w2n_lt Yy);lia)st caller site Visit _(YaS _ _ _)Next Mark);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact KB|change(memory u a=memory s a);rewrite Mem;reflexivity]end.
Qed.
Theorem Ye8H {F}(s en:state 64 F)hp buf:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->reached YhH s setter en ->forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof. exact(Ye8G false s en hp buf). Qed.
End QatW.
Module QatX.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qc2 QbO Qa0 Qbi Qdq QaT Qbm Qcx QQ QJ Qab QU QT Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ Qag Qy0 QzS Qb5 QaJ.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qnr QWr Qn1 QdC QatU QatW Qbh Qpl Qbk Qbb Qau Qag.
Definition Ye8I {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) ->exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) /\Ybl s hp r/\ Yau(YPu bs tx(old++fresh))r/\ Yau(fun b len=>b=buf/\len=64)r.
Example fill_preserves_builder_index:forallb(Qag.entry_ok(Yag false)YQr)(functions guestAst)=true/\ keeps_key(Yag false)YQr YhH=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ye8J {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->Ya6 s bs pl rows n bo arr tx log builder ->Ye8I s bs pl rows n bo arr tx log builder buf ->Ye89 s bs pl rows n bo arr tx log builder.
Proof.
intros M KB Fit G Layout hp old fresh H Bl Tx Gr en tab h At Name Heap.
destruct G as(h0&xs&ys&P&Al&Max&_);unfold Yn in P;rewrite H in P;injection P as<-.
destruct(Layout hp old fresh H Bl Tx Gr)as(r&Global&Ready&Apart&Scratch).
rewrite(proj2(Yaf _ _(proj1 fill_preserves_builder_index)_ _ _ _(proj1 M)(proj2 fill_preserves_builder_index)At)),Global in Name;injection Name as<-.
exists r;split;[reflexivity|split;[|exact Apart]].
destruct(Yqf YbkB YhH s en setter(w2n hp)setter_floor_checked(proj1 M)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))At eq_refl)as(next&P&Grow&Limit).
unfold Yn in P;rewrite Heap in P;injection P as<-.
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ymt s en hp h _ _ _(table_lanes r)_ Content Grow Width eq_refl(YbH _ _ _ _ At)(reached_byte_order _ _ _ _ At)_).
intros b len a Seg Cell;destruct(YcE s hp _ _ _ _ Content Base Wide b len Seg)as(L&Size&End).
pose proof(Scratch buf 64 b len(conj eq_refl eq_refl)Seg)as Away.
apply(Ye8H s en hp buf M H Max KB Fit At a);unfold YD in Cell;unfold YU in Away;lia.
Qed.
End QatX.
Module QI0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qag QbY Qab Qbi Qat QfS Qa0 Qas QbO Qc2 Qa9.
Import alignment.
Import QfS Qeh QcC QatX Qnr Qb5.
Definition YF0 {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows n log bo arr region tx)tx)(old++fresh) ->exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) /\Yaw r=28/\w2n arr+128<=w2n(Yo r) /\ YaB s hp r/\Yau(YPu bs tx(old++fresh))r/\Yau(fun b len=>b=buf/\len=64)r.
Lemma Ye8K {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:YF0 s bs pl rows n bo arr tx log region buf ->Ye8I s bs pl rows n bo arr tx log region buf.
Proof.
intros Active hp old fresh H Bl Tx Gr;destruct(Active hp old fresh H Bl Tx Gr)as(r&Name&Width&Order&Ready&Apart&Scratch).
exists r;exact(conj Name(conj(YaQ s hp r Ready)(conj Apart Scratch))).
Qed.
Definition Ye8L:=Eval vm_compute in call_closure 5000[] [strlit "state_fresh_tx"].
Definition Ye8M f:=existsb(fun k=>bool_decide(k=f))Ye8L.
Example fresh_keeps_index_global:forallb(Qag.entry_ok(Yag false)Ye8M)(functions guestAst)=true/\ keeps_key(Yag false)Ye8M Qc4.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End QI0.
Module QatY.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaB QaQ QJ Qbj Qab.
Import alignment.
Import Parameters.
Import Qha QaT QWV.
Import Qvg Qau QCz QcH Qde QgU.
Theorem Ye8N {F}(s t:state 64 F)ad heap tab key ret(owns:state 64 F->word 64->Prop)segments:mapped s ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->Ya s(strlit "ad")ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->Ya s(strlit "addr")key ->Yo6 s heap tab 20 24 segments(fun u=>owns(Yj u)) ->Ye3k s segments(fun u=>owns(Yj u))ad -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->evaluate(YZ0,s)=(Some(panSem.Return ret),t) ->ret=ValWord ad/\exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\ Yo6 t stop tab 20 24 segments(fun u=>owns(Yj u)) /\YmE t tab(owns(Yj t)) /\owns(Yj t)ad/\Ye3j s t segments.
Proof.
intros M H Al High Base Ad Tab Key Table New Bounds Query Fit Run.
destruct(YaG(Call(Some(None,None))_ _)_ _ _ _ eq_refl Run)as(mid&Call&Back).
destruct(Ydh s mid None _ _ Call)as(b&ls&sh&v&z&Entry&E&Frame&Loc).
destruct Entry as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tab,Key,Ad in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?en)=_=>set(entry:=en)in*end.
rewrite evaluate_eqn in Back;cbn[evaluate_body eval]in Back;rewrite Loc in Back;change(FLOOKUP(YFM s None(v)) (strlit "ad"))with(FLOOKUP(locals s)(strlit "ad"))in Back;rewrite Ad in Back;injection Back as<- <-.
destruct(Ye3l entry z tab heap key ad v 20 24 3 segments(fun u=>owns(Yj u))Table New Bounds Query Fit H Al High Base(or_introl(or_introl eq_refl))eq_refl M eq_refl eq_refl eq_refl E)as(stop&Ptr&Align&Space&Index&Rows).
assert(Kept:Ye3j entry z segments).
{ destruct Table as[Empty|(Live&_)].
- exact(proj2(proj2(Ybmh entry z tab heap 20 24 segments key ad v Empty Bounds H High M eq_refl eq_refl eq_refl E))).
- exact(proj2(Ybmc entry z tab heap key ad v 20 24 3 segments Live Bounds Query Fit H Al High Base(or_introl(or_introl eq_refl))eq_refl M eq_refl eq_refl eq_refl E)). }
split;[reflexivity|exists stop;split;[change(Yn(Yj mid)stop);rewrite Frame;exact Ptr|split;[exact Align|split;[exact Space|]]]].
change(Yo6(Yj mid)stop tab 20 24 segments(fun u=>owns(Yj u)) /\YmE(Yj mid)tab(owns(Yj mid)) /\owns(Yj mid)ad/\Ye3j s(Yj mid)segments);rewrite Frame;exact(conj Index(conj Rows(conj(New z Kept)Kept))).
Qed.
End QatY.
Module QatZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav QG Qlc Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav Qae.
Import alignment.
Import QxW.
Import panLang.
Import QWV.
Definition Ye8O(p:prog 64):=match p with|Seq(Call _ f[Var Global tab;Var Local addr;Var Local ad])(panLang.Return(Var Local x))=>bool_decide(f=strlit "htab_set" /\tab=strlit "bal_accounts" /\addr=strlit "addr" /\ad=strlit "ad" /\x=strlit "ad") |_=>false end.
Example account_publish_observer:forallb(YaD Ye8O writer_family)(functions guestAst)=true/\ forallb(YaD Ye8O Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ye8P {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YZ0 s ->Yn s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YCP Ye8O(proj1 account_publish_observer)(proj2 account_publish_observer)eq_refl eq_refl eq_refl start s YZ0 M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End QatZ.
Module Qata.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ QWq.
Import list.
Import Qbg.
Local Opaque guestAst.
Import Qfv.
Theorem Ye8Q {F}(s t:state 64 F)ad accounts key rv:mapped s ->Yn s ad ->sourceBase<=w2n ad ->w2n ad<=w2n Yy ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->evaluate(YDp,s)=(Some(panSem.Return rv),t) ->exists entry fin tab1,reached YDp s Y9X entry/\evaluate(Y9X,entry)=(Some(panSem.Return rv),fin) /\ Yj t=Yj fin/\mapped entry/\Yn entry tab1/\sourceBase<=w2n tab1<=w2n Yy/\aligned 3 tab1/\ Ya entry(strlit "ad")ad/\w2n ad+40<=w2n tab1/\FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts) /\ Ya entry(strlit "addr")key/\memory entry=memory s/\memaddrs entry=memaddrs s/\be entry=be s.
Proof.
intros M H Low High Table Key Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root YDp s)Run)as(vs&b&ls&rt&val&z&u&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 40)val(proj1 M)eq_refl Call)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
set(tab1:=Yac ad(n2w 40)).
specialize(Grow High);change(w2n ad+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YI _ _ _ _ Call M).
assert(He:Yn entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord accounts));rewrite G,FLOOKUP_UPDATE;exact Table).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Endian&_).
exists entry,u,tab1;split;[exact At|split;[exact Tail|split;[exact Exit|split;[exact Me|split;[exact He|]]]]].
split;[split;[lia|exact Limit]|split;[apply aligned_align|split;[exact(YaS _ _ _)|split;[exact Grow|split;[exact Te|]]]]].
split;[unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact(conj Mem(conj Dom Endian))].
Qed.
End Qata.
Module Qatb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import QaN.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import panLang.
Import QWV QatZ Qbs QaN QWq Ql1.
Definition Ye8R:=Eval vm_compute in grow_preparation 12[strlit "htab_new";strlit "lst_new";strlit "htab_set"].
Definition Ye8S f:=existsb(fun k=>bool_decide(f=k))Ye8R.
Example no_nested_account_publish:forallb(YaD Ye8O Ye8S)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ye8T(p:prog 64):=forall F(s t:state 64 F),code s=Yi ->reached p s YZ0 t ->FLOOKUP(locals t)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Lemma Ye8U p:excludes_site Ye8O Ye8S p=true ->Ye8T p.
Proof.
intros Ex F s t C At;discriminate(YaR Ye8O Ye8S no_nested_account_publish _ _ _ _ C Ex At).
Qed.
Lemma Ye8V a p:excludes_site Ye8O Ye8S a=true ->framed(strlit "addr")a=true ->Ye8T p ->Ye8T(Seq a p).
Proof.
intros Ex Frame Tail F s t C At;destruct(Ya3 _ _ _ _ At)as[(_& ->)|(b&u&Edge&More)];[reflexivity|].
inversion Edge;subst.
- exact(Ye8U _ Ex F _ _ C More).
- match goal with Run:evaluate(_,_)=_|- _=>rewrite(Tail F _ _(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)More);exact(Ybg _ _ Frame _ _ _ Run Logic.I)end.
Qed.
Lemma Ye8W k sh f args p:Ye8S f=true ->k<>strlit "addr" ->Ye8T p ->Ye8T(DecCall k sh f args p).
Proof.
intros Allowed Other Tail F s t C At;destruct(Ya3 _ _ _ _ At)as[(_& ->)|(b&u&Edge&More)];[reflexivity|].
inversion Edge;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI Ye8O Ye8S no_nested_account_publish _ _ _ _ _ _ C Enter Allowed)as Ex;pose proof(YaR Ye8O Ye8S no_nested_account_publish _(set_locals ls(dec_clock s))_ _ C Ex More)as Bad;discriminate Bad end.
- lazymatch type of More with reached _ ?u _ _=>assert(Cu:code u=Yi)by(match goal with Run:evaluate(_,_)=_|- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)end);rewrite(Tail F u t Cu More)end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem Ye8X:Ye8T Y9X.
Proof.
unfold Y9X,YDp,Ye3a;cbn[Yh guestFn_bal_ensure_account body].
repeat first[apply Ye8V;[vm_compute;reflexivity|reflexivity|]|apply Ye8W;[vm_compute;reflexivity|discriminate|]|apply Ye8U;vm_compute;reflexivity].
Qed.
End Qatb.
Module Q5B.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT Qde.
Local Opaque guestAst.
Import Qau QfS.
Definition Y9V(tab last hp base:word 64)len:=88<=w2n base/\24<=len/\w2n base+len<=w2n hp/\ (w2n base+len<=w2n tab \/w2n last<=w2n base).
Theorem Ye8Y {F}(s:state 64 F)tab buf hp:initialized_builder_tables s tab buf builder_rows ->w2n buf<=w2n hp ->exists last,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last) /\w2n tab+88<=w2n last/\w2n last<=w2n buf/\ YBI s hp tab 20 24(Y9V tab last hp).
Proof.
intros(last&Name&Size&Empty&Rest)Fit.
assert(Index:FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last))by(destruct Rest as(b&Index&_);exact Index).
assert(Low:w2n last<=w2n buf)by(destruct Rest as(b&_&S&_&c&_&T&_&U);cbn in U;lia).
exists last;split;[exact Name|split;[exact Index|split;[exact Size|split;[exact Low|]]]].
destruct Empty as(ks&ns&ord&half&Layout&Header&Root&Min&Ak&An&Ao&End&_).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros base len(_&_&_&Away);destruct Layout as((TN&NO&_) &TK&KN&_).
unfold YoY,YU;destruct Away;[repeat split;left;lia|repeat split;right;lia].
Qed.
End Q5B.
Module Qatc.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvO QQ Qae Qad Qbe Qr7 Q0w QaQ Qgw QuT.
Theorem Ye8Z {F}(s t:state 64 F)l data hp count cap width frame rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->YDM s l data hp count cap width frame ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->let spare:=count<?cap in let base:=if spare then data else hp in let slots:=if spare then cap else cap*2 in rv=ValWord(base+n2w count*n2w width)%w/\forall later:word 64,w2n hp<=w2n later ->YDM t l base later(count+1)slots width frame.
Proof.
intros M H Limit L W((D&Nn&K) &Size&Cap&Width&Span&Apart)Run;cbn zeta.
assert(Fit:cap<dimword 64/\width*cap*2<dimword 64).
{ change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Room).
destruct(YcNh s t l data(n2w count)(n2w cap)(n2w width)rv L W D Nn K Lt Run)as(-> &Count&Keep).
split;[reflexivity|intros later High;split].
+unfold YeR;rewrite<-word_add_n2w;split;[|split;[exact Count|]];unfold Yl;rewrite Keep;[exact D|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact K|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
+split;[lia|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a Own;destruct(Apart a Own)as(Old&Range&Header);split;[lia|exact(conj Range Header)].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst count.
destruct(Ye0G s t l hp cap width rv M H Limit(proj2 Fit)L W Nn K Run)as(-> &Base&Number&Capacity&End&Keep).
split;[reflexivity|intros later High;split;[exact(conj Base(conj Number Capacity))|]].
split;[lia|split;[lia|split;[exact Width|split;[nia|]]]].
intros a Own;destruct(Apart a Own)as(Old&Range&Header);split;[lia|split;[left;exact Old|exact Header]].
Qed.
End Qatc.
Module Qatd.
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
Import QN QT QU Qda Qaa QaO QaK Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 QaZ Qab QuT Qam QZ QaQ Qgw QQ Qad Qae QaK Qax Qatc QarK.
Theorem Ye8a {F}(s t:state 64 F)l data hp count cap width frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->w2n l+24<=w2n data ->w2n l+24<=w2n hp ->YDM s l data hp count cap width frame ->evaluate(Y86,s)=(Some(panSem.Return rv),t) ->let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in rv=ValWord(base+n2w count*n2w width)%w/\ w2n l+24<=w2n base/\ forall later:word 64,w2n hp<=w2n later ->YDM t l base later(count+1)slots width frame.
Proof.
intros M H High L W Id BeforeData BeforeHeap Layout E;cbn zeta.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&body&ls&rt&slot&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:YDM entry l data hp count cap width frame)by exact Layout.
destruct(Ye8Z entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(-> &After).
set(base:=if count<?cap then data else hp)in*;set(slots:=if count<?cap then cap else cap*2)in*.
set(ptr:=(base+n2w count*n2w width)%w)in*.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(Yc4 _ _ _ _ _ _ Tail)as(u&Put&Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(YbT writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybr _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn[evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as<- <-.
split;[reflexivity|split;[exact Below|]];intros later HighLater.
destruct(After later HighLater)as(Words&Max&Capacity&Width&Span&Rest).
assert(Addr:w2n ptr=w2n base+count*width).
{ unfold ptr;rewrite word_mul_n2w;apply Yq;pose proof(w2n_lt Yy);nia. }
assert(Keep:forall off,off<=16 ->Yl u l off=Yl z l off).
{ intros off Bound;unfold Yl;rewrite Cells;[reflexivity|].
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt base);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))].
change(YeR u l base(count+1)slots);unfold YeR;rewrite !Keep by lia;exact Words.
Qed.
End Qatd.
Module Qate.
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
Import QN QT QU Qaa Qa1 Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 QaN Qab QsX QuT Q5M QZ Qny QaQ Qgw QQ Qad Qae QarK Qatd.
Theorem Ye8b {F}(s t:state 64 F)l data hp count cap width frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->w2n l+24<=w2n data ->w2n l+24<=w2n hp ->YDM s l data hp count cap width frame ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->exists ptr base used slots,rv=ValWord ptr/\w2n l+24<=w2n base/\ w2n base<=w2n ptr/\w2n ptr+width<=w2n base+slots*width/\ ((base=data/\slots=cap) \/(base=hp/\slots=cap*2)) /\ (used=count \/used=count+1) /\forall later:word 64,w2n hp<=w2n later ->YDM t l base later used slots width frame.
Proof.
intros M H High L W Id BelowL BelowH Layout Run;pose proof Layout as((D&Nn&K) &Count&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YsQ s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YsQ _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq YwP Y86,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data/\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l/\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&Sz&Ll&Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YwP,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(Ye0L data count width 0 start z rv ltac:(lia)P J N Sz R)as(j&Lt& ->).
pose proof(YFJ YwP eq_refl start z _(proj1 M)R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply Yq;pose proof(w2n_lt Yy);lia).
exists(data+n2w(j*width))%w,data,count,cap;split;[reflexivity|split;[exact BelowL|]].
rewrite Addr;split;[lia|split;[lia|split;[left;auto|split;[now left|]]]];intros later HighLater.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Fr).
split;[change(YeR z l data count cap);unfold YeR,Yl;rewrite Mem;exact(proj1 Layout)|].
split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a A;destruct(Apart a A)as(Old&Range&Header);split;[lia|exact(conj Range Header)].
- pose proof(YFJ YwP eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybg(strlit "idx")YwP eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yn q hp)by(unfold Yn;rewrite G;exact H).
assert(Aq:YDM q l data hp count cap width frame)by(unfold YDM,YeR,Yl;rewrite Mem;exact Layout).
destruct(Ye8a q z l data hp count cap width frame idx rv(YI _ _ _ _ R M)Hq High Lq Wq Iq BelowL BelowH Aq Final)as(-> &Below&Post).
set(base:=if count<?cap then data else hp)in*;set(slots:=if count<?cap then cap else cap*2)in*.
destruct(Post hp(N.le_refl _))as(_&Size&_&_&Limit&_).
assert(Addr:w2n(base+n2w count*n2w width)%w=w2n base+count*width)by(rewrite word_mul_n2w;apply Yq;pose proof(w2n_lt Yy);nia).
exists(base+n2w count*n2w width)%w,base,(count+1),slots;split;[reflexivity|split;[exact Below|]].
rewrite Addr;split;[lia|split;[nia|split;[unfold base,slots;destruct(count<?cap);auto|split;[now right|exact Post]]]].
Qed.
End Qate.
Module Qatf.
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
Import QN QT Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QJ.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
End Qatf.
Module Qatg.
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
Import QN QT QU Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QJ Qas1 Qas2 Qatf Qasl.
Inductive builder_row_kind:=BalanceRow|CodeRow|StorageRow.
Definition Ye8c kind:=match kind with BalanceRow=>guestFn_add_balance_change|CodeRow=>guestFn_add_code_change|StorageRow=>guestFn_add_storage_write end.
Definition row_width kind:N:=match kind with CodeRow=>24|_=>40 end.
Definition Ye8d kind:exp 64:=match kind with BalanceRow=>panLang.Load One(increment(strlit "ad")(n2w 16))|CodeRow=>panLang.Load One(increment(strlit "ad")(n2w 32))|StorageRow=>loc "l" end.
Definition row_fields kind:=match kind with BalanceRow=>Ye40|CodeRow=>Ye3u|StorageRow=>Ye5x end.
Definition Y0J kind:=indexed_row_tail(row_width kind)(Ye8d kind)(row_fields kind).
Definition row_values {F}kind(s:state 64 F):=match kind with CodeRow=>exists c len,Ya s(strlit "code")c/\Ya s(strlit "code_len")len|_=>exists payload,FLOOKUP(locals s)(strlit(match kind with BalanceRow=>"post_balance"|_=>"new_value"end))=Some payload/\shape_of payload=Comb[One;One;One;One]end.
End Qatg.
Module Qath.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QaQ QJ Qatg Qd7 QaW Qav QcT QbU.
Definition Ye8e(p:prog 64):=match p with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ f _(Seq(Store _ _) (panLang.Return(Var Local k)))))))=>bool_decide(f=strlit "lst_push") &&bool_decide(k=strlit "e")|_=>false end.
Definition Ye8f(f:funname):=bool_decide(f=strlit "lst_upsert_idx").
Example upsert_entry_checked:forallb(Yrq Ye8e Ye8f)(functions guestAst)=true/\ forallb(YaD(Yiw Ye8e(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example upsert_calls_checked:List.Forall(fun p=>exists kind,p=Y0J kind)(Ye1(Qd7.invokes_name(strlit "lst_upsert_idx"))YaY).
Proof. assert(Sites:Ye1(Qd7.invokes_name(strlit "lst_upsert_idx"))YaY= [Y0J StorageRow;Y0J BalanceRow;Y0J CodeRow])by(vm_compute;reflexivity).
rewrite Sites;constructor;[exists StorageRow;reflexivity|constructor;[exists BalanceRow;reflexivity|constructor;[exists CodeRow;reflexivity|constructor]]]. Qed.
End Qath.
Module Qati.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 Qab QZ QaQ QJ Qatg Qep.
Definition Ye8g {F}(kind:builder_row_kind)(s:state 64 F)l:=match kind with|StorageRow=>Ya s(strlit "l")l|BalanceRow=>exists ad,Ya s(strlit "ad")ad/\Yl s ad 16=panSem.Word l|CodeRow=>exists ad,Ya s(strlit "ad")ad/\Yl s ad 32=panSem.Word l end.
Lemma Ye8h {F}kind(s:state 64 F)l:eval s(Ye8d kind)=Some(ValWord l) ->Ye8g kind s l.
Proof. destruct kind;intros E;[exact(YMg s _ 16 l E)|exact(YMg s _ 32 l E)|exact E]. Qed.
End Qati.
Module Qatj.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import Qaf.
Import list.
Import Qbg.
Local Opaque guestAst.
Import Qef QcT Qav Qatg.
Definition Ye8i(p:prog 64):=match p with|DecCall _ _ f[panLang.Load _ _;_;_]_=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Definition Ye8j(p:prog 64):=match p with|DecCall k One f[Var Local x]_=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(x=strlit "addr")|_=>false end.
Example account_row_origins:forallb(Yrq Ye8i(fun _=>false))(functions guestAst)=true/\ forallb(YaD(Yiw Ye8i Ye8j)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ye8k p:Ye8j p=true ->exists tail,p=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]tail.
Proof.
destruct p;try discriminate;match goal with|-context[DecCall ?k ?sh ?f ?args ?tail]=>destruct sh,args as[|a rest];try discriminate;destruct rest;try discriminate;destruct a;try discriminate end.
all:match goal with|-context[Var ?vk _]=>destruct vk;try discriminate end.
cbn[Ye8j];intro E;repeat rewrite Bool.andb_true_iff in E;destruct E as((K&Name) &X);apply bool_decide_spec in K,Name,X;subst;eauto.
Qed.
Lemma Ye8l {F} root(start caller:state 64 F)q:code start=Yi ->excludes_site(Yiw Ye8i Ye8j)(fun _=>true)root=true ->Ye8i root=false ->reached root start q caller ->Ye8i q=true ->exists en fin ptr,reached root start(Yh guestFn_bal_ensure_account)en/\ evaluate(Yh guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ptr)),fin) /\ Ya caller(strlit "ad")ptr/\Yj caller=Yj fin.
Proof.
intros C Safe Off At Mark;destruct account_row_origins as(D&Parents).
destruct(Ygm Ye8i Ye8j(fun _=>false)D Parents root start caller q C Safe Off At Mark)as(p&u&Visit&Edge& [Parent|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct(Ye8k p Parent)as(tail& ->).
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
all:match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>pose proof Enter as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ RetShape|discriminate Look]end.
- discriminate Mark.
- destruct val as[[ptr]| |];try discriminate RetShape.
eexists _,_,_;split;[eapply reached_child;[exact Visit|eapply bound_run;eassumption]|split;[eassumption|split;[apply YaS|reflexivity]]].
Qed.
End Qatj.
Module QJF.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ Qav Qow.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import string.
Import Ast.
Import Qdc QdC Qn1 QT QgV.
Definition Ye8m(p:prog 64):=YbkB p||YbjS p||match p with|DecCall k _ f[Const n]_=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "alloc") &&(w2n n=?40) |Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ f _ _))))=>bool_decide(f=strlit "lst_push") |_=>false end.
Example builder_list_observed:forallb(YaD Ye8m Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QJF.
