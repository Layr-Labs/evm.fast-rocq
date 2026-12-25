From Candidate Require Import ProofBatch0063 ProofBatch0056 ProofBatch0051 ProofBatch0039 ProofBatch0000 ProofBatch0012 ProofBatch0010 ProofBatch0007 ProofBatch0004 ProofBatch0024 ProofBatch0065 ProofBatch0054 ProofBatch0053 ProofBatch0006 ProofBatch0040 ProofBatch0014 ProofBatch0059 ProofBatch0044 ProofBatch0029 ProofBatch0028 ProofBatch0002 ProofBatch0025 ProofBatch0042 ProofBatch0062 ProofBatch0011 ProofBatch0022 ProofBatch0021 ProofBatch0001 ProofBatch0027 ProofBatch0013 ProofBatch0055 ProofBatch0023 ProofBatch0030 ProofBatch0036 ProofBatch0035 ProofBatch0009 ProofBatch0058 ProofBatch0057 ProofBatch0003 ProofBatch0034 ProofBatch0032 ProofBatch0045 ProofBatch0038 ProofBatch0061 ProofBatch0048 ProofBatch0050 ProofBatch0043 ProofBatch0041 ProofBatch0052 ProofBatch0005 ProofBatch0031 ProofBatch0060 ProofBatch0049 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0037 ProofBatch0046 ProofBatch0020 ProofBatch0015 ProofBatch0017 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1380.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz126e Qze97 Qzc08 Qz670 Qzc06 Qze96 Qz1 Qz189 Qz159 Qze1 Qz81 Qz31e.
Open Scope N_scope.


Import Qz137c Qzdf2 Qzd65 Qzd4 Qz6a5 Qz6a6.
Import Qz1270 Qz18 Qz1da.
Import Qz137b Qz137d.

Import panLang.
Import Ast.
Import Qz3 Qz1010 Qz8b7 Qzd5d Qzd5e Qzd62.

Import Qz137e Qz137f Qz3b7 Qz382 Qz1e Qze3 Qz54.
Definition builder_table_at {F}(s:state 64 F)(lo buf:word 64):Prop :=
exists bs pl rows n bo arr tx log builder msg fence first o row tab,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
List.In row(owner_rows o) /\ gas_cell s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab /\
has_word s(strlit "t")tab /\ w2n(builder_base builder)<=w2n lo /\ w2n buf<=w2n(builder_end builder tx).
Theorem builder_table_call_facts {F}(s:state 64 F)lo buf a:
builder_table_at s lo buf ->mapped s ->w2n lo<=w2n a ->w2n a+8<=w2n buf ->
htab_apart a s /\ exists hp r,set_ready s hp r /\ del_ready s r /\ w2n a+8<=w2n hp /\
arrays_apart a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r)).
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & o & row & tab &
R & Row & Slot & T & L & H) M Low High.
destruct(builder_message_word bs pl rows n bo arr tx log builder fence first a ltac:(lia) ltac:(lia))as(b & len & Region & In).
split;[exact(selected_header_apart s s bs pl rows n bo arr tx log builder msg fence first o row tab b len a R Row Slot Region In T)|].
destruct(selected_set_ready s bs pl rows n bo arr tx log builder msg fence first o row tab b len a R Row Slot Region In M T)
as(hp & r & Ready & Bound & Apart).
exists hp,r;split;[exact Ready|split;[|auto]].
destruct Ready as(_ & Tab & _ & _ & Reuse);split;[exact(proj1 M)|split;[exact Tab|exists hp;exact Reuse]].
Qed.
End Qz1380.

Module Qz1381.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz126e Qz1270 Qz137b Qz1380 Qz1010 Qz81 Qz31e Qz2ac Qze3 Qz1 Qz5 Qz382 Qz18 Qze96 Qze97 Qz189 Qz159 Qzc06.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Calls to htab_set/htab_del never come from inside the htab family. *)
Definition is_sd_call(q:prog 64):bool:=match q with
| panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "htab_set") || bool_decide(g=strlit "htab_del") |_=>false end.
Example hfam_no_sd:forallb(fun g=>match FLOOKUP guest_table g with
| Some(_,(bd,_))=>forallb(fun q=>negb(is_sd_call q))(subs bd) |None=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sd_ext {F}(en:state 64 F) p s f args:code en=guest_table ->reached message_wrapper en p s ->calls_here p f args ->
f=strlit "htab_set" \/f=strlit "htab_del" ->ext_call en p s.
Proof.
intros C R Hc Hf.
destruct(activation_split _ _ _ _ R)as[Lr|(p' & s' & g & args' & b' & ls' & rt' & R' & Hc' & En' & Lb)];[left;exact Lr|].
destruct(classic(In g hfams))as[Ig|Ng];[|right;exists p',s',g,args',b',ls',rt';auto].
exfalso;pose proof(path_code _ _ C _ _ R')as Cs'.
destruct(hfam_entry s' g args' b' ls' rt' Ig Cs' En')as((ps & rf & Fg) & _).
pose proof(proj1(forallb_forall _ _)hfam_no_sd g Ig)as K;cbv beta in K;rewrite Fg in K.
pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ Lb))as Q.
destruct p;cbn[calls_here]in Hc;try contradiction;destruct Hc as[-> _];cbn[is_sd_call]in Q;
destruct Hf as[-> | ->];vm_compute in Q;discriminate Q.
Qed.
(* The per-call premise: every externally entered htab activation has its table in a runtime row of the builder interval. *)
(* Local readiness: a reusable table whose header lies at or above the builder buffer frontier buf. *)
Definition local_ready {F}(c:state 64 F)(buf:word 64):=exists hp r,set_ready c hp r /\w2n buf<=w2n(table_address r).
Lemma local_ready_facts {F}(c:state 64 F) buf a:local_ready c buf ->w2n a+8<=w2n buf ->
htab_apart a c /\exists hp r,set_ready c hp r /\del_ready c r /\w2n a+8<=w2n hp /\
arrays_apart a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r)).
Proof.
intros(hp & r & Sr & Hb) A.
pose proof Sr as(M & T & _ & _ & Ru);pose proof Ru as(Sb & Kw & S8 & Ct).
unfold reusable_table_contents in Ct;cbv zeta in Ct.
destruct Ct as(_ & _ & _ & _ & Oh & pos & next & live & slots & Lay & _).
pose proof Lay as((NL & NR & OR) & _).
pose proof(w2n_lt(array_nodes(table_arrays_at r)))as Nw.
split;[exists(table_address r);split;[exact T|split;[left;lia|lia]]|].
exists hp,r;split;[exact Sr|split;[split;[exact(proj1 M)|split;[exact T|exists hp;exact Ru]]|split;[lia|split;left;lia]]].
Qed.
(* The per-call premise: every externally entered htab activation either has its table in a runtime row of the builder interval
   or is locally ready above the builder buffer frontier. *)
Definition builder_entries {F}(en:state 64 F)(lo buf:word 64):=forall p s f args b ls rt,ext_call en p s ->calls_here p f args ->In f hfams ->
Qz81.entry_call s f args b ls rt ->builder_table_at(set_locals ls(dec_clock s))lo buf \/local_ready(set_locals ls(dec_clock s))buf.
Theorem builder_entries_ready {F}(en:state 64 F) lo buf a:mapped en ->builder_entries en lo buf ->w2n lo<=w2n a ->w2n a+8<=w2n buf ->
htab_entries_apart en a /\htab_set_ready en a /\htab_del_ready en a.
Proof.
intros M Be Lo Hi.
assert(Facts:forall p s f args b ls rt,ext_call en p s ->calls_here p f args ->In f hfams ->Qz81.entry_call s f args b ls rt ->
htab_apart a(set_locals ls(dec_clock s)) /\exists hp r,set_ready(set_locals ls(dec_clock s))hp r /\del_ready(set_locals ls(dec_clock s))r /\
w2n a+8<=w2n hp /\arrays_apart a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))).
{ intros p s f args b ls rt X Hc If En.
assert(Ms:mapped s).
{ destruct X as[L|(p' & s' & g & args' & b' & ls' & rt' & R' & _ & _ & En' & L)].
- exact(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L)).
- pose proof(path_mapped _ _ _ _ M R')as M'.
refine(path_mapped _ _ _ _ _(lreach_reached _ _ _ _ L));destruct M' as(C' & D');split;[exact C'|exact D']. }
assert(Mc:mapped(set_locals ls(dec_clock s)))by(destruct Ms as(C' & D');split;[exact C'|exact D']).
destruct(Be p s f args b ls rt X Hc If En)as[Bt|Lr];[exact(builder_table_call_facts _ lo buf a Bt Mc Lo Hi)|exact(local_ready_facts _ buf a Lr Hi)]. }
split;[|split].
- intros p s f args b ls rt X Hc If En;exact(proj1(Facts p s f args b ls rt X Hc If En)).
- intros p s args b ls rt R Hc En.
destruct(Facts p s _ args b ls rt(sd_ext en p s _ args(proj1 M)R Hc(or_introl eq_refl))Hc ltac:(cbn;tauto)En)as(_ & hp & r & Sr & _ & Ah & Ap).
exists hp,r;auto.
- intros p s args b ls rt R Hc En.
destruct(Facts p s _ args b ls rt(sd_ext en p s _ args(proj1 M)R Hc(or_intror eq_refl))Hc ltac:(cbn;tauto)En)as(_ & hp & r & _ & Dr & _ & Ap).
exists r;auto.
Qed.
End Qz1381.

Module Qz1382.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Theorem runtime_tables_across_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h & old & fresh & warm & Layout) Ptr Stop Al Span Before After BG TG Domain Byte Write.
pose proof(proj1 Layout)as Heap;unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(_ & _ & _ & BsTx & TxFence & Fence & Msg & First & _ & _ & _ & _ & _ & Group & _).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
exists stop,old,fresh,warm.
apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first
hp stop old fresh warm Layout Stop Al Span BG TG Domain Byte).
intros a Cell;apply Write;[exact(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a Cell)|].
destruct Cell as[B|[T|[M|(r & b & len & In & Seg & Cell)]]].
- unfold contained_word in B;lia.
- unfold contained_word in T;lia.
- unfold contained_word in M;lia.
- destruct(proj1 Group r In)as(_ & Apart).
specialize(Apart log journal_bytes b len Own Seg).
unfold segment_apart in Apart;unfold contained_word in Cell;lia.
Qed.

Theorem runtime_jset_prepares_table_store {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key value ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en last v, reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return v),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")value /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Value Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) Log Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & T & K & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:R en).
{ apply(runtime_tables_across_journal s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
exists en,last,v;repeat first[assumption|split].
- intros off Fit;unfold gas_cell.
apply Frame.
+ left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros a High;apply Frame;[right|];lia.
Qed.
End Qz1382.

Module Qz1383.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma call_leaf {F} f args(e:state 64 F) q y:lreach(panLang.Call(Some(None,None))f args)e q y ->q=panLang.Call(Some(None,None))f args /\y=e.
Proof. induction 1 as[|p s q u R IH C];[split;reflexivity|destruct IH as[-> ->];inversion C]. Qed.
Definition is_call_to(g:funname)(q:prog 64):bool:=match q with panLang.Call _ h _|DecCall _ _ h _ _=>bool_decide(h=g) |_=>false end.
Lemma ncall_reach {F} t(x:state 64 F) p y g args:forallb(fun q=>negb(is_call_to g q))(subs t)=true ->lreach t x p y ->calls_here p g args ->False.
Proof.
intros A L H;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K.
destruct p;cbn[calls_here]in H;try contradiction;destruct H as[-> _];cbn[is_call_to]in K;rewrite bd_true in K by reflexivity;discriminate K.
Qed.
Ltac ncall E0 Hc:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[contradiction Hc|(destruct Hc as[Q _];vm_compute in Q;discriminate Q)].
Lemma slot_bounds(log n:word 64):w2n log+journal_bytes<=dimword 64 ->w2n n<journal_capacity ->
w2n(journal_slot log n)=w2n log+w2n n*32 /\w2n(journal_slot log n)+32<=w2n log+journal_bytes.
Proof.
intros Fit Nn;unfold journal_bytes,journal_capacity in *.
assert(E:w2n(journal_slot log n)=w2n log+w2n n*32).
{ unfold journal_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;
change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;reflexivity. }
split;[exact E|rewrite E;lia].
Qed.
Lemma jstep {F}(x x':state 64 F) off dv(slot log w:word 64):evaluate(panLang.Store(journal_address off)dv,x)=(None,x') ->
has_word x(strlit "r")slot ->eval x dv=Some(ValWord w) ->off<32 ->w2n log<=w2n slot ->w2n slot+32<=w2n log+journal_bytes ->
w2n log+journal_bytes<=dimword 64 ->
locals x'=locals x /\globals x'=globals x /\code x'=code x /\memaddrs x'=memaddrs x /\be x'=be x /\
forall a,~(w2n log<=w2n a<w2n log+journal_bytes) ->memory x' a=memory x a.
Proof.
intros E R V O Lo Hi Fit;destruct(store_eval_frame _ _ _ _ E)as(Lc & Gc & Cc & Mx).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
split;[exact Lc|split;[exact Gc|split;[exact Cc|split;[exact Dm|split;[exact Bm|]]]]].
intros a Out;apply Mx;intros dst v D V';rewrite(journal_address_eval x slot off R)in D;injection D as <-;rewrite V in V';injection V' as <-.
split;[|exact I];intro Q;apply Out;subst a;rewrite frame_slot_offset by(unfold journal_bytes,journal_capacity in *;lia);lia.
Qed.
Lemma inc_eval {F}(x x':state 64 F) n:FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord n) ->
evaluate(journal_increment,x)=(None,x') ->x'=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)x.
Proof.
intros Nz Inc;unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval x(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc].
Qed.
Lemma guard_room {F}(s t:state 64 F)cap c:code s=guest_table ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->
evaluate(If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(panLang.Call(Some(None,None))(strlit "trap_with")[Const c])panLang.Skip,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(trap_no_success s t _ None C E).
Qed.
Definition jinv {F}(x s:state 64 F)(tab ov hp slot log:word 64)(oy:word 64) gs:=
FLOOKUP(locals x)(strlit "t")=Some(ValWord tab) /\FLOOKUP(locals x)(strlit "old")=Some(panSem.RStruct[ValWord ov;ValWord oy]) /\
FLOOKUP(locals x)(strlit "kc")=Some(ValWord hp) /\FLOOKUP(locals x)(strlit "r")=Some(ValWord slot) /\globals x=gs /\code x=guest_table /\
memaddrs x=memaddrs s /\be x=be s /\forall a,w2n a+8<=w2n hp ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory x a=memory s a.
Lemma jstep_inv {F}(x x' s:state 64 F) tab ov oy hp slot log gs off dv w:jinv x s tab ov hp slot log oy gs ->
evaluate(panLang.Store(journal_address off)dv,x)=(None,x') ->eval x dv=Some(ValWord w) ->off<32 ->
w2n log<=w2n slot ->w2n slot+32<=w2n log+journal_bytes ->w2n log+journal_bytes<=dimword 64 ->jinv x' s tab ov hp slot log oy gs.
Proof.
intros(Lt & Lo & Lk & Lr & G & C & D & B & Mo) E V O Lw Hw Fit.
destruct(jstep x x' off dv slot log w E Lr V O Lw Hw Fit)as(L' & G' & C' & D' & B' & M').
unfold jinv;rewrite L',G',C',D',B';repeat split;try assumption.
intros a Low Out;rewrite(M' a Out);exact(Mo a Low Out).
Qed.
Ltac jst I L Hc nx Ex off SL SH LogFit:=apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(nx & Ex & L)]];[ncall E0 Hc|apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|];
let Vq:=fresh "Vq" in let wq:=fresh "wq" in let I2:=fresh "I2" in
lazymatch type of Ex with evaluate(panLang.Store _ ?dv,?x0)=_=>
assert(Vq:exists w,eval x0 dv=Some(ValWord w))by(pose proof I as(Ltq & Loq & Lkq & _);cbn[eval];
first[eexists;exact Ltq|eexists;exact Lkq|rewrite Loq;eexists;reflexivity|eexists;reflexivity]) end;
destruct Vq as(wq & Vq);
pose proof(jstep_inv _ nx _ _ _ _ _ _ _ _ off _ wq I Ex Vq ltac:(lia)SL SH LogFit)as I2;clear I;rename I2 into I.
Theorem jset_prefix {F}(s y:state 64 F) bs pl rows n bo arr tx log builder msg fence first tab hp p args:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->lreach(function_body guestFn_jset)s p y ->calls_here p(strlit "htab_set")args ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\has_word y(strlit "t")tab /\
journal_older_frame s y hp log /\mapped y.
Proof.
intros M Rs Hp Before After J Cap T L Hc.
pose proof Rs as(hp0 & old0 & fresh0 & warm0 & Ptr0 & Al0 & Hi0 & _).
unfold heap_ptr_at in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(proj1 M)as C;unfold has_word in T.
assert(LogFit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[function_body guestFn_jset body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & S1 & _ & L)];[ncall E0 Hc|].
destruct(shaped_pair v1 S1)as(ox & oy & ->).
pose proof En1 as(vs1 & _ & Lk1 & _);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(arithmetic_reader_sound 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[ncall E0 Hc|exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(E2':evaluate(journal_guard,x1)=(None,x2))by(rewrite<-E2;f_equal;f_equal;vm_compute;reflexivity).
destruct(guard_has_room x1 x2 _ C1 ltac:(rewrite Gx1;exact Cap)E2')as(-> & n0 & N0 & Room).
change(w2n n0<journal_capacity)in Room.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & Ev3 & _ & L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad & _ & ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes & V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[ncall E0 Hc|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite setv_here in A4;cbn in A4;injection A4 as <-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,alloc_lookup_fields in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:has_word c4(strlit "n")bytes)by(unfold has_word,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return c4 z4 bytes v4 C1 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as <-.
set(stop:=heap_next hp bytes)in *.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s |+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s |+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1 |+(strlit "heap_ptr",ValWord stop)=globals s |+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0 & _);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite limit_val in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qz86.globals_check_sound _ copy_globals_env
(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(C5:code x5=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))
by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))
by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))
by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[ncall E0 Hc|].
pose proof(journal_slot_eval x5 log n0 J5 N5)as Es;change(eval x5 journal_slot_exp=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as <-.
set(slot:=journal_slot log n0)in *.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(slot_bounds log n0 LogFit Room)as(SE & SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xi & Ei & L)]];[ncall E0 Hc|apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt & _ & _ & _ & G & Cx & Dx & Bx & Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(inc_eval x10 xi n0 N10 Ei)as ->.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xr & _ & L)]];[ncall E0 Hc| |apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
set(yy:=set_global(strlit "journal_n")(ValWord(n0+n2w 1)%w)x10).
assert(Gy:forall k,k<>strlit "journal_n" ->k<>strlit "heap_ptr" ->FLOOKUP(globals yy)k=FLOOKUP(globals s)k).
{ intros k N1 N2;unfold yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite G;exact(Go k N2). }
split;[|split;[exact Lt|split;[exact Mo|split;[exact Cx|change(memaddrs x10=ordinaryDomain);rewrite Dx;exact(proj2 M)]]]].
apply(runtime_tables_across_journal s yy bs pl rows n bo arr tx log builder msg fence first hp stop Rs Hp).
- unfold heap_ptr_at,yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|].
rewrite G,G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,heap_next;apply aligned_align.
- rewrite limit_val;lia.
- exact Before.
- exact After.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- exact Dx.
- exact Bx.
- exact Mo.
Qed.
Theorem jdel_prefix {F}(s y:state 64 F) bs pl rows n bo arr tx log builder msg fence first tab hp p args:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->lreach(function_body guestFn_jdel)s p y ->calls_here p(strlit "htab_del")args ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\has_word y(strlit "t")tab /\
journal_older_frame s y hp log /\mapped y.
Proof.
intros M Rs Hp Before After J Cap T L Hc.
pose proof Rs as(hp0 & old0 & fresh0 & warm0 & Ptr0 & Al0 & Hi0 & _).
unfold heap_ptr_at in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(proj1 M)as C;unfold has_word in T.
assert(LogFit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[function_body guestFn_jdel body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & S1 & _ & L)];[ncall E0 Hc|].
destruct(shaped_pair v1 S1)as(ox & oy & ->).
pose proof En1 as(vs1 & _ & Lk1 & _);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(arithmetic_reader_sound 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x1' & E1' & L)]];[ncall E0 Hc|exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(X1:x1'=x1)by exact(ret_if_none x1 x1' _(panLang.Return(Const(n2w 0)))eq_refl E1').
subst x1'.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[ncall E0 Hc|exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
destruct(guard_room x1 x2 _ _ C1 ltac:(rewrite Gx1;exact Cap)E2)as(-> & n0 & N0 & Room).
change(w2n n0<journal_capacity)in Room.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & Ev3 & _ & L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad & _ & ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes & V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[ncall E0 Hc|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite setv_here in A4;cbn in A4;injection A4 as <-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,alloc_lookup_fields in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:has_word c4(strlit "n")bytes)by(unfold has_word,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return c4 z4 bytes v4 C1 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as <-.
set(stop:=heap_next hp bytes)in *.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s |+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s |+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1 |+(strlit "heap_ptr",ValWord stop)=globals s |+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0 & _);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite limit_val in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qz86.globals_check_sound _ copy_globals_env
(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(C5:code x5=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))
by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))
by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))
by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[ncall E0 Hc|].
pose proof(journal_slot_eval x5 log n0 J5 N5)as Es;change(eval x5 journal_slot_exp=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as <-.
set(slot:=journal_slot log n0)in *.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(slot_bounds log n0 LogFit Room)as(SE & SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xi & Ei & L)]];[ncall E0 Hc|apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt & _ & _ & _ & G & Cx & Dx & Bx & Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(inc_eval x10 xi n0 N10 Ei)as ->.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xr & _ & L)]];[ncall E0 Hc| |apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
set(yy:=set_global(strlit "journal_n")(ValWord(n0+n2w 1)%w)x10).
assert(Gy:forall k,k<>strlit "journal_n" ->k<>strlit "heap_ptr" ->FLOOKUP(globals yy)k=FLOOKUP(globals s)k).
{ intros k N1 N2;unfold yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite G;exact(Go k N2). }
split;[|split;[exact Lt|split;[exact Mo|split;[exact Cx|change(memaddrs x10=ordinaryDomain);rewrite Dx;exact(proj2 M)]]]].
apply(runtime_tables_across_journal s yy bs pl rows n bo arr tx log builder msg fence first hp stop Rs Hp).
- unfold heap_ptr_at,yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|].
rewrite G,G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,heap_next;apply aligned_align.
- rewrite limit_val;lia.
- exact Before.
- exact After.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- exact Dx.
- exact Bx.
- exact Mo.
Qed.
End Qz1383.

Module Qz1384.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qz1383 Qzdf2 Qz6aa Qz8c5 Qzd65 Qz6a5 Qz8b7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma owner_offset_fits o row:List.In row(owner_rows o) ->
record_offset row+8<=match o with block_fields=>80 |transaction_fields=>72 |warm_fields=>176 end.
Proof.
destruct o;cbn[owner_rows block_rows tx_rows message_access_rows app List.In];
intros H;repeat destruct H as[<-|H];try contradiction;vm_compute;discriminate.
Qed.
(* The owner-record cell of a runtime row lies below the heap cursor and outside the journal. *)
Theorem owner_cell_kept {F}(s y:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp o row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->List.In row(owner_rows o) ->journal_older_frame s y hp log ->
gas_cell y(owner_record o bs tx msg)(record_offset row)=gas_cell s(owner_record o bs tx msg)(record_offset row).
Proof.
intros Rs Hp Before After In Frame.
pose proof Rs as(hp0 & old0 & fresh0 & warm0 & Ptr0 & _ & Hi0 & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(owner_offset_fits o row In)as Off.
pose proof(w2n_lt hp)as Hw.
unfold gas_cell;apply Frame;destruct o;cbn[owner_record]in *;
rewrite frame_slot_offset by lia;unfold journal_bytes,journal_capacity in *;lia.
Qed.
Definition targ_ok(g:funname)(q:prog 64):bool:=match q with
| panLang.Call _ h xs|DecCall _ _ h xs _=>negb(bool_decide(h=g)) || match xs with Var Local k::_=>bool_decide(k=strlit "t") |_=>false end
| _=>true end.
Lemma targ {F} t(x:state 64 F) p y g args:forallb(targ_ok g)(subs t)=true ->lreach t x p y ->calls_here p g args ->
exists rest,args=Var Local(strlit "t")::rest.
Proof.
intros A L H;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K.
destruct p;cbn[calls_here]in H;try contradiction;destruct H as[-> ->];cbn[targ_ok]in K;rewrite bd_true in K by reflexivity;cbn in K;
(destruct args as[|a0 rest];[discriminate K|];destruct a0;try discriminate K;
lazymatch goal with vk:varkind |- _=>destruct vk;try discriminate K end;apply bool_decide_spec in K;subst;exists rest;reflexivity).
Qed.
Example journal_targs:forallb(targ_ok(strlit "htab_set"))(subs(function_body guestFn_jset))=true /\
forallb(targ_ok(strlit "htab_del"))(subs(function_body guestFn_jdel))=true.
Proof. vm_compute;split;reflexivity. Qed.
Section JournalRow.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(o:message_table_owner)(row:record_table)(tab hp lo buf:word 64).
Hypotheses(M:mapped s)(Rs:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)(Hp:heap_ptr_at s hp)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx)
(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(T:has_word s(strlit "t")tab)(Row:List.In row(owner_rows o))(Slot:gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab)
(Lo:w2n(builder_base builder)<=w2n lo)(Hi:w2n buf<=w2n(builder_end builder tx)).
Lemma callee_builder(y:state 64 F) g args b ls rt:In g hfams ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first ->has_word y(strlit "t")tab ->
journal_older_frame s y hp log ->mapped y ->(exists rest,args=Var Local(strlit "t")::rest) ->
Qz81.entry_call y g args b ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros Ig Ry Ty Fy My(rest & ->) En.
pose proof(hfam_t_value y g _ rest b ls rt Ig(proj1 My)En)as Tc.
assert(Rc:runtime_message_tables(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Ry as(h & _ & _ & _ & Py & Ay & Hy & _).
exact(runtime_tables_across_journal y(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first h h Ry Py Py Ay(conj(N.le_refl _)Hy)Before After
eq_refl eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,o,row,tab.
split;[exact Rc|split;[exact Row|split;[|split;[unfold has_word;rewrite Tc;exact Ty|split;[exact Lo|exact Hi]]]]].
change(gas_cell y(owner_record o bs tx msg)(record_offset row)=Word tab).
rewrite(owner_cell_kept s y bs pl rows n bo arr tx log builder msg fence first hp o row Rs Hp Before After Row Fy);exact Slot.
Qed.
Theorem jset_row_builder(y:state 64 F) p args b ls rt:lreach(function_body guestFn_jset)s p y ->calls_here p(strlit "htab_set")args ->
Qz81.entry_call y(strlit "htab_set")args b ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros L Hc En.
destruct(jset_prefix s y bs pl rows n bo arr tx log builder msg fence first tab hp p args M Rs Hp Before After J Cap T L Hc)as(Ry & Ty & Fy & My).
exact(callee_builder y(strlit "htab_set")args b ls rt ltac:(cbn;tauto)Ry Ty Fy My(targ _ _ _ _ _ _(proj1 journal_targs)L Hc)En).
Qed.
Theorem jdel_row_builder(y:state 64 F) p args b ls rt:lreach(function_body guestFn_jdel)s p y ->calls_here p(strlit "htab_del")args ->
Qz81.entry_call y(strlit "htab_del")args b ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros L Hc En.
destruct(jdel_prefix s y bs pl rows n bo arr tx log builder msg fence first tab hp p args M Rs Hp Before After J Cap T L Hc)as(Ry & Ty & Fy & My).
exact(callee_builder y(strlit "htab_del")args b ls rt ltac:(cbn;tauto)Ry Ty Fy My(targ _ _ _ _ _ _(proj2 journal_targs)L Hc)En).
Qed.
End JournalRow.


(* A journaled call whose table argument is the transaction-record field ts+c passes that field's table as t. *)
Lemma jrow_entry {F}(u:state 64 F) g tx c rest b ls rt:code u=guest_table ->g=strlit "jset" \/g=strlit "jdel" ->
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
Qz81.entry_call u g(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w c)])::rest)b ls rt ->
exists tab,has_word(set_locals ls(dec_clock u))(strlit "t")tab /\gas_cell u tx c=Word tab.
Proof.
intros C Hg Ts(vs & Args & Lk & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad & A & ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Ts in A;cbn in A;injection A as <-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as <-.
assert(Ad:(tx+(n2w c+n2w 0))%w=(tx+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(tx+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold gas_cell;exact Mt].
unfold lookup_code in Lk;rewrite C in Lk.
destruct Hg as[-> | ->];
(lazymatch type of Lk with context[FLOOKUP guest_table ?f]=>
let D:=fresh in assert(D:exists ps,FLOOKUP guest_table f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps & D);
pose proof D as D';vm_compute in D';injection D' as <-;rewrite D in Lk end);
destruct(_ && _)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _ <- _;
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr;
repeat match goal with Hr:LIST_REL _ (_::_) _ |- _=>inversion Hr;subst;clear Hr end;
try match goal with Hr:LIST_REL _ [] _ |- _=>inversion Hr;subst;clear Hr end;
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma rt_enter {F}(y:state 64 F) ls bs pl rows n bo arr tx log builder msg fence first:w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Ry;pose proof Ry as(h & _ & _ & _ & Py & Ay & Hy & _).
exact(runtime_tables_across_journal y(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first h h Ry Py Py Ay(conj(N.le_refl _)Hy)Before After
eq_refl eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)).
Qed.
Lemma jset_lookup:FLOOKUP guest_table(strlit "jset")=Some(params(strlit "jset"),(function_body guestFn_jset,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma jdel_lookup:FLOOKUP guest_table(strlit "jdel")=Some(params(strlit "jdel"),(function_body guestFn_jdel,One)).
Proof. vm_compute;reflexivity. Qed.
Section OwnerCall.
Context {F:Type}(u:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(row:record_table)(hp lo buf:word 64).
Hypotheses(M:mapped u)(Ru:runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first)(Hp:heap_ptr_at u hp)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx)
(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))(Cap:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Ts:FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx))(Row:List.In row tx_rows)
(Lo:w2n(builder_base builder)<=w2n lo)(Hi:w2n buf<=w2n(builder_end builder tx)).
(* The journaled setter on a transaction-record table field ts+c: every htab_set it reaches has a runtime-row table. *)




End OwnerCall.
End Qz1384.

Module Qz1385.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz16a Qzdf7 Qzf19 Qz54 Qze97 Qz127d Qz5 Qz8f2 Qz6ac.

Open Scope N_scope.

Theorem returning_storage_key_keeps_runtime_tables {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
code s=guest_table ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Code Key [Lo Hi] Tables Run.
destruct(storage_key_range s t (block_key_address bs)ret Code Key
ltac:(pose proof(w2n_lt tx);lia)Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(runtime_storage_key_frame s t bs pl rows n bo arr tx log builder msg fence first
Tables Lo Hi Names Domain Byte Words).
Qed.
End Qz1385.

Module Qz1386.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qz1383 Qz1384 Qzdf2 Qz6aa Qz8c5 Qzd65 Qz6a5 Qz8b7.
Import Qz1385 Qz6ac Qzdf7 Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f Qz4f5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma rt_data {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first:w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Rs Mm Gm Dm Bm;pose proof Rs as(h & _ & _ & _ & Py & Ay & Hy & _).
refine(runtime_tables_across_journal s t bs pl rows n bo arr tx log builder msg fence first h h Rs Py _ Ay(conj(N.le_refl _)Hy)Before After
ltac:(rewrite Gm;reflexivity)ltac:(rewrite Gm;reflexivity)Dm Bm(fun a _ _=>ltac:(rewrite Mm;reflexivity))).
unfold heap_ptr_at in *;rewrite Gm;exact Py.
Qed.
(* A reached journaled call on a transaction-record field, with the tables and journal globals in place. *)
Definition owner_jcall {F}(u:state 64 F)(args:list(exp 64)) bs pl rows n bo arr tx log builder msg fence first:=
mapped u /\runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\(exists hp,heap_ptr_at u hp) /\
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) /\
exists row rest,List.In row tx_rows /\args=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w(record_offset row))])::rest.








Lemma tx64:List.In(Build_record_table 64 52 56 8)tx_rows. Proof. cbn;tauto. Qed.


(* set_account: its jset call is issued at the activation entry. *)


Lemma sk_lookup:FLOOKUP guest_table(strlit "sk_make")=Some(params(strlit "sk_make"),(function_body guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma misses4(a dst:word 64)(w1 w2 w3 w4:word_lab 64):w2n a+8<=w2n dst ->w2n dst+32<=dimword 64 ->misses_words a dst[w1;w2;w3;w4].
Proof.
intros Lo Fit;change(dimword 64)with 18446744073709551616 in Fit.
assert(B:byte.bytes_in_word=(n2w 8:word 64))by reflexivity.
cbn[misses_words];rewrite !B.
assert(S:forall k,k<=24 ->w2n(dst+n2w k)%w=w2n dst+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(E8:(dst+n2w 8+n2w 8)%w=(dst+n2w 16)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(E16:(dst+n2w 16+n2w 8)%w=(dst+n2w 24)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
rewrite E8,E16.
repeat split;try exact I;intro Q;subst a;try rewrite S in Lo by lia;lia.
Qed.
Lemma shape4(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->exists w1 w2 w3 w4,v=panSem.RStruct[Val w1;Val w2;Val w3;Val w4].
Proof.
destruct v as[w|vs|nm fs];cbn;intro H;[discriminate H| |discriminate H].
injection H as H;destruct vs as[|v1[|v2[|v3[|v4[|v5 r]]]]];try discriminate H;cbn in H;injection H as H1 H2 H3 H4.
destruct v1;try discriminate H1;destruct v2;try discriminate H2;destruct v3;try discriminate H3;destruct v4;try discriminate H4.
do 4 eexists;reflexivity.
Qed.
Ltac jcontra Hc Hg:=cbn[calls_here]in Hc;first[contradiction Hc|(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)].
Theorem set_transient_jcall {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Re Before After J Cap Sk Order So L Hc Hg.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
cbn[function_body guestFn_set_transient_storage body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof(Qz11ff.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
pose proof(rt_enter e ls1 _ _ _ _ _ _ _ _ _ _ _ _ Before After Re)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc1 Run1)as Rz1.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run1)as(Gz1 & _).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(C1:code x1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(R1:runtime_message_tables x1 bs pl rows n bo arr tx log builder msg fence first)by exact(rt_data z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Before After Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(G1:globals x1=globals e)by exact Gz1.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof En2 as(vs2 & _ & Lk2 & _);unfold lookup_code in Lk2;rewrite C1 in Lk2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 Lk2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as Mem2 Gl2.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in L.
assert(C2:code x2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)C1).
assert(R2:runtime_message_tables x2 bs pl rows n bo arr tx log builder msg fence first)by exact(rt_data x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Before After R1 Mem2 Gl2 D2 B2).
assert(G2:globals x2=globals e)by exact(eq_trans Gl2 G1).
assert(Dx2:memaddrs x2=memaddrs e)by exact(eq_trans D2(eq_trans D1 eq_refl)).
assert(M2:mapped x2)by(split;[exact C2|rewrite Dx2;exact(proj2 M)]).
pose proof R2 as(h2 & _ & _ & _ & Py2 & Ay2 & Hy2 & _ & _ & _ & _ & _ & _ & Ts2 & _).
assert(Own2:forall rest,owner_jcall x2(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)])::rest)bs pl rows n bo arr tx log builder msg fence first).
{ intros rest;refine(conj M2(conj R2(conj(ex_intro _ h2 Py2)(conj _(conj _(conj Ts2 _))))));[rewrite G2;exact J|rewrite G2;exact Cap|].
exists(Build_record_table 64 52 56 8),rest;split;[exact tx64|reflexivity]. }
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[rewrite E0 in Hc;jcontra Hc Hg| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[rewrite E0 in Hc;jcontra Hc Hg|].
destruct(negb(bool_decide(w=n2w 0))).
- apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[rewrite E0 in Hc;jcontra Hc Hg| |].
+ destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[calls_here]in Hc;destruct Hc as[_ <-];apply Own2.
+ apply lreach_leaf in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq].
- apply lreach_leaf in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]. }
assert(X3:x3=x2)by exact(ret_if_none x2 x3 _(Seq(panLang.Call(Some(None,None))(strlit "jdel")
[panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]);Var Local(strlit "k")])(panLang.Return(Const(n2w 0))))eq_refl E3).
subst x3.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
unfold lookup_code in Lk4;rewrite C2,alloc_lookup_fields in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 32)]))(dec_clock x2))in Run4.
assert(Hn:has_word c4(strlit "n")(n2w 32))by(unfold has_word,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return c4 z4(n2w 32)v4 C2 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;unfold heap_ptr_at in Py2;rewrite Py2 in Pp;injection Pp as <-.
set(stop:=heap_next h2(n2w 32))in *.
specialize(Room4 Hy2).
set(x4:=set_var(strlit "v")(ValWord h2)(set_locals(locals x2)z4))in L.
assert(C4:code x4=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C2).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[rewrite E0 in Hc;jcontra Hc Hg|apply lreach_leaf in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]|].
destruct(store_eval_frame _ _ _ _ E5)as(L5 & G5 & C5 & Mx5).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(Lv4:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
assert(Lw4:FLOOKUP(locals x4)(strlit "v")=Some(ValWord h2))by(unfold x4;lk;reflexivity).
rewrite w2n_n2w,N.mod_small in Room4 by(change(dimword 64)with 18446744073709551616;lia).
rewrite limit_val in Lim4,Hy2.
assert(Fr5:journal_older_frame x2 x5 h2 log).
{ intros a Low _;rewrite Mx5;[change(memory z4 a=memory x2 a);rewrite Mem4;reflexivity|].
intros dst v D V;cbn[eval]in D,V;rewrite Lw4 in D;rewrite Lv4 in V;injection D as <-;injection V as <-;cbn[flatten List.map List.concat app].
apply misses4;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Gx5:globals x5=globals x2 |+(strlit "heap_ptr",ValWord stop))by(rewrite G5;change(globals z4=globals x2 |+(strlit "heap_ptr",ValWord stop));rewrite G4;reflexivity).
assert(R5:runtime_message_tables x5 bs pl rows n bo arr tx log builder msg fence first).
{ refine(runtime_tables_across_journal x2 x5 bs pl rows n bo arr tx log builder msg fence first h2 stop R2 Py2 _ _ _ Before After _ _
(eq_trans D5 D4)(eq_trans B5 B4)Fr5).
- unfold heap_ptr_at;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,heap_next;apply aligned_align.
- rewrite limit_val;lia.
- rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|reflexivity].
- rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|reflexivity]. }
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & _ & L)]];[rewrite E0 in Hc;jcontra Hc Hg| |apply lreach_leaf in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[calls_here]in Hc;destruct Hc as[_ <-].
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals e)k).
{ intros k Nk;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite G2;reflexivity]. }
refine(conj _(conj R5(conj(ex_intro _ stop _)(conj _(conj _(conj _ _)))))).
- split;[rewrite C5;exact C4|exact(eq_trans D5(eq_trans D4(eq_trans Dx2(proj2 M))))].
- unfold heap_ptr_at;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J.
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact Cap.
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-G2;exact Ts2.
- exists(Build_record_table 64 52 56 8),[Var Local(strlit "k");Var Local(strlit "v")];split;[exact tx64|reflexivity].
Qed.
(* The runtime layout with its cells pinned to a window [lo0,hi0); stable under heap growth and writes outside the window. *)
Definition rf {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first(lo0 hi0:N):=
exists hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->lo0<=w2n a /\w2n a+8<=hi0.


Lemma rf_step {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first lo0 hi0 stop:
rf s bs pl rows n bo arr tx log builder msg fence first lo0 hi0 ->heap_ptr_at t stop ->aligned 3 stop ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n stop) ->w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo0<=w2n a ->w2n a+8<=hi0 ->memory t a=memory s a) ->
rf t bs pl rows n bo arr tx log builder msg fence first lo0 hi0.
Proof.
intros(hp & old & fresh & warm & Lay & Cells) Stop Al Mono Lim BG TG D B Keep.
exists stop,old,fresh,warm;split;[|exact Cells].
apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Stop Al);try assumption.
- split;[exact(Mono hp(proj1 Lay))|exact Lim].
- intros a C;destruct(Cells a C)as(L & H);exact(Keep a L H).
Qed.
Lemma heap_fold {F}(s:state 64 F) hp hp':heap_ptr_at s hp ->heap_ptr_at s hp' ->hp'=hp.
Proof. unfold heap_ptr_at;intros A B;rewrite A in B;injection B as ->;reflexivity. Qed.






Lemma alloc_step {F}(x:state 64 F) k c bs pl rows n bo arr tx log builder msg fence first lo0 hi0 hp b ls rt v z:
code x=guest_table ->rf x bs pl rows n bo arr tx log builder msg fence first lo0 hi0 ->heap_ptr_at x hp ->
Qz81.entry_call x(strlit "alloc")[Const(n2w c)]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
c<=32 ->
let stop:=heap_next hp(n2w c) in
v=ValWord hp /\w2n hp+c<=w2n stop /\w2n stop<=w2n heap_limit /\
rf(set_var k v(set_locals(locals x)z))bs pl rows n bo arr tx log builder msg fence first lo0 hi0 /\
heap_ptr_at(set_var k v(set_locals(locals x)z))stop /\
(forall j,j<>strlit "heap_ptr" ->FLOOKUP(globals(set_var k v(set_locals(locals x)z)))j=FLOOKUP(globals x)j) /\
code(set_var k v(set_locals(locals x)z))=guest_table /\memaddrs(set_var k v(set_locals(locals x)z))=memaddrs x.
Proof.
intros C Rx Hp(vs & A & Lk & _) Run Cs;cbv zeta.
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in Lk;rewrite C,alloc_lookup_fields in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w c)]))(dec_clock x))in Run.
assert(Hn:has_word c4(strlit "n")(n2w c))by(unfold has_word,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return c4 z(n2w c)v C Hn Run)as(p0 & Pp & Room & Lim & -> & Mem & G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p0))in Pp;pose proof(heap_fold x hp p0 Hp Pp)as ->.
pose proof Rx as(h0 & o0 & f0 & w0 & Lay & _);pose proof(heap_fold x hp h0 Hp(proj1 Lay))as Eh.
assert(Hh:w2n hp<=w2n heap_limit)by(rewrite<-Eh;exact(proj1(proj2(proj2 Lay)))).
specialize(Room Hh);rewrite w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gz:globals z=globals x |+(strlit "heap_ptr",ValWord(heap_next hp(n2w c))))by exact G.
assert(Hz:heap_ptr_at(set_var k(ValWord hp)(set_locals(locals x)z))(heap_next hp(n2w c))).
{ unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w c))));rewrite Gz,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
assert(Go:forall j,j<>strlit "heap_ptr" ->FLOOKUP(globals(set_var k(ValWord hp)(set_locals(locals x)z)))j=FLOOKUP(globals x)j).
{ intros j Nj;change(FLOOKUP(globals z)j=FLOOKUP(globals x)j);rewrite Gz,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
split;[reflexivity|split;[exact Room|split;[exact Lim|split;[|split;[exact Hz|split;[exact Go|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|exact D]]]]]]].
apply(rf_step x _ bs pl rows n bo arr tx log builder msg fence first lo0 hi0 _ Rx Hz);[unfold heap_next;apply aligned_align| |exact Lim| | |exact D|exact B|].
- intros hp' H';pose proof(heap_fold x hp hp' Hp H')as ->;lia.
- apply Go;intro Q;vm_compute in Q;discriminate Q.
- apply Go;intro Q;vm_compute in Q;discriminate Q.
- intros a _ _;change(memory z a=memory x a);rewrite Mem;reflexivity.
Qed.
End Qz1386.

Module Qz1387.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qz1383 Qz1384 Qzdf2 Qz6aa Qz8c5 Qzd65 Qz6a5 Qz8b7.
Import Qz1385 Qz6ac Qzdf7 Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qze77 Qzde Qz17d Qz9d Qz4f5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The runtime layout with each layout cell satisfying an explicit side condition Q. *)
Definition rfq {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first(Q:word 64->Prop):=
exists hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->Q a.
Lemma rfq_R {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first Q:
rfq s bs pl rows n bo arr tx log builder msg fence first Q ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first.
Proof. intros(hp & old & fresh & warm & Lay & _);exists hp,old,fresh,warm;exact Lay. Qed.
Lemma rfq_same {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first Q:
rfq s bs pl rows n bo arr tx log builder msg fence first Q ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Q a ->memory t a=memory s a) ->rfq t bs pl rows n bo arr tx log builder msg fence first Q.
Proof.
intros(hp & old & fresh & warm & Lay & Cells) G D B Keep.
exists hp,old,fresh,warm;split;[|exact Cells].
pose proof Lay as(Hp & Al & Hi & _).
apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay);try assumption.
- unfold heap_ptr_at in *;rewrite G;exact Hp.
- split;[lia|exact Hi].
- rewrite G;reflexivity.
- rewrite G;reflexivity.
- intros a C;exact(Keep a(Cells a C)).
Qed.
(* Calls whose callee is an arithmetic reader keep memory and globals. *)
Lemma reader_call {F}(s t:state 64 F) f args:code s=guest_table ->arithmetic_reader 8 f=true ->
evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\locals t=locals s.
Proof.
intros C Hf E;destruct(ordinary_call_exit f args s t None E Logic.I)as(vs & p & ls & rt & v & u & A & Lk & Run & _ & ->).
rewrite C in Lk;pose proof(arithmetic_reader_sound 8 f Hf vs p ls rt Lk(set_locals ls(dec_clock s))u _ C Run)as Data.
injection Data as Mu Gu;destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption.
exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma charge_lookup:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma charge_call {F}(s t:state 64 F) c ev:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[Const c],s)=(None,t) ->
globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\locals t=locals s /\
forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory t a=memory s a.
Proof.
intros C Ev E;destruct(ordinary_call_exit _ _ s t None E Logic.I)as(vs & p & ls & rt & v & u & A & Lk & Run & _ & ->).
unfold lookup_code in Lk;rewrite C,charge_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(charge_gas_frame st u ev v Ev Run)as(Gu & Mu) end;destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption.
exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma pop_lookup:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma pop_call {F}(s:state 64 F) b ls rt v z ev:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Qz81.entry_call s(strlit "stack_pop")[]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\code z=code s /\forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a.
Proof.
intros C Ev En Run.
pose proof(Qz11ff.lookup_body s _ _ _ _ _ _ _ _ C En pop_lookup)as ->.
pose proof Run as Run';cbn[function_body guestFn_stack_pop body]in Run'.
destruct(returned_decl _ _ _ _ _ _ _ Run')as(sv & _ & Read & _ & _).
destruct(ld1 _ _ sv Read)as(ad & _ & ->).
destruct(stack_pop_frame(set_locals ls(dec_clock s))z ev(match memory s ad with Word w=>w end)v Ev ltac:(change(eval(set_locals ls(dec_clock s))(gas_load(strlit "ev")16)=Some(Val(memory s ad)))in Read;rewrite Read;destruct(memory s ad);reflexivity)Run)as(Gz & _ & Mz).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma u256_lookup:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma u256_call {F}(s t:state 64 F) ka kk kb:code s=guest_table ->FLOOKUP(locals s)kk=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
evaluate(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local ka;Var Local kk],s)=(None,t) ->
globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\locals t=locals s /\
forall a,w2n a+8<=w2n kb \/w2n kb+32<=w2n a ->memory t a=memory s a.
Proof.
intros C Kk Fit E;destruct(ordinary_call_exit _ _ s t None E Logic.I)as(vs & p & ls & rt & v & u & A & Lk & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Kk in A.
destruct(FLOOKUP(locals s)ka)as[va|];cbn in A;[|discriminate A];injection A as <-.
unfold lookup_code in Lk;rewrite C,u256_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Run with evaluate(_,?st)=_=>
assert(P:has_word st output_key kb)by(unfold has_word,output_key;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);
destruct(u256_writes st u kb v C P Fit Run)as(Gu & Mu) end.
destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Definition tstore_side(ev kb:word 64)(a:word 64):Prop:=w2n a+8<=scratchStart /\(w2n a+8<=w2n kb \/w2n kb+32<=w2n a).
(* From the op_tstore activation entry to its set_transient_storage call: the runtime layout (with cells below scratch and apart from
   the key buffer) and all globals are unchanged. *)
Theorem tstore_transient_entry {F}(h y:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz81.entry_call y(strlit "set_transient_storage")args b ls rt ->
rfq(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) /\
mapped(set_locals ls(dec_clock y)) /\globals(set_locals ls(dec_clock y))=globals h.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En.
pose proof(proj1 M)as C;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->tstore_side ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _) Q;subst a;rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[function_body guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(R1:rfq x1 bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb))by(apply(rfq_same h x1 _ _ _ _ _ _ _ _ _ _ _ _ _ Rh G1 D1 B1);intros a _;rewrite M1;reflexivity).
assert(C1':code x1=guest_table)by(rewrite C1;exact C).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(R2:rfq x2 bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb))
by(apply(rfq_same x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ _ R1 G2 D2 B2);intros a Sa;exact(M2 a(Off 16 a ltac:(lia)Sa))).
assert(Cx2:code x2=guest_table)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(R3:rfq x3 bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb))
by(apply(rfq_same x2 x3 _ _ _ _ _ _ _ _ _ _ _ _ _ R2 G3 D3 B3);intros a Sa;exact(M3 a(Off 16 a ltac:(lia)Sa))).
assert(Cx3:code x3=guest_table)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(charge_call x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(R4:rfq x4 bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb))
by(apply(rfq_same x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ _ R3 G4 D4 B4);intros a Sa;exact(M4 a(Off 64 a ltac:(lia)Sa)(Off 184 a ltac:(lia)Sa))).
assert(Cx4:code x4=guest_table)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(u256_call x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(R6:rfq x6 bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb))
by(apply(rfq_same x5 x6 _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same x4 x5 _ _ _ _ _ _ _ _ _ _ _ _ _ R4 eq_refl eq_refl eq_refl(fun a _=>eq_refl))G6 D6 B6);intros a(_ & Sa);exact(M6 a Sa)).
assert(Cx6:code x6=guest_table)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
split;[|split].
- exact(rfq_same x7(set_locals ls(dec_clock x7))_ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same x6 x7 _ _ _ _ _ _ _ _ _ _ _ _ _ R6 eq_refl eq_refl eq_refl(fun a _=>eq_refl))eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
- split;[exact Cx6|exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2(eq_trans D1(proj2 M))))))].
- exact Gx6.
Qed.
Lemma st_lookup:FLOOKUP guest_table(strlit "set_transient_storage")=Some(params(strlit "set_transient_storage"),(function_body guestFn_set_transient_storage,One)).
Proof. vm_compute;reflexivity. Qed.
(* op_tstore activation entry to every journaled call inside its set_transient_storage. *)


(* The explicit remaining membership: the key buffer is apart from every runtime layout cell. *)
Definition key_apart_layout {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first(kb:word 64):=
exists hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n kb \/w2n kb+32<=w2n a.
Lemma key_apart_rfq {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb:
key_apart_layout s bs pl rows n bo arr tx log builder msg fence first kb ->rfq s bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb).
Proof.
intros(hp & old & fresh & warm & Lay & Apart);exists hp,old,fresh,warm;split;[exact Lay|].
intros a Cell;split;[|exact(Apart a Cell)].
pose proof(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a Cell)as Below.
pose proof Lay as(_ & _ & Hi & _);change scratchStart with 2952790016;rewrite limit_val in Hi;lia.
Qed.
End Qz1387.

Module Qz1388.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qzd65.
Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1387 Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qze77 Qzde Qz17d Qz9d Qz4f5.
Import Qz1384 Qz1383 Qz1381 Qz1380 Qzdf2 Qz6aa Qz8c5 Qz6a5 Qz8b7 Qz1385 Qz6ac Qzdf7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma rt_rfq {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->rfq s bs pl rows n bo arr tx log builder msg fence first(fun _=>True).
Proof. intros(hp & old & fresh & warm & Lay);exists hp,old,fresh,warm;split;[exact Lay|intros;exact I]. Qed.
Lemma rt_same {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros R M G D B;exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same s t _ _ _ _ _ _ _ _ _ _ _ _ _(rt_rfq _ _ _ _ _ _ _ _ _ _ _ _ _ R)G D B(fun a _=>ltac:(rewrite M;reflexivity)))). Qed.
(* A direct htab_set/htab_del on the record field key+c (key = ts or bs) passes that field's table as t. *)
Lemma hrow_entry {F}(u:state 64 F) g key base c rest b ls rt:code u=guest_table ->g=strlit "htab_set" \/g=strlit "htab_del" ->
FLOOKUP(globals u)key=Some(ValWord base) ->
Qz81.entry_call u g(panLang.Load One(Op asm.Add[Var Global key;Const(n2w c)])::rest)b ls rt ->
exists tab,has_word(set_locals ls(dec_clock u))(strlit "t")tab /\gas_cell u base c=Word tab.
Proof.
intros C Hg Kb(vs & Args & Lk & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global key;Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad & A & ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as <-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as <-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold gas_cell;exact Mt].
unfold lookup_code in Lk;rewrite C in Lk.
destruct Hg as[-> | ->];
(lazymatch type of Lk with context[FLOOKUP guest_table ?f]=>
let D:=fresh in assert(D:exists ps,FLOOKUP guest_table f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps & D);
pose proof D as D';vm_compute in D';injection D' as <-;rewrite D in Lk end);
destruct(_ && _)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _ <- _;
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr;
repeat match goal with Hr:LIST_REL _ (_::_) _ |- _=>inversion Hr;subst;clear Hr end;
try match goal with Hr:LIST_REL _ [] _ |- _=>inversion Hr;subst;clear Hr end;
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
(* Final step shared by every direct owner-row call. *)
Theorem owner_direct_builder {F}(u:state 64 F) g o row rest b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped u ->runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(builder_end builder tx) ->
g=strlit "htab_set" \/g=strlit "htab_del" ->List.In row(owner_rows o) ->o<>warm_fields ->
Qz81.entry_call u g(panLang.Load One(Op asm.Add[Var Global(match o with block_fields=>strlit "bs" |_=>strlit "ts" end);
Const(n2w(record_offset row))])::rest)b ls rt ->
Qz1380.builder_table_at(set_locals ls(dec_clock u))lo buf.
Proof.
intros M Ru Lo Hi Hg Row Nw En.
pose proof Ru as(h & _ & _ & _ & Py & _ & _ & _ & _ & _ & _ & _ & Bsg & Tsg & _).
assert(Kb:FLOOKUP(globals u)(match o with block_fields=>strlit "bs" |_=>strlit "ts" end)=Some(ValWord(owner_record o bs tx msg)))
by(destruct o;[exact Bsg|exact Tsg|contradiction]).
destruct(hrow_entry u g _ _ _ rest b ls rt(proj1 M)Hg Kb En)as(tab & T & Slot).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,o,row,tab.
split;[exact(rt_same u(set_locals ls(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)|split;[exact Row|split;[exact Slot|split;[exact T|split;[exact Lo|exact Hi]]]]].
Qed.
Lemma seq_head_call {F} rest0(e y:state 64 F) g0 args0 p g args:lreach(Seq(panLang.Call(Some(None,None))g0 args0)rest0)e p y ->calls_here p g args ->
forallb(fun q=>negb(is_call_to g q))(subs rest0)=true ->y=e /\g0=g /\args0=args.
Proof.
intros L Hc Nc;apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(m & _ & L)]].
- rewrite E0 in Hc;cbn[calls_here]in Hc;contradiction.
- destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[calls_here]in Hc;destruct Hc as[-> ->];auto.
- exfalso;exact(ncall_reach _ _ _ _ _ _ Nc L Hc).
Qed.
Definition direct_heads:=[guestFn_get_account_optional;guestFn_get_pre_state_account_optional;guestFn_mark_account_created;guestFn_record_pre_state_read].


Lemma tx8:List.In(Build_record_table 8 20 24 32)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma tx56:List.In(Build_record_table 56 20 24 8)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma tx24:List.In(Build_record_table 24 52 56 32)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma bs72:List.In account_index_table(owner_rows block_fields). Proof. cbn;tauto. Qed.
(* The four functions whose first statement is the owner-row htab_set. *)
Theorem direct_head_rows {F}(e y:state 64 F) d p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
List.In d direct_heads ->mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(builder_end builder tx) ->
lreach(function_body d)e p y ->calls_here p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
Qz81.entry_call y g args b ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros Id M Re Lo Hi L Hc Hg En.
pose proof Hg as Hg0.
unfold direct_heads in Id;cbn[List.In]in Id.
destruct Id as[<-|[<-|[<-|[<-|[]]]]];cbn[function_body guestFn_get_account_optional guestFn_get_pre_state_account_optional
guestFn_mark_account_created guestFn_record_pre_state_read body]in L;
(destruct Hg as[->| ->];destruct(seq_head_call _ e y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En);
first[exact(owner_direct_builder e _ transaction_fields(Build_record_table 8 20 24 32)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 tx8 ltac:(discriminate)En)
|exact(owner_direct_builder e _ transaction_fields(Build_record_table 56 20 24 8)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 tx56 ltac:(discriminate)En)
|exact(owner_direct_builder e _ block_fields account_index_table _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 bs72 ltac:(discriminate)En)
|discriminate].
Qed.
(* get_storage: sk_make keeps the runtime tables, then the owner-row htab_set on ts+24 is the head call. *)
Theorem get_storage_rows {F}(e y:state 64 F) p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(builder_end builder tx) ->
lreach(function_body guestFn_get_storage)e p y ->calls_here p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
Qz81.entry_call y g args b ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Sk Order Lo Hi L Hc Hg En.
pose proof(proj1 M)as C;pose proof Hg as Hg0.
cbn[function_body guestFn_get_storage body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)].
{ rewrite E0 in Hc;cbn[calls_here]in Hc;destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q. }
pose proof(Qz11ff.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
pose proof(rt_same e(set_locals ls1(dec_clock e))_ _ _ _ _ _ _ _ _ _ _ _ Re eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(returning_storage_key_keeps_runtime_tables(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc Run1)as Rz.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & _ & _).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(R1:runtime_message_tables x1 bs pl rows n bo arr tx log builder msg fence first)by exact(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M1:mapped x1)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C)|exact(eq_trans D1(proj2 M))]).
destruct Hg as[->| ->];destruct(seq_head_call _ x1 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(owner_direct_builder x1 _ transaction_fields(Build_record_table 24 52 56 32)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M1 R1 Lo Hi Hg0 tx24 ltac:(discriminate)En).
Qed.
Import Qz101f.
(* A callee run of an arithmetic reader keeps memory and globals. *)
Lemma reader_entry {F}(s z:state 64 F) f args b ls rt r:code s=guest_table ->arithmetic_reader 8 f=true ->
Qz81.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->
memory z=memory s /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\code z=guest_table.
Proof.
intros C Hf(vs & _ & Lk & _) Run;unfold lookup_code in Lk;rewrite C in Lk.
pose proof(arithmetic_reader_sound 8 f Hf vs b ls rt Lk(set_locals ls(dec_clock s))z r C Run)as Data;injection Data as Mz Gz.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
repeat split;try assumption;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Ltac gcontra Hc Hg:=cbn[calls_here]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|contradiction Hc].


(* get_code: two read-only lookups and sk_make precede the owner-row htab_set on ts+40. *)
Theorem get_code_rows {F}(e y:state 64 F) p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(builder_end builder tx) ->
lreach(function_body guestFn_get_code)e p y ->calls_here p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
Qz81.entry_call y g args b ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Sk Order Lo Hi L Hc Hg En.
pose proof(proj1 M)as C;pose proof Hg as Hg0.
cbn[function_body guestFn_get_code body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|].
destruct(reader_entry e z1(strlit "memeq")_ _ _ _ _ C ltac:(vm_compute;reflexivity)En1 Run1)as(M1 & G1 & D1 & B1 & C1).
set(x1:=set_var(strlit "eq")v1(set_locals(locals e)z1))in L.
assert(R1:runtime_message_tables x1 bs pl rows n bo arr tx log builder msg fence first)by exact(rt_same e x1 _ _ _ _ _ _ _ _ _ _ _ _ Re M1 G1 D1 B1).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);
apply lreach_leaf in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E2 with evaluate(If _ ?A _,_)=_=>assert(X2:x2=x1)by exact(ret_if_none x1 x2 _ A eq_refl E2) end.
subst x2.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|].
destruct(reader_entry x1 z3(strlit "htab_get")_ _ _ _ _ C1 ltac:(vm_compute;reflexivity)En3 Run3)as(M3 & G3 & D3 & B3 & C3).
set(x3:=set_var(strlit "w")v3(set_locals(locals x1)z3))in L.
assert(R3:runtime_message_tables x3 bs pl rows n bo arr tx log builder msg fence first)by exact(rt_same x1 x3 _ _ _ _ _ _ _ _ _ _ _ _ R1 M3 G3 D3 B3).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);
apply lreach_leaf in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E4 with evaluate(If _ ?A _,_)=_=>assert(X4:x4=x3)by exact(ret_if_none x3 x4 _ A eq_refl E4) end.
subst x4.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply lreach_leaf in L;[rewrite L in Hc;gcontra Hc Hg|intros ? ? Hq;inversion Hq]. }
destruct(acall_none _ _ _ x3 x5 E5)as(b5 & ls5 & rt5 & v5 & z5 & En5 & Run5 & ->).
assert(C3':code x3=guest_table)by exact C3.
destruct(reader_entry x3 z5(strlit "htab_get")_ _ _ _ _ C3' ltac:(vm_compute;reflexivity)En5 Run5)as(M5 & G5 & D5 & B5 & C5).
set(x5:=set_var(strlit "w")v5(set_locals(locals x3)z5))in L.
assert(R5:runtime_message_tables x5 bs pl rows n bo arr tx log builder msg fence first)by exact(rt_same x3 x5 _ _ _ _ _ _ _ _ _ _ _ _ R3 M5 G5 D5 B5).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);
apply lreach_leaf in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E6 with evaluate(If _ ?A _,_)=_=>assert(X6:x6=x5)by exact(ret_if_none x5 x6 _ A eq_refl E6) end.
subst x6.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b7 & ls7 & rt7 & v7 & z7 & En7 & Run7 & _ & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|].
assert(C5':code x5=guest_table)by exact C5.
pose proof(Qz11ff.lookup_body x5 _ _ _ _ _ _ _ _ C5' En7 sk_lookup)as ->.
assert(Sk5:FLOOKUP(globals x5)sk_key=Some(ValWord(block_key_address bs)))
by(change(FLOOKUP(globals z5)sk_key=Some(ValWord(block_key_address bs)));rewrite G5;change(FLOOKUP(globals z3)sk_key=Some(ValWord(block_key_address bs)));rewrite G3;change(FLOOKUP(globals z1)sk_key=Some(ValWord(block_key_address bs)));rewrite G1;exact Sk).
pose proof(rt_same x5(set_locals ls7(dec_clock x5))_ _ _ _ _ _ _ _ _ _ _ _ R5 eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(returning_storage_key_keeps_runtime_tables(set_locals ls7(dec_clock x5))z7 bs pl rows n bo arr tx log builder msg fence first v7 C5' Sk5 Order Rc Run7)as Rz.
destruct(evaluate_invariants _ _ _ _ Run7)as(D7 & _ & _ & _).
set(x7:=set_var(strlit "k")v7(set_locals(locals x5)z7))in L.
assert(R7:runtime_message_tables x7 bs pl rows n bo arr tx log builder msg fence first)by exact(rt_same z7 x7 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M7:mapped x7).
{ split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run7)C5')|].
change(memaddrs z7=ordinaryDomain);rewrite D7;change(memaddrs z5=ordinaryDomain);rewrite D5;change(memaddrs z3=ordinaryDomain);rewrite D3;
change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M). }
destruct Hg as[->| ->];destruct(seq_head_call _ x7 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(owner_direct_builder x7 _ transaction_fields(Build_record_table 40 52 56 8)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M7 R7 Lo Hi Hg0
ltac:(cbn;tauto)ltac:(discriminate)En).
Qed.
End Qz1388.

Module Qz1389.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qzd65.
Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1387 Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qze77 Qzde Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition hcall(q:prog 64):bool:=match q with panLang.Call _ f _|DecCall _ _ f _ _=>hmem f |_=>false end.
Definition in_list(xs:list funname)(f:funname):bool:=existsb(fun g=>bool_decide(g=f))xs.
(* The 17 functions in message_wrapper's call closure that call an htab family function directly (reflected). *)
Definition wdirect:=List.map strlit["htab_truncate";"jset";"jdel";"state_restore";"record_pre_state_read";"ws_storage_trie";
"get_pre_state_account_optional";"get_account_optional";"get_code";"get_storage";"destroy_storage";"mark_account_created";
"htab_union_into";"warm_address";"warm_storage_key";"op_selfdestruct";"set_delegation"].
Definition callee_of(q:prog 64):option funname:=match q with panLang.Call _ f _|DecCall _ _ f _ _=>Some f |_=>None end.
Definition wrapper_callees:=List.flat_map(fun q=>match callee_of q with Some g=>[g] |None=>[] end)(subs message_wrapper).
Definition wclosure:=Eval vm_compute in call_closure 5000 [] wrapper_callees.
(* Calls to a function with direct htab calls that is not in wdirect are never reached from message_wrapper. *)
Definition far_mark(q:prog 64):bool:=match callee_of q with
| Some f=>negb(hmem f) && negb(in_list wdirect f) && match FLOOKUP guest_table f with Some(_,(bd,_))=>existsb hcall(subs bd) |None=>false end
| None=>false end.
Example obligation_checks:forallb(fun q=>negb(hcall q))(subs message_wrapper)=true /\
forallb(excluded_entry far_mark(in_list wclosure))(functions guestAst)=true /\excludes_site far_mark(in_list wclosure)message_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Per-activation obligation for a direct caller: every htab family call it reaches lands on a builder row or a local table. *)
Definition caller_obl {F}(b:prog 64)(e:state 64 F)(lo buf:word 64):=forall q u f args bd ls rt,lreach b e q u ->calls_here q f args ->In f hfams ->
Qz81.entry_call u f args bd ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock u))lo buf \/local_ready(set_locals ls(dec_clock u))buf.
Definition wrapper_caller_obls {F}(en:state 64 F)(lo buf:word 64):=forall p s g args b ls rt,reached message_wrapper en p s ->calls_here p g args ->
In g wdirect ->Qz81.entry_call s g args b ls rt ->caller_obl b(set_locals ls(dec_clock s))lo buf.
Theorem builder_entries_from_callers {F}(en:state 64 F) lo buf:code en=guest_table ->wrapper_caller_obls en lo buf ->builder_entries en lo buf.
Proof.
intros C W p s f args b ls rt X Hc If En.
destruct obligation_checks as(Nw & Tab & Root).
destruct X as[Lx|(p' & s' & g & args' & b' & ls' & rt' & R' & Hc' & Ng & En' & L)].
- exfalso;pose proof(proj1(forallb_forall _ _)Nw _(lreach_sub _ _ _ _ Lx))as K.
destruct p;cbn[calls_here]in Hc;try contradiction;destruct Hc as[-> _];cbn[hcall]in K;rewrite in_hmem in K by exact If;discriminate K.
- destruct(classic(In g wdirect))as[Ig|Nig];[exact(W p' s' g args' b' ls' rt' R' Hc' Ig En' _ _ _ _ _ _ _ L Hc If En)|exfalso].
pose proof(path_code _ _ C _ _ R')as Cs'.
pose proof(excluded_reach far_mark(in_list wclosure)Tab _ _ _ _ C Root R')as Fm.
pose proof En' as(vs & _ & Lk & _);unfold lookup_code in Lk;rewrite Cs' in Lk.
destruct(FLOOKUP guest_table g)as[[ps[bd sh]]|]eqn:Fg;[|discriminate Lk].
destruct(_ && _)%bool in Lk;[injection Lk as <- _ _|discriminate Lk].
assert(Hb:existsb hcall(subs bd)=true).
{ apply existsb_exists;exists p;split;[exact(lreach_sub _ _ _ _ L)|].
destruct p;cbn[calls_here]in Hc;try contradiction;destruct Hc as[-> _];cbn[hcall];exact(in_hmem _ If). }
destruct p';cbn[calls_here]in Hc';try contradiction;destruct Hc' as[-> _];cbn[far_mark callee_of]in Fm;rewrite Fg,Hb in Fm;
(assert(Hn:hmem g=false)by(destruct(hmem g)eqn:Hm;[exfalso;exact(Ng(hmem_in g Hm))|reflexivity]);
assert(Wn:in_list wdirect g=false)by(destruct(in_list wdirect g)eqn:Wm;[exfalso;apply Nig;unfold in_list in Wm;apply existsb_exists in Wm as(z & Iz & Ez);apply bool_decide_spec in Ez;subst z;exact Iz|reflexivity]);
rewrite Hn,Wn in Fm;discriminate Fm).
Qed.
(* Entry predicates for the discharged callers. *)
Definition row_ready {F}(c:state 64 F)(lo buf:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
mapped c /\runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first /\
w2n(builder_base builder)<=w2n lo /\w2n buf<=w2n(builder_end builder tx) /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) /\storage_key_order bs tx.
Definition jrow_ready {F}(c:state 64 F)(lo buf:word 64):=exists bs pl rows n bo arr tx log builder msg fence first o row tab hp,
mapped c /\runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first /\heap_ptr_at c hp /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals c)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals c)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
has_word c(strlit "t")tab /\List.In row(owner_rows o) /\gas_cell c(owner_record o bs tx msg)(record_offset row)=Word tab /\
w2n(builder_base builder)<=w2n lo /\w2n buf<=w2n(builder_end builder tx).
Definition row_callers:=[guestFn_get_account_optional;guestFn_get_pre_state_account_optional;guestFn_mark_account_created;
guestFn_record_pre_state_read;guestFn_get_storage;guestFn_get_code].
Example caller_body_checks:forallb(fun d=>forallb(fun q=>match callee_of q with
| Some f=>negb(hmem f) || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "htab_del") |None=>true end)(subs(function_body d)))
(row_callers++[guestFn_jset;guestFn_jdel])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma setdel_only {F} d(e u:state 64 F) q f args:List.In d(row_callers++[guestFn_jset;guestFn_jdel]) ->
lreach(function_body d)e q u ->calls_here q f args ->In f hfams ->f=strlit "htab_set" \/f=strlit "htab_del".
Proof.
intros Id L Hc If;pose proof(proj1(forallb_forall _ _)caller_body_checks d Id)as K;cbv beta in K.
pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Q.
destruct q;cbn[calls_here]in Hc;try contradiction;destruct Hc as[-> _];cbn[callee_of]in Q;rewrite in_hmem in Q by exact If;cbn in Q;
(apply orb_true_iff in Q as[Q|Q];apply bool_decide_spec in Q;[left|right];exact Q).
Qed.
Theorem row_caller_obl {F} d(c:state 64 F) lo buf:List.In d row_callers ->row_ready c lo buf ->caller_obl(function_body d)c lo buf.
Proof.
intros Id(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & M & Rc & Lo & Hi & Sk & Order) q u f args bd ls rt L Hc If En;left.
pose proof(setdel_only d c u q f args ltac:(apply in_or_app;left;exact Id)L Hc If)as Hg.
unfold row_callers in Id;cbn[List.In]in Id.
destruct Id as[Id|[Id|[Id|[Id|[Id|[Id|[]]]]]]];subst d.
1-4:refine(direct_head_rows c u _ q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf _ M Rc Lo Hi L Hc Hg En);cbn;tauto.
- exact(get_storage_rows c u q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Rc Sk Order Lo Hi L Hc Hg En).
- exact(get_code_rows c u q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Rc Sk Order Lo Hi L Hc Hg En).
Qed.
Theorem jrow_caller_obl {F} d(c:state 64 F) lo buf:d=guestFn_jset \/d=guestFn_jdel ->jrow_ready c lo buf ->caller_obl(function_body d)c lo buf.
Proof.
intros Id(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & o & row & tab & hp & M & Rc & Hp & Before & After & J & Cap & T & Row & Slot & Lo & Hi)
q u f args bd ls rt L Hc If En;left.
pose proof(setdel_only d c u q f args ltac:(apply in_or_app;right;destruct Id as[-> | ->];cbn;tauto)L Hc If)as Hg.
destruct Id as[-> | ->].
- destruct Hg as[->| ->].
+ exact(jset_row_builder c bs pl rows n bo arr tx log builder msg fence first o row tab hp lo buf M Rc Hp Before After J Cap T Row Slot Lo Hi u q args bd ls rt L Hc En).
+ exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
- destruct Hg as[->| ->].
+ exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
+ exact(jdel_row_builder c bs pl rows n bo arr tx log builder msg fence first o row tab hp lo buf M Rc Hp Before After J Cap T Row Slot Lo Hi u q args bd ls rt L Hc En).
Qed.
Definition row_names:=List.map strlit["get_account_optional";"get_pre_state_account_optional";"mark_account_created";"record_pre_state_read";"get_storage";"get_code"].
Definition jrow_names:=List.map strlit["jset";"jdel"].
Definition remaining_callers:=List.map strlit["htab_truncate";"state_restore";"ws_storage_trie";"destroy_storage";"htab_union_into";
"warm_address";"warm_storage_key";"op_selfdestruct";"set_delegation"].
(* The narrowed certificate writer obligation: the three htab entry premises from per-activation entry facts at the 17 direct callers,
   with the nine not yet discharged callers left explicit. *)
Theorem narrowed_certificate_entries {F}(en:state 64 F) lo buf a:mapped en ->w2n lo<=w2n a ->w2n a+8<=w2n buf ->
(forall p s g args b ls rt,reached message_wrapper en p s ->calls_here p g args ->In g row_names ->Qz81.entry_call s g args b ls rt ->
row_ready(set_locals ls(dec_clock s))lo buf) ->
(forall p s g args b ls rt,reached message_wrapper en p s ->calls_here p g args ->In g jrow_names ->Qz81.entry_call s g args b ls rt ->
jrow_ready(set_locals ls(dec_clock s))lo buf \/caller_obl b(set_locals ls(dec_clock s))lo buf) ->
(forall p s g args b ls rt,reached message_wrapper en p s ->calls_here p g args ->In g remaining_callers ->Qz81.entry_call s g args b ls rt ->
caller_obl b(set_locals ls(dec_clock s))lo buf) ->
htab_entries_apart en a /\htab_set_ready en a /\htab_del_ready en a.
Proof.
intros M Lo Hi Rows Jrows Rest.
apply(builder_entries_ready en lo buf a M);[|exact Lo|exact Hi].
apply(builder_entries_from_callers en lo buf(proj1 M)).
intros p s g args b ls rt R Hc Ig En.
pose proof(path_code _ _(proj1 M)_ _ R)as Cs.
Ltac lk_body Cs En d:=lazymatch type of En with Qz81.entry_call _ ?g _ _ _ _=>
let D:=fresh in assert(D:exists ps rf,FLOOKUP guest_table g=Some(ps,(function_body d,rf)))by(do 2 eexists;vm_compute;reflexivity);
let ps:=fresh in let rf:=fresh in destruct D as(ps & rf & D);pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ Cs En D)as -> end.
unfold wdirect in Ig;cbn[List.map List.In]in Ig.
repeat destruct Ig as[<-|Ig];try contradiction Ig.
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- destruct(Jrows p s _ args b ls rt R Hc ltac:(cbn;tauto)En)as[Jr|Ob];[|exact Ob];lk_body Cs En guestFn_jset;exact(jrow_caller_obl guestFn_jset _ lo buf(or_introl eq_refl)Jr).
- destruct(Jrows p s _ args b ls rt R Hc ltac:(cbn;tauto)En)as[Jr|Ob];[|exact Ob];lk_body Cs En guestFn_jdel;exact(jrow_caller_obl guestFn_jdel _ lo buf(or_intror eq_refl)Jr).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_record_pre_state_read;exact(row_caller_obl guestFn_record_pre_state_read _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_get_pre_state_account_optional;exact(row_caller_obl guestFn_get_pre_state_account_optional _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_account_optional;exact(row_caller_obl guestFn_get_account_optional _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_code;exact(row_caller_obl guestFn_get_code _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_storage;exact(row_caller_obl guestFn_get_storage _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_mark_account_created;exact(row_caller_obl guestFn_mark_account_created _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
Qed.

(* Bridge: an owner_jcall caller state gives jrow_ready at the journaled callee entry. *)
End Qz1389.

Module Qz138a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1387 Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Lemma theword_cell {F}(s:state 64 F) a b tab:memory s a=Word tab ->theWord(memory s a)=theWord(memory s b) ->memory s b=Word tab.
Proof. intros A E;rewrite A in E;cbn in E;destruct(memory s b)as[w];cbn in E;rewrite E;reflexivity. Qed.
Lemma warm152:List.In(Build_record_table 152 20 24 4)(owner_rows warm_fields). Proof. cbn;tauto. Qed.
Lemma warm160:List.In(Build_record_table 160 52 56 4)(owner_rows warm_fields). Proof. cbn;tauto. Qed.
(* An htab call on the frame's inherited warm table ev+168 / ev+176 lands on the message access row msg+152 / msg+160. *)
Theorem warm_builder {F}(u:state 64 F) g c row ev rest b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped u ->runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(builder_end builder tx) ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->child_message_links u ev msg ->
(c,row)=(168,Build_record_table 152 20 24 4) \/(c,row)=(176,Build_record_table 160 52 56 4) ->
g=strlit "htab_set" \/g=strlit "htab_del" ->
Qz81.entry_call u g(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w c)])::rest)b ls rt ->
Qz1380.builder_table_at(set_locals ls(dec_clock u))lo buf.
Proof.
intros M Ru Lo Hi Ev Links Cr Hg En.
destruct(hrow_entry u g _ ev c rest b ls rt(proj1 M)Hg Ev En)as(tab & T & Slot).
destruct Links as(L1 & L2).
assert(Row:List.In row(owner_rows warm_fields) /\gas_cell u(owner_record warm_fields bs tx msg)(record_offset row)=Word tab).
{ unfold gas_cell in *;destruct Cr as[Cr|Cr];injection Cr as -> ->;split;[exact warm152| |exact warm160|];cbn[owner_record record_offset].
- exact(theword_cell u _ _ tab Slot L1).
- exact(theword_cell u _ _ tab Slot L2). }
destruct Row as(Row & Cell).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,warm_fields,row,tab.
split;[exact(rt_same u(set_locals ls(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)|].
split;[exact Row|split;[exact Cell|split;[exact T|split;[exact Lo|exact Hi]]]].
Qed.


(* warm_address: the inherited address warm table ev+168. *)
Theorem warm_address_rows {F}(e y:state 64 F) p g args b ls rt ev bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->child_message_links e ev msg ->
w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(builder_end builder tx) ->
lreach(function_body guestFn_warm_address)e p y ->calls_here p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
Qz81.entry_call y g args b ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Ev Links Lo Hi L Hc Hg En;pose proof Hg as Hg0.
cbn[function_body guestFn_warm_address body]in L.
destruct Hg as[->| ->];destruct(seq_head_call _ e y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(warm_builder e _ 168(Build_record_table 152 20 24 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Ev Links(or_introl eq_refl)Hg0 En).
Qed.
Lemma wsk_lookup:FLOOKUP guest_table(strlit "sk_make")=Some(params(strlit "sk_make"),(function_body guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.
(* warm_storage_key: sk_make writes only the key buffer below tx; the inherited storage warm table ev+176 is then the head call. *)
Theorem warm_storage_key_rows {F}(e y:state 64 F) p g args b ls rt ev bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->child_message_links e ev msg ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(builder_end builder tx) ->
lreach(function_body guestFn_warm_storage_key)e p y ->calls_here p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
Qz81.entry_call y g args b ls rt ->Qz1380.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Ev Fr Links Sk Order Lo Hi L Hc Hg En;pose proof Hg as Hg0;pose proof(proj1 M)as C.
cbn[function_body guestFn_warm_storage_key body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)].
{ rewrite E0 in Hc;cbn[calls_here]in Hc;destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q. }
pose proof(Qz11ff.lookup_body e _ _ _ _ _ _ _ _ C En1 wsk_lookup)as ->.
pose proof(rt_same e(set_locals ls1(dec_clock e))_ _ _ _ _ _ _ _ _ _ _ _ Re eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(returning_storage_key_keeps_runtime_tables(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc Run1)as Rz.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run1)as(Gz & Uz).
destruct(evaluate_invariants _ _ _ _ Run1)as(Dz & _ & _ & _).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(R1:runtime_message_tables x1 bs pl rows n bo arr tx log builder msg fence first)by exact(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M1:mapped x1)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C)|exact(eq_trans Dz(proj2 M))]).
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite Gz;exact Ev).
pose proof Re as(h & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
destruct Order as(KL & KH).
assert(Lw:forall k,k<=184 ->w2n(block_key_address bs)+52<=w2n(ev+n2w k)%w)
by(intros k K;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);unfold heap_ptr_at in Py;rewrite limit_val in Hy;change scratchStart with 2952790016 in EvLo;lia).
assert(Lm:forall k,k<=176 ->w2n(block_key_address bs)+52<=w2n(msg+n2w k)%w)
by(intros k K;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia).
assert(Links1:child_message_links x1 ev msg).
{ destruct Links as(L1 & L2);unfold child_message_links,load_table in *;change(memory x1)with(memory z1).
rewrite !Uz by(right;first[apply Lw;lia|apply Lm;lia]);split;assumption. }
destruct Hg as[->| ->];destruct(seq_head_call _ x1 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(warm_builder x1 _ 176(Build_record_table 160 52 56 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M1 R1 Lo Hi Ev1 Links1(or_intror eq_refl)Hg0 En).
Qed.
Definition warm_ready {F}(c:state 64 F)(lo buf:word 64):=exists ev bs pl rows n bo arr tx log builder msg fence first,
mapped c /\runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) /\frame_record ev /\child_message_links c ev msg /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) /\storage_key_order bs tx /\
w2n(builder_base builder)<=w2n lo /\w2n buf<=w2n(builder_end builder tx).








(* Narrowed certificate obligation with the inherited warm rows discharged: seven callers remain explicit. *)
End Qz138a.

Module Qz138b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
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
Import extra.
Import words alignment.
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
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qz1383 Qz1384 Qzdf2 Qz6aa Qz8c5 Qzd65 Qz6a5 Qz8b7.
Import Qz1385 Qz6ac Qzdf7 Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f Qz4f5.
Import Qz1386 Qz17c Qz6ad Qzd56 Qzd54.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Example sys_keeps_journal:keeps_key(strlit "journal")after_init_name sys_body=true /\keeps_key(strlit "journal_cap")after_init_name sys_body=true /\
keeps_key sk_key after_init_name sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* At the system transaction the journal, its capacity and the storage-key buffer are installed, and every state
   reached inside the system transaction keeps them. *)
Theorem sys_journal_globals input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists key log bo,w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\
forall p u,reached sys_body sys p u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros D start Sys Time U P.
destruct(initialized_journal_before_output input ctxt s0 k sys lower D Sys Time U P)as(key & log & bo & Sk & J & Cap & Bo & Gap & Hi).
exists key,log,bo;split;[exact Gap|split;[exact Hi|split;[exact Bo|]]].
intros p u R.
assert(C:code sys=guest_table)by exact(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys).
destruct journal_globals_fixed as[(_ & Jall)(_ & Call)].
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Tall & _).
destruct sys_keeps_journal as(Js & Cs & Ks).
rewrite(proj2(reached_keeps_key _ _ Jall _ _ _ _ C Js R)),(proj2(reached_keeps_key _ _ Call _ _ _ _ C Cs R)),(proj2(reached_keeps_key _ _ Tall _ _ _ _ C Ks R)).
auto.
Qed.
Import Qz876 Qzcca Qz8f2.
Example sys_cut_checks:before_cut tail_marker system_packet_site safe_before_init sys_body=false /\
keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true /\forallb(Qz17c.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\
keeps_key(strlit "bs")after_init_name sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem sys_key_address input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body sys ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\
forall p u,reached sys_body sys p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)).
Proof.
intros D start Sys.
assert(C:code(set_clock k s0)=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct sys_cut_checks as(Bad & Kt & Ball & Ks).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Sys)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs & Bs & Sk).
pose proof(path_code _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_ & _ & _ & _ & Kst & Tall & _).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs))by(rewrite(proj2(reached_keeps_key _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs).
assert(Ssys:FLOOKUP(globals sys)sk_key=Some(ValWord(block_key_address bs)))by(rewrite(proj2(reached_keeps_key _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk).
exists bs;split;[exact Bsys|intros p u R].
pose proof(path_code _ _ C _ _ Sys)as Cs.
destruct sys_keeps_journal as(_ & _ & Kk).
rewrite(proj2(reached_keeps_key _ _ Ball _ _ _ _ Cs Ks R)),(proj2(reached_keeps_key _ _ Tall _ _ _ _ Cs Kk R));auto.
Qed.
(* With the system-transaction globals, storage_key_order gives the block record before the journal. *)
Lemma journal_after_block(bs tx key log:word 64):storage_key_order bs tx ->key=block_key_address bs ->w2n key+64<=w2n log ->w2n bs+80<=w2n log.
Proof. intros(Lo & _) -> Gap;lia. Qed.
Theorem sys_journal_premises input ctxt s0 k sys lower bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->storage_key_order bs tx ->
exists log bo,w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n bo /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\
forall p u,reached sys_body sys p u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start Sys Time U P Bs Order.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log & bo & Gap & Hi & Bo & G).
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs' & Bs' & K).
rewrite Bs in Bs';injection Bs' as <-.
assert(Key:key=block_key_address bs).
{ destruct(G _ _(reached_root _ _))as(_ & _ & S1);destruct(K _ _(reached_root _ _))as(_ & S2);rewrite S1 in S2;injection S2 as ->;reflexivity. }
exists log,bo;split;[exact(journal_after_block bs tx key log Order Key Gap)|split;[exact Hi|split;[exact Bo|]]].
intros p u R;destruct(G p u R)as(J & C & _);destruct(K p u R)as(B & S);auto.
Qed.
End Qz138b.

Module Qz138c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qzdf Qz42.
Open Scope N_scope.

Import Qze0 Qz5f3.
Fixpoint normal_tail_target (mark:prog 64->bool) (keys:list mlstring) (p:prog 64) : option (prog 64) :=
if mark p then Some p else match p with
| Dec k _ _ b | DecCall k _ _ _ b =>
if existsb (fun x=>bool_decide(x=k)) keys then None else normal_tail_target mark keys b
| Seq a b=>if ordinary_with_bytes a && forallb (fun x=>framed x a) keys
then normal_tail_target mark keys b else None
| _=>None end.
Lemma normal_tail_path {F} mark keys p target : normal_tail_target mark keys p=Some target ->
forall (root:prog 64) (start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ same_slots keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn [normal_tail_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate].
destruct (bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
pose proof (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) as R.
destruct (IHp Q _ _ _ _ _ R Tail) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H);exact (unshadowed keys m st st val Keys k H).
- destruct (_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as [No Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] z] eqn:A.
+ injection E as -> ->;exfalso;exact (byte_flow_sound p1 No _ _ _ A).
+ pose proof (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) as R.
destruct (IHp2 Q _ _ _ _ _ R E) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H).
apply forallb_forall with (x:=k) in Fr;[exact (framed_sound _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock st=?0) eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T].
apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [r endst] eqn:Tail;injection E as -> _.
assert (Called:entry_call st m0 l b ls rt) by (exists vs;auto).
pose proof (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) as R.
destruct (IHp Q _ _ _ _ _ R Tail) as (u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite (Slots k H);eapply unshadowed; eassumption.
Qed.
End Qz138c.

Module Qz138d.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz54 Qze1 Qz2e9 Qz55 Qz199 Qz138c Qz37f Qzd7f Qzfc Qzd4.
Definition evm_key_name:=strlit "evm_key_buf".
Definition evm_key_site(p:prog 64):=match p with Seq(Call(Some(Some(Global,g),None)) _ _) _=>bool_decide(g=evm_key_name)|_=>false end.
Definition evm_key_tail:=Seq(allocate_global_bytes evm_key_name 32)(Seq(allocate_global_bytes(strlit "pre_hdr_buf")96)(panLang.Return(panLang.Const(n2w 0)))).
Lemma evm_key_prefix_checked:normal_tail_target evm_key_site [](function_body guestFn_evm_init)=Some evm_key_tail /\marked_check checkpoint_env [](before_mark evm_key_site(function_body guestFn_evm_init))=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem evm_initializer_installs_key {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)evm_key_name=Some(ValWord key) /\heap_ptr_at t hp /\
w2n key+32+96<=w2n hp<=w2n heap_limit.
Proof.
intros M A Run;destruct evm_key_prefix_checked as(Checked & Good).
destruct(normal_tail_path _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(marked_check_sound checkpoint_env checkpoint_env_sound _ [] Good s c None M A (fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returning_sequence (allocate_global_bytes evm_key_name 32) _ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(allocate_global_layout u b evm_key_name 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=heap_next key(n2w 32))in *.
destruct(returning_sequence (allocate_global_bytes(strlit "pre_hdr_buf")96) _ b last ret eq_refl Rest)as(y & Header & End).
assert(P:heap_ptr_at b next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists key,(heap_next next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |lia].
- change(FLOOKUP(globals(state_frame t))evm_key_name=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)evm_key_name=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(heap_ptr_at(state_frame t)(heap_next next(n2w 96)));rewrite Exit;change(heap_ptr_at y(heap_next next(n2w 96)));unfold heap_ptr_at;rewrite G',!FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz138d.

Module Qz138e.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz77f.
Import Qz138d Qz54.
Definition key_after_init_calls(f:funname):=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "evm_init")).
Definition storage_origin_marker(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "htab_new")|Call _ f _=>bool_decide(f=strlit "state_fresh_tx")||bool_decide(f=strlit "htab_new")|_=>false end.
Definition key_startup_callees(f:funname):=existsb(fun k=>bool_decide(f=k))(List.map strlit["alloc";"blake2_init";"bls_consts_init";"bls_g1_accel_init";"bls_lib_init";"bls_precompiles_init";"bn254_accel_init";"bn254_accel_modmul";"bn254_init";"evm_init";"fp2_accel_init";"fp_accel_init";"fq_mul";"fq_neg";"header_init";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"keccak_init";"mem_init";"memcpy";"memzero";"mpt_init";"ripemd160_init";"secp256k1_init";"secp_accel_init_block";"sha256_init";"ssz_init";"trap_with";"u256_lt";"u256_is_zero";"u256_sub";"u256_ws_init"]).
Fixpoint past_calls(n:nat)(p:prog 64):prog 64:=match n,p with S j,Seq _ b=>past_calls j b|_,_=>p end.
Definition after_key_startup:=past_calls 13 (function_body guestFn_main).
Definition evm_start:=discard "evm_init" [].
Example evm_startup_checks:
forallb(excluded_entry storage_origin_marker key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry storage_origin_marker writer_family)(functions guestAst)=true /\
forallb(entry_ok evm_key_name key_after_init_calls)(functions guestAst)=true /\keeps_key evm_key_name key_after_init_calls after_key_startup=true /\
excludes_site calls_mem_init no_main_calls after_key_startup=true /\check_marks [] after_key_startup=true /\writes_other_heap after_key_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma evm_start_global {F}(s t:state 64 F):
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)evm_key_name=Some(ValWord key) /\heap_ptr_at t hp /\w2n key+128<=w2n hp<=w2n heap_limit.
Proof.
intros M A Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "evm_init")=Some([],(function_body guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(evm_initializer_installs_key(set_locals ls(dec_clock s))z v M A Ev)as(key & hp & B & Al & K & P & Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
Theorem evm_key_after_startup {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->storage_origin_marker p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ storage_origin_marker Obs Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.
End Qz138e.

Module Qz138f.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz77f.
Import Qz138d Qz54.
Import Qz138e Qz4.
Definition key_startup_actions:=List.map(fun f=>discard f [])["sha256_init";"keccak_init";"ssz_init";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init"].
Definition key_spine(xs:list(prog 64)):=List.fold_right (@Seq 64)(Seq evm_start after_key_startup)xs.
Lemma key_action_before {F} p q(e u:state 64 F)target:
code e=guest_table ->excludes_site storage_origin_marker key_startup_callees p=true ->storage_origin_marker target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 evm_startup_checks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Definition key_startup_state {F}(en:state 64 F)xs:=List.fold_left(fun (s:state 64 F)(p:prog 64)=>snd(evaluate(p,s)))xs en.
Lemma key_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site storage_origin_marker key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->storage_origin_marker p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_key_after_startup e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Definition installed_evm_key_state {F}(start:state 64 F):=key_startup_state(set_locals FEMPTY(dec_clock start))(first_initializer::List.app key_startup_actions [evm_start]).
Theorem initialized_storage_key_buffer {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->storage_origin_marker p=true ->reached Qz1e.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(key_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qz138f.

Module Qz1390.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz102b Qz1030 Qz65a Qz673 Qz658.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz102f Qz102d.
Import Qz54 Qz10e4.
Import Qz10e3 Qz110b Qz111f Qz1180 Qz114d Qz116d Qz1104 Qz189 Qz107e Qz8f2 Qz44f.
Import Parameters.
Definition block_catalog_views {F}(s:state 64 F)hp bs segments records zones:=
(forall items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->
forall r,List.In r items ->catalog_separates_table segments records zones r) /\
(forall r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
instance_ready s hp r ->catalog_separates_table segments records zones r).

Lemma instance_segment_after_header {F}(s:state 64 F)hp r:
instance_ready s hp r ->forall b len,instance_segments r b len ->w2n(table_address r)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Shape)b len Segment.
assert(L:exists pos,insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(table_bytes r)(table_stride r)(array_capacity(table_arrays_at r))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem prepared_block_catalog {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n arr ->
prepared_block_tables s bs pl rows n bo arr ->
exists hp directory last buf,
let parts:=directory_segments directory last hp in
catalog_directory s hp directory parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_address_floor directory (fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
block_catalog_views s hp bs parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)bs 80 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)buf 64 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)(block_key_address bs)52 /\
forall cell,w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd (hp & log & directory & buf & items & H & Journal & Buf & Built & Place & Fit & Rows & Group & Unique & Bounds).
destruct(initialized_empty_account_directory s directory buf hp Built ltac:(lia))as(last & Name & Index & Gap & After & Empty).
set(parts:=directory_segments directory last hp).
assert(Located:88<=w2n directory /\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->catalog_protected_region parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+ intros b len (L & S & E & _);auto.
+ split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+ split.
* intros old B R;destruct(bound_instance_list_unique s hp hp bs _ items old Rows B
(fun r In=>proj1(proj1 Group r In)) R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
assert(S:withdrawal_block_regions bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,directory_segments,segment_apart in *;destruct A;repeat split;try lia.
* intros r Global Ready b len Segment;apply Protected.
assert(Addr:table_address r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(table_address r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(instance_segment_after_header s hp r Ready b len Segment)as Earlier.
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+ split.
* apply Protected;unfold parts,directory_segments,sourceBase in *;repeat split;lia.
* split.
-- apply Protected;unfold parts,directory_segments;repeat split;lia.
-- split.
++ apply Protected;unfold parts,directory_segments;unfold sourceBase in Low;repeat split;lia.
++ intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n sponge_frontier)with 2701132496 in Floor.
unfold parts,directory_segments,sourceBase in *;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.
End Qz1390.

Module Qz1391.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz10e3 Qz1390 Qz10e0 Qzd5d Qz111f Qzc0c Qz10e4 Qzed2 Qz107e Qzd63 Qz4a Qzc08 Qzc09 Qzd5b Qz10e1 Qzc06 Qz378 Qzd64 Qz54 Qz8de Qz159 Qz6aa Qz6a5 Qz6a4 Qz670 Qz184 Qzd4.
Open Scope N_scope.

Definition block_words_frame {F}(s t:state 64 F)(hp bs:word64):=
forall a,88<=w2n a ->w2n a+8<=w2n hp ->
w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->memory t a=memory s a.

Local Lemma keep_index_instance {F}(s t:state 64 F)hp top bs r:
instance_ready s hp r ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
block_words_frame s t hp bs ->apart_from(fun b len=>b=bs /\len=80)r ->instance_ready t top r.
Proof.
intros R Grow Dom Byte Keep Apart.
pose proof R as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content Grow Width eq_refl Dom Byte _).
intros b n a S (Lo & Hi).
pose proof(instance_span s hp r b n R S)as(Lower & End).
pose proof(Apart bs 80 b n (conj eq_refl eq_refl) S)as Away.
unfold segment_apart in Away;unfold sourceBase in Base;apply Keep;lia.
Qed.

Section BlockTables.
Context {F:Type}.
Variables (s t:state 64 F)(hp top bs:word64).
Hypothesis Grow:w2n hp<=w2n top.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byte:be t=be s.
Hypothesis Keep:block_words_frame s t hp bs.
Hypothesis Header:88<=w2n bs /\w2n bs+80<=w2n hp.
Hypothesis BuilderIndex:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false).

Local Lemma keep_block_slots items:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items.
Proof.
intros Rows.
set(plan:=block_rows++[account_index_table])in *.
assert(Slots:forall row,List.In row plan ->record_offset row<=48 \/record_offset row=72).
{ unfold plan;intros row H;cbn[block_rows account_index_table List.app List.In]in H.
repeat destruct H as[<-|H];try (left;reflexivity);try (left;vm_compute;discriminate);try (right;reflexivity);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs ((D & Slot) & Width & Stride) Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)].
split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Slot| | |]].
all:specialize(Slots spec(or_introl eq_refl));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros q In;apply Slots;now right.
Qed.

Local Lemma index_outside_block r items:
apart_from(builder_protected_segments bs hp items)r ->
apart_from(fun b len=>b=bs /\len=80)r.
Proof.
intros A b len c k (-> & ->) S.
pose proof(A(n2w 88)(w2n bs+80-88)c k (or_introl(conj eq_refl eq_refl)) S)as H.
unfold segment_apart in H|-*;change(w2n(n2w 88:word 64))with 88 in H.
pose proof(proj1 Header)as Low;destruct H;[left|right];lia.
Qed.
Theorem framed_indexed_block_tables pl rows n bo arr:
heap_ptr_at s hp ->heap_ptr_at t top ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
indexed_block_tables s bs pl rows n bo arr ->indexed_block_tables t bs pl rows n bo arr.
Proof.
intros H P J K (h & log & buf & items & r & Old & Journal & Buffer & Align & Arr & Fit & Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch).
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ exact(keep_block_slots items Rows). }
assert(G:instance_group t top(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp top _ items Group Grow Dom Byte).
intros q b len a In S (Lo & Hi).
pose proof(instance_span s hp q b len (proj1(proj1 Group q In)) S)as(Lower & End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
assert(Seg:buffer_block_regions bs pl rows n log bo arr buf bs 80)by(left;auto).
pose proof(proj2(proj1 Group q In)bs 80 b len Seg S)as A.
unfold segment_apart in A;unfold sourceBase in Min;apply Keep;lia. }
exists top,log,buf,items,r;split;[exact P|split;[now rewrite J|split;[now rewrite K|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact B|split;[exact G|split;[exact ND|split]]]]]].
- intros b len Seen;specialize(Bounds b len Seen);lia.
- split;[now rewrite BuilderIndex|].
split;[exact Width|split;[exact Order|split;[exact(keep_index_instance s t hp top bs r Ready Grow Dom Byte Keep (index_outside_block r _ Apart))|split;[|exact Scratch]]]].
intros b len c k [Prefix|[(-> & ->)|Peer]] Segment.
+ exact(Apart b len c k (or_introl Prefix) Segment).
+ right;pose proof(instance_span s hp r c k Ready Segment)as(_ & End);lia.
+ exact(Apart b len c k (or_intror(or_intror Peer)) Segment).
Qed.

Theorem framed_block_catalog_views pl rows n bo arr segments records zones:
heap_ptr_at s hp ->indexed_block_tables s bs pl rows n bo arr ->block_catalog_views s hp bs segments records zones ->
block_catalog_views t top bs segments records zones.
Proof.
intros H (h & log & buf & rows0 & r & Old & Journal & Buffer & Align & Arr & Fit & Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
(Peers & IndexView).
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])rows0)
by(exact(keep_block_slots rows0 Rows)).
assert(R:forall q,List.In q rows0 ->instance_ready s hp q)by(intros q In;exact(proj1(proj1 Group q In))).
assert(ReadyTop:forall q,List.In q rows0 ->instance_ready t top q).
{ intros q In;apply(keep_index_instance s t hp top bs q (R q In)Grow Dom Byte Keep).
intros b len d size (-> & ->) S;apply(proj2(proj1 Group q In)bs 80 d size);[left;auto|exact S]. }
split.
- intros other B' R' q In.
assert(Same:other=rows0).
{ exact(bound_instance_list_unique t top top bs _ other rows0 B' B R'
ReadyTop). }
subst other;exact(Peers rows0 Rows R q In).
- intros q Name Q.
assert(Same:q=r).
{ apply(reusable_address_unique t top top q r (fresh_instance_is_reusable t top q Q)
(fresh_instance_is_reusable t top r (keep_index_instance s t hp top bs r Ready Grow Dom Byte Keep (index_outside_block r _ Apart)))).
rewrite BuilderIndex,Index in Name;injection Name as Address;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End BlockTables.

Lemma older_indexed_block_tables {F}(s t:state 64 F)hp top bs:
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
88<=w2n bs /\w2n bs+80<=w2n hp ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
forall pl rows n bo arr,heap_ptr_at s hp ->heap_ptr_at t top ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
indexed_block_tables s bs pl rows n bo arr ->indexed_block_tables t bs pl rows n bo arr.
Proof.
intros Grow D B Keep;apply(framed_indexed_block_tables s t hp top bs Grow D B).
intros a L U _;exact(Keep a L U).
Qed.
Lemma older_block_catalog_views {F}(s t:state 64 F)hp top bs:
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
88<=w2n bs /\w2n bs+80<=w2n hp ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
forall pl rows n bo arr segments records zones,
heap_ptr_at s hp ->indexed_block_tables s bs pl rows n bo arr ->block_catalog_views s hp bs segments records zones ->
block_catalog_views t top bs segments records zones.
Proof.
intros Grow D B Keep;apply(framed_block_catalog_views s t hp top bs Grow D B).
intros a L U _;exact(Keep a L U).
Qed.
End Qz1391.

Module Qz1392.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1e Qz18 Qz2ac Qz1c2 Qzd1c Qz1c7 Qz383 Qz1c Qz54 Qz173 Qz679 Qz628 Qzce0 Qz8b8 Qz890 Qz71f Qz8f Qzf Qz10 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section TransactionTrace.
Context {F:Type}.
Variable invariant:state 64 F->Prop.
Hypothesis frame_closed:forall s t,state_frame t=state_frame s ->invariant s ->invariant t.
Variable start:state 64 F.
Variable lower:N.
Hypothesis decoder_returns:forall s t ret,
reached Qz1e.entry_call start tx_decoder_body s ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->invariant s ->invariant t.
Hypothesis transaction_returns:forall s t ret,
reached Qz1e.entry_call start tx_body s ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->invariant s ->invariant t.

Lemma transaction_local_frame (s t:state 64 F) k e:
evaluate(Assign Local k e,s)=(None,t) ->state_frame t=state_frame s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate].
intros [= <-];reflexivity.
Qed.

Lemma transaction_continuation_invariant (s t:state 64 F):
mapped start ->reached Qz1e.entry_call start tx_cont s ->
evaluate(tx_cont,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Table;destruct(seq_done _ _ _ _ Run)as(u & First & Rest).
rewrite evaluate_eqn in First;injection First as <-.
destruct(seq_done _ _ _ _ Rest)as(v & Call & More).
destruct(seq_done _ _ _ _ More)as(w & Sk & Advance);rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Visit:reached Qz1e.entry_call start tx_call s)by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
assert(NZ:clock s<>0)by(exact(returned_discard_has_clock _ _ _ _ Call)).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(R:reached Qz1e.entry_call start tx_body en)by(eapply reached_child;[exact Visit|apply called_run with(rt:=rt);exists vs;auto]).
pose proof(evaluate_clock _ _ _ _ Advance)as C;change(clock t<=clock z)in C.
pose proof(transaction_returns _ _ _ R Body ltac:(lia) (frame_closed s en eq_refl Table))as Z.
apply(frame_closed _ _ (transaction_local_frame _ _ _ _ Advance)).
refine(frame_closed z _ _ Z);reflexivity.
Qed.
Lemma transaction_iteration_invariant (s t:state 64 F):
mapped start ->
reached Qz1e.entry_call start tx_iteration s ->evaluate(tx_iteration,s)=(None,t) ->
lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Tab;pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold tx_iteration in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(tx_decoder_body,en))as[[r|]z]eqn:Decode;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(tx_cont,?st)]=>set(cont:=st)in * end.
destruct(evaluate(tx_cont,cont))as[o last]eqn:Tail;injection Run as -> <-.
assert(Entry:Qz81.entry_call s(strlit "decode_transaction")decode_args tx_decoder_body ls rt)
by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]).
assert(D:reached Qz1e.entry_call start tx_decoder_body en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Entry]).
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh,Rt.
assert(C:reached Qz1e.entry_call start tx_cont cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
change(lower<=clock last)in Cut.
pose proof(evaluate_clock _ _ _ _ Tail)as C1;change(clock last<=clock z)in C1.
pose proof(evaluate_clock _ _ _ _ Decode)as C2.
pose proof(decoder_returns en z _ D Decode ltac:(lia) (frame_closed s en eq_refl Tab))as Tz.
pose proof(transaction_continuation_invariant cont last M C Tail Cut (frame_closed z cont eq_refl Tz))as Tl.
refine(frame_closed last _ _ Tl);reflexivity.
Qed.

Lemma transaction_trace_invariant (s t:state 64 F)ds js:
mapped start ->block_transactions s t ds js ->reached Qz1e.entry_call start tx_loop s ->
lower<=clock t ->invariant s ->invariant t.
Proof.
intros M Trace;induction Trace;intros At Cut Head;[exact Head|].
match goal with G:enters_loop _ _=true,R:evaluate(tx_iteration,dec_clock s)=(None,u),
T:block_transactions u t _ _ |- _=>
destruct(loop_enters_children _ _ _ _ At G R)as(Iter & Next);
pose proof(transaction_trace_clock _ _ _ _ T)as C;
apply IHTrace;[exact Next|exact Cut|];
exact(transaction_iteration_invariant (dec_clock s) u M Iter R ltac:(lia)
(frame_closed s (dec_clock s) eq_refl Head))end.
Qed.

Theorem transaction_loop_invariant (s t:state 64 F):
mapped start ->reached Qz1e.entry_call start tx_loop s ->
evaluate(tx_loop,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Head;destruct(source_work_total statement_steps tx_loop s)as(k & K).
destruct(proj2(tx_loop_run _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) Run K)eq_refl)as(ds & js & Trace & _).
exact(transaction_trace_invariant s t ds js M Trace At Cut Head).
Qed.
End TransactionTrace.
End Qz1392.

Module Qz1393.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Definition decoder_catalog_names:=Eval vm_compute in call_closure 5000 [] [strlit "decode_transaction"].
Definition decoder_catalog_callee f:=existsb(fun k=>bool_decide(k=f))decoder_catalog_names.
Definition decoder_catalog_globals:=[strlit "bs";strlit "bo";sk_key;strlit "journal";strlit "journal_cap";
strlit "bal_key_buf";strlit "bal_accounts";builder_index_name false].
Example checked_decoder_catalog_globals:
forallb(fun k=>forallb(Qz17c.entry_ok k decoder_catalog_callee)(functions guestAst) &&
keeps_key k decoder_catalog_callee tx_decoder_body)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Theorem decoder_catalog_older {F}(start s t:state 64 F)lower v hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->reached Qz1e.entry_call start tx_decoder_body s ->
heap_ptr_at s hp ->88<=w2n hp ->evaluate(tx_decoder_body,s)=(Some(panSem.Return v),t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top /\w2n top<=w2n heap_limit /\older_words s t hp /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B U P Cut At H Low Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ refine(paired_source_arena decoder_entry_observer start s tx_decoder_body lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base & fp & sp & (Heap & Fp & Sp) & Order).
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
assert(Ptr:arena_pointers s hp fp sp)by(exact(conj H(conj Fp Sp))).
assert(Word:forall a,w2n a+8<=w2n hp ->
exists top,arena_pointers t top fp sp /\ordered_arenas top fp sp /\w2n hp+400<=w2n top /\memory t a=memory s a)
by(intros a Fit;exact(decoder_prior_word s t hp fp sp v a Ms Ptr Order Fit Run)).
assert(Spare:w2n(n2w 0:word 64)+8<=w2n hp)by(change(w2n(n2w 0:word 64))with 0;lia).
destruct(Word(n2w 0)Spare)as(top & Post & Ord & Grow & _).
assert(Top:w2n top<=w2n heap_limit).
{ change(w2n top<=scratchStart);exact(proj1(proj2 Ord)). }
exists top;split;[exact(proj1 Post)|split;[lia|split;[exact Top|split]]].
- intros a _ Fit;destruct(Word a Fit)as(other & _ & _ & _ & W);exact W.
- intros k In;pose proof checked_decoder_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys k In);apply Bool.andb_true_iff in Keys as(C & K).
exact(run_keeps_key _ _ C (tx_decoder_body,s)(proj1 Ms)K _ _ Run).
Qed.

Import Qz116d Qzd41 Qz8f2 Qzd52 Qzd54 Qz8c Qz670 Qz184 Qzd4 Qzd4f Qz1147.
Definition block_payload_words {F}(s:state 64 F)pl rows n bs:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl /\w2n pl+64<=w2n bs /\
sourceBase<=w2n rows /\w2n rows+44*w2n n<=w2n bs /\gas_cell s pl 48=Word rows /\gas_cell s pl 56=Word n.

Definition prior_withdrawal_catalog {F}(s:state 64 F)bo arr pl rows n bs cell:=
block_payload_words s pl rows n bs /\(exists idx,journal_output_state s bo arr idx) /\indexed_block_tables s bs pl rows n bo arr /\
exists hp directory parts records zones keybuf floor,
catalog_directory s hp directory parts records zones /\
block_catalog_views s hp bs parts records zones /\
catalog_address_floor directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(block_key_address bs)+64<=w2n arr+128 /\
catalog_protected_region parts records zones bs 80 /\
catalog_protected_region parts records zones cell 8 /\
catalog_protected_region parts records zones keybuf 64 /\
catalog_protected_region parts records zones (block_key_address bs)52.

Theorem prior_withdrawal_catalog_framed {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->block_words_frame s t hp bs ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H P Span Dom Byte Keep Keys
((Bs & PlLow & PlEnd & RLo & REnd & Rows & N) & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
unfold heap_ptr_at in H,P.
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Header:88<=w2n bs /\w2n bs+80<=w2n hp)by(lia).
assert(WordField:forall base off,88<=w2n base ->w2n base+off+8<=w2n hp ->
w2n base+off<w2n bs+56 \/w2n bs+72<=w2n base+off ->
gas_cell t base off=gas_cell s base off).
{ intros base off Low End Safe;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(KeyIndex:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto).
assert(KeyLog:FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))
by(apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto).
assert(KeyBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf"))
by(apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto).
assert(KeyBs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto).
split.
- split;[now rewrite KeyBs|split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]]].
split;rewrite WordField by lia;assumption.
- split;[|split].
+ destruct Journal as(h0 & key & log & bs0 & tab & H0 & Sk & J & Cap & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
exists idx,top,key,log,bs0,tab;split;[exact P|].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Sk|].
split;[now rewrite KeyLog|split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Cap|]].
split;[exact Low|split;[exact Before|split;[exact End|split;[exact Gap|split]]]].
* assert(OutRegion:journal_output_regions key log bo arr bo 72)by(left;right;left;auto).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Read))))) bo 72 OutRegion)as OutApart.
pose proof(proj1 Read)as BRead;rewrite Bs in BRead;injection BRead as Eq;subst bs0.
unfold segment_apart in OutApart.
destruct Out as(Bo & Width & (q & HQ & Alloc) & Fields);rewrite H in HQ;injection HQ as <-.
assert(BoLow:88<=w2n bo)by(lia).
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split]].
-- exists top;split;[exact P|lia].
-- intros off val In;destruct(Fields off val In)as(Fit & Mem & Value).
assert(Offset:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Fit|split;[now rewrite Dom|rewrite WordField by lia;exact Value]].
* apply(enlarge_block_cap t hp top bs0 tab _);[|exact(proj1 Span)].
apply(block_table_fields_frame s t hp bs0 tab _ Read KeyBs Dom Byte).
pose proof Read as(B & _ & FloorBs & _).
rewrite Bs in B;injection B as <-.
intros a Lower EndAddr;apply Keep;lia.
+ exact(framed_indexed_block_tables s t hp top bs (proj1 Span)Dom Byte Keep Header KeyIndex
pl rows n bo arr H P KeyLog KeyBuf Index).
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M Dom Byte P
(proj1 Span)(or_introl eq_refl) _ _).
-- apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto.
-- intros base size Part a (Begin & End).
pose proof(directory_piece_bounds s hp directory parts records zones Dir base size Part)as(Low & _ & Last).
pose proof(catalog_pieces_apart s hp directory parts records zones bs 80 (proj2(proj2(proj2(proj2(proj2 Dir)))))
(proj1 Block)(proj1(proj2 Block))(proj2(proj2 Block))base size Part)as Apart.
unfold segment_apart in Apart;apply Keep;lia.
* split.
-- exact(framed_block_catalog_views s t hp top bs (proj1 Span)Dom Byte Keep Header KeyIndex
pl rows n bo arr parts records zones H Index Views).
-- split;[exact Address|split;[lia|split;[now rewrite KeyBuf|auto]]].
Qed.

Lemma prior_withdrawal_catalog_older {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H P Span Dom Byte Keep.
apply(prior_withdrawal_catalog_framed s t bo arr pl rows n bs cell hp top M H P Span Dom Byte).
intros a L U _;exact(Keep a L U).
Qed.

Theorem decoder_prior_withdrawal_catalog {F}(start s t:state 64 F)lower v bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->reached Qz1e.entry_call start tx_decoder_body s ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return v),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M B U P Cut At Run Catalog.
pose proof Catalog as(_ & _ & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _ & _ & Range & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(decoder_catalog_older start s t lower v hp M B U P ltac:(lia) At (proj1 Dir) ltac:(lia) Run)
as(top & Ptr & Grow & Limit & Words & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exact(prior_withdrawal_catalog_older s t bo arr pl rows n bs cell hp top Ms
(proj1 Dir)Ptr(conj Grow Limit)D Byte Words Keys Catalog).
Qed.

Lemma prior_withdrawal_catalog_frame {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->state_frame t=state_frame s ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M Frame Catalog.
pose proof Catalog as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h & key & log & owner & tab & H & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H,H';rewrite H' in H,Alloc;injection Alloc as <-.
assert(Globals:globals t=globals s)by(exact(f_equal globals Frame)).
apply(prior_withdrawal_catalog_older s t bo arr pl rows n bs cell hp hp M H'
ltac:(unfold heap_ptr_at;now rewrite Globals) (conj(N.le_refl _)(proj2 Range))
(f_equal memaddrs Frame)(f_equal be Frame)).
- intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
- intros k _;now rewrite Globals.
- exact Catalog.
Qed.
Import Qz1392 Qz1c2 Qz173.
Theorem transaction_loop_withdrawal_catalog {F}(start s t:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
(forall en last v,reached Qz1e.entry_call start tx_body en ->
evaluate(tx_body,en)=(Some(panSem.Return v),last) ->lower<=clock last ->
prior_withdrawal_catalog en bo arr pl rows n bs cell ->
prior_withdrawal_catalog last bo arr pl rows n bs cell) ->
reached Qz1e.entry_call start tx_loop s ->evaluate(tx_loop,s)=(None,t) ->lower<=clock t ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M B U P Tx At Run Cut Catalog.
set(inv:=fun u:state 64 F=>mapped u /\prior_withdrawal_catalog u bo arr pl rows n bs cell).
assert(Frame:forall u v,state_frame v=state_frame u ->inv u ->inv v).
{ intros u v Eq (Mu & C);split.
- change(mapped(state_frame v));now rewrite Eq.
- exact(prior_withdrawal_catalog_frame u v bo arr pl rows n bs cell Mu Eq C). }
assert(Decode:forall u v ret,reached Qz1e.entry_call start tx_decoder_body u ->
evaluate(tx_decoder_body,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time (Mu & C);split;[exact(mapped_preserved _ _ _ _ Eval Mu)|].
exact(decoder_prior_withdrawal_catalog start u v lower ret bo arr pl rows n bs cell M B U P Time Site Eval C). }
assert(Body:forall u v ret,reached Qz1e.entry_call start tx_body u ->
evaluate(tx_body,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time (Mu & C);split;[exact(mapped_preserved _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time C)]. }
exact(proj2(transaction_loop_invariant inv Frame start lower Decode Body s t M At Run Cut
(conj(path_mapped _ _ _ _ M At)Catalog))).
Qed.

Import Qzce0 Qz8cb Qz10e9 Qz8c7.
Example checked_fresh_catalog_globals:
forallb(fun k=>forallb(Qz17c.entry_ok k fresh_index_routines)(functions guestAst) &&
keeps_key k fresh_index_routines Qz8c7.fresh_tx_call)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Theorem fresh_call_prior_withdrawal_catalog {F}(start s t:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M B U P Cut At Run Catalog.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(fresh_call_block_frame start s t lower M B At U P ltac:(lia) Run)
as(hp & H & Ts & _ & Dom & Byte & Keep).
destruct(fresh_record_geometry start s t M B At Run)as(owner & top & _ & _ & Tx & Ptr & _ & Range & _).
rewrite Ts in Tx;injection Tx as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(prior_withdrawal_catalog_older s t bo arr pl rows n bs cell hp top Ms H Ptr ltac:(lia) Dom Byte Keep);[|exact Catalog].
intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C & K).
exact(run_keeps_key _ _ C (Qz8c7.fresh_tx_call,s)(proj1 Ms)K _ _ Run).
Qed.
End Qz1393.

Module Qz1394.
Import Base Classical.
Import words.
Import panSem.
Import Qz118d Qz118b Qz114e Qz1180 Qz111f Qz1157 Qz8b7 Qz159 Qz54 Qz1144 Qz1159.

Open Scope N_scope.

Import finite_map.
Import Qz107e Qz10e1 Qz114d.
Import Qz118e Qz1157 Qz114e Qze97 Qzf0d Qzd66 Qz8c5 Qzc0c Qz6a5 Qzc08 Qzc09 Qz159 Qz4f Qzd5e Qzd5d Qz670 Qze40 Qz6aa Qzd4.
Definition runtime_catalog_before {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
heap_ptr_at s hp /\catalog_directory s hp directory segments records zones /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
reusable_instance_group s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)) ->instance_ready s hp r) /\
(forall r,List.In r(old++fresh) ->catalog_separates_table segments records zones r) /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
table_bytes index=28 /\w2n arr+128<=w2n(table_address index) /\instance_ready s hp index /\
apart_from(builder_protected_segments bs tx(old++fresh))index /\apart_from(fun b len=>b=buf /\len=64)index /\
catalog_separates_table segments records zones index /\catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\catalog_reads_before s hp directory segments records zones ceiling.
Theorem seed_runtime_catalog_before {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp & segments & records & zones & Dir & (old & fresh & B & T & Group & Sep) & Ix & Floor & Bound & Regions & Reads).
pose proof Dir as(Ptr & _).
destruct(Ix hp old fresh Ptr B T Group)as(index & Name & Width & Order & Ready & Apart & Scratch & SepIndex).
exists hp,segments,records,zones,old,fresh,index.
split;[exact Ptr|split;[exact Dir|split;[exact B|split;[exact T|split;[exact(seed_runtime_group s hp _ _ Group)|]]]]].
split;[intros r In _;exact(proj1(proj1 Group r In))|].
exact(conj Sep(conj Name(conj Width(conj Order(conj Ready(conj Apart(conj Scratch(conj SepIndex(conj Floor(conj Bound(conj Regions Reads))))))))))).
Qed.
End Qz1394.

Module Qz1395.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.
Lemma reusable_bound_rows_agree {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->reusable_instance_ready s hp r) ->(forall r,List.In r ys ->reusable_instance_ready s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s hp top r peer
(Rx r (or_introl eq_refl))
(Ry peer (or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem reserved_tables_across_packet {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->w2n msg+176<=w2n packet ->
owns packet bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span After Own BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b n Own Seg)as Ext;unfold segment_apart in Ext;destruct Ext;[right|left];lia. }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qz1395.

Module Qz1396.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Definition runtime_catalog_apart_from_packet {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes:Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
heap_ptr_at s hp /\catalog_directory s hp directory segments records zones /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
reusable_instance_group s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)) ->instance_ready s hp r) /\
(forall r,List.In r(old++fresh) ->catalog_separates_table segments records zones r) /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
table_bytes index=28 /\w2n arr+128<=w2n(table_address index) /\instance_ready s hp index /\
apart_from(builder_protected_segments bs tx(old++fresh))index /\apart_from(fun b len=>b=buf /\len=64)index /\
catalog_separates_table segments records zones index /\catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\(forall b len,directory_read_piece s hp directory segments records zones b len ->segment_apart b len packet bytes) /\
(forall b len,instance_segments index b len ->segment_apart b len packet bytes).
Theorem separated_packet_frame_keeps_apart {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:
mapped s ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
runtime_catalog_apart_from_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & DirAway & IndexAway)
Ptr Stop Grow Tables Own Packet Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
destruct Tables as(hh & os & fs & ws & Hh & Al & Max & Before & TxEnd & Fence & Msg & FF & _ & _ & Bo & Tx & Warm & Gr & ND & Bounds).
change(heap_ptr_at s hh)in Hh;unfold heap_ptr_at in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(Full:forall r,List.In r(os++fs) ->reusable_instance_ready s hp r /\apart_from owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_introl I))))|apply(proj1(Full r(in_or_app _ _ _ (or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_intror I))))|apply(proj1(Full r(in_or_app _ _ _ (or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(IndexAway b len Seg)as Far;destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(directory_read_piece_origin s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.



Theorem separated_packet_frame_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:
mapped s ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor(w2n top).
Proof.
intros M C H T Grow Tables Owned After Names Index Dom Byte Write.
destruct(separated_packet_frame_keeps_apart s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes
M C H T Grow Tables Owned After Names Index Dom Byte Write)
as(h & parts & records & zones & old & fresh & index & Ptr & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Gap).
unfold heap_ptr_at in Ptr,T;rewrite T in Ptr;injection Ptr as <-.
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(catalog_reads_before_frontier t top dir parts records zones(w2n top)Dir(N.le_refl _)).
Qed.

Lemma bounded_catalog_apart_from_packet {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling packet bytes:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->ceiling<=w2n packet ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h & parts & records & zones & old & fresh & index & H & D & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads) L.
exists h,parts,records,zones,old,fresh,index.
do 17 (split;[assumption|]).
split;intros b len Piece;left;[pose proof(proj1 Reads b len Piece)|pose proof(proj2 Reads index Name Ready b len Piece)];lia.
Qed.
End Qz1396.

Module Qz1397.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz118b Qzd64 Qz8b7 Qz1194 Qz107e Qz1003 Qzfef Qz895 Qz4a2 Qz63 Qz4f Qz2e1 Qz8c9 Qz7ca Qz1c7 Qze7f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz2ac Qze3 Qz54 Qz159 Qz4a Qz1 Qz67 Qzd4 Qz382 Qz1da Qze0 Qzd76 Qzdc3 Qzdfa Qz118e Qz3ba Qz320 Qzddb Qzddd Qz3b8 Qz4a1 Qzd77.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example wrapper_catalog_globals:
forallb(fun k=>forallb(Qz17c.entry_ok k in_alloc)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1397.

Module Qz1398.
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
Import Qz382 Qzd77 Qzd76 Qz381 Qz4a2 Qz3b3 Qz4a1 Qzdc3 Qz1003 Qz1397 Qz895 Qz3ba Qz3b8 Qze0 Qz1c6 Qzc3 Qz173 Qz1c7 Qz159 Qzddd Qz107e Qzd7f Qz8b8 Qz1da Qzf0 Qz891 Qzd4 Qz7ca Qz1 Qz2ac Qz4a Qz63 Qz4f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qze3 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma ordinary_route_result_path {F}(s t:state 64 F) packet msg:
code s=guest_table ->has_word s(strlit "out")packet ->has_word s(strlit "msg")msg ->
eval s route_guard=Some(ValWord(n2w 0)) ->
evaluate(route_site,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post,
reached route_site s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
state_frame en=state_frame s /\has_word en(strlit "msg")msg /\reached route_site s frame_results post /\state_frame post=state_frame mid /\
has_word post(strlit "out")packet /\evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),t).
Proof.
intros C Out Msg Guard E;rewrite(proj2 wrapper_route)in E.
set(sel:=If route_guard create_branch process_call).
assert(Route:evaluate(sel,s)=evaluate(process_call,s)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel frame_results,s)=(Some(panSem.Return(ValWord packet)),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
destruct(evaluate(process_call,s))as[[r|] post]eqn:Call.
{ injection E as -> ->;exfalso;exact(falls_through_sound process_call eq_refl _ _ _ Call). }
rename E into Results.
destruct(assignment_call _ _ _ _ _ Call)as(vs & p & ls & rt & value & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
set(post:=set_var(strlit "frame")value(set_locals(locals s)mid))in *.
destruct(result_pointers post t _ Results)as(out & frame & Word & Fr).
assert(Ret:value=ValWord frame).
{ unfold post,has_word in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;now injection Fr. }
subst value.
assert(Tick:clock s<>0)
by exact(assigned_call_clock _ _ _ _ _ Call).
assert(Left:reached route_site s sel s)
by(unfold sel;rewrite(proj2 wrapper_route);eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Enter:reached route_site s process_body en).
{ eapply reached_child;[eapply reached_child;[exact Left|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ process_body ls rt);exists vs;auto. }
assert(At:reached route_site s frame_results post).
{ rewrite(proj2 wrapper_route);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel frame_results s post Route). }
assert(Bind:has_word post(strlit "out")packet).
{ unfold post,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(Message:has_word en(strlit "msg")msg).
{ cbn [extra.OPT_MMAP eval]in Args;unfold has_word in Msg;rewrite Msg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as LocalShape _;unfold en;rewrite <-LocalShape;reflexivity. }
exists en,mid,frame,post;exact(conj Enter(conj Exec(conj eq_refl(conj Message(conj At(conj eq_refl(conj Bind Results))))))).
Qed.

Theorem ordinary_wrapper_result_path {F}(s t:state 64 F) msg ptr packet:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached message_wrapper s frame_results post /\state_frame post=state_frame mid /\
has_word post(strlit "out")packet /\evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word en(strlit "msg")msg /\w2n msg+176<=w2n packet /\
table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E). }
injection Ret as <-.
destruct(ordinary_route_result_path route last packet msg (path_code _ _ C _ _ Visit) Out Arg
(system_guard_on_return route last msg ptr _ Arg Read Low E) E)
as(en & mid & frame & post & Enter & Body & EnFrame & Message & At & Frame & Bind & Results).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:heap_ptr_at en stop)
by(change(heap_ptr_at(state_frame en) stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)
by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(state_frame en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(reached_domain _ _ _ _ Full).
- exact(Qz7ca.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(state_frame en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qz1398.

Module Qz1399.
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
Import Qze99 Qze97.
Import Qz1055 Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Import Qz1081.
Import Qz6fe Qz64f Qz628 Qz629 Qz8b8 Qz630 Qz14b.
Import Qz1082 Qz1083 Qz874 Qz873 Qzeed Qzefe Qz600 Qz632 Qz5bf Qz8eb.
Import Qz1084 Qz5be Qz7c1 Qz2db.
Import Qz1085 Qz1086 Qz1089 Qz108a Qz108b Qz108c Qz108d Qz108f Qz1090 Qzfe7 Qz378.
Import Qz1091 Qz1114 Qz631.
Import Qz381 Qz380 Qz50 Qz42 Qz51 Qz1c5 Qz55.
Lemma result_copies_avoid {F} copies tail(s t:state 64 F) out a ret:
has_word s(strlit "out")out ->(forall d src,List.In(d,src)copies ->a<>(out+n2w d)%w) ->
evaluate(copy_fields copies tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\code u=code s /\has_word u(strlit "out")out /\memory u a=memory s a.
Proof.
revert s;induction copies as[|[d src] tl IH];intros s O Away Run.
- exists s;auto.
- destruct(return_after_store _ _ _ _ _ _ Run)as(v & Write & Next).
destruct(stored_value _ _ _ _ Write)as(x & Read);destruct(scalar_load_word s _ x Read)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ out (n2w d) O) Read Write)as(_ & _ & Keep).
pose proof(proj1(store_keeps_bindings _ _ _ _ Write))as Loc.
assert(Ov:has_word v(strlit "out")out)by(unfold has_word;rewrite Loc;exact O).
destruct(IH v Ov (fun d src I=>Away d src (or_intror I)) Next)as(u & E & C & U & Mem).
exists u;split;[exact E|split;[rewrite C;exact(evaluate_code_invariant _ _ _ _ Write)|split;[exact U|rewrite Mem;exact(Keep a(Away d src (or_introl eq_refl)))]]].
Qed.
Theorem frame_results_avoid {F}(s t:state 64 F)out a ret:
code s=guest_table ->has_word s(strlit "out")out ->
(forall i,i<96 ->a<>(out+n2w i)%w) ->
evaluate(frame_results,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C O Away Run;rewrite(proj1 result_shape)in Run.
assert(Safe:forall d src,List.In(d,src)result_copies ->a<>(out+n2w d)%w).
{ intros d src I;apply Away;cbn[result_copies List.In]in I;repeat destruct I as[I|I];try contradiction;injection I as <- <-;lia. }
destruct(result_copies_avoid result_copies after_copies s t out a ret O Safe Run)as(x & E & Cx & Out & Kept).
rewrite(proj1(proj2 result_shape))in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & value & mid & u & _ & Look & Body & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
assert(Code:code x=guest_table)by congruence.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code D Look)as ->.
assert(M:memory mid=memory x).
{ exact(f_equal fst (@read_only_sound F (fun _=>false) ltac:(intros f H;discriminate H) (function_body guestFn_frame_state_gas_used) eq_refl
(set_locals ls(dec_clock x)) mid _ Code Body)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Oe:has_word entry(strlit "out")out)by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sep:forall i,List.In i [72;16;24;8;80;88] ->a<>(out+n2w i)%w).
{ intros i I;apply Away;repeat destruct I as[<-|I];try contradiction;lia. }
destruct(local_slots_sound _ _ _ (proj2(proj2 result_shape)) entry u _ out _ Oe Sep (or_intror(ex_intro _ ret eq_refl)) Tail)as(_ & W).
change(memory u a=memory s a);rewrite W;change(memory mid a=memory s a);now rewrite M.
Qed.
End Qz1399.

Module Qz139a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz118e Qz118d Qz118b Qz114b Qz114a Qz111f Qz114e Qz1157 Qz1180 Qz107e Qze40 Qz114c Qz10e4 Qzd66 Qzd65 Qzd64 Qz8b7 Qzc08 Qzd5b Qzc06 Qz670 Qz159 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6aa Qz6a5 Qz1 Qzd4 Qz5 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.

Theorem catalog_outside_message_region_frame {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns (packet protected:word64) (size bytes:N):
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Ptr Top Domain Byte DirectoryName IndexName Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct Tables as(h & os & fs & ws & Hw & _ & _ & BsEnd & TxEnd & LowMsg & HighMsg & FirstEnd & _ & _ & B & X & _ & All & _).
unfold heap_ptr_at in Hw;rewrite Ptr in Hw;injection Hw as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Full:instance_group s hp owns(os++fs)).
{ apply(same_table_members s hp owns ((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->
memory t a=memory s a).
{ intros r b len a Mem Seg (Lo & End).
destruct(proj1 Full r Mem)as((FloorT & Width & Stride & Contents) & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_ & _ & Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:table_bindings_frame s t bs 80).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:table_bindings_frame s t tx 72).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
destruct(table_groups_data_frame s t hp hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf) old fresh
Bo Tx Group (N.le_refl _) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia)
Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H);pose proof(proj1 Reads b len D).
apply Keep;[lia|left;lia]. }
destruct(Ix hp old fresh Ptr Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexReady:instance_ready t hp item).
{ pose proof Ready as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Contents (N.le_refl _) W eq_refl Domain Byte).
intros b len a S (L & H);pose proof(proj2 Reads item Index Ready b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Domain Byte Top
(N.le_refl _)(or_introl eq_refl) DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ intros top post fresh' H' B' T' G';unfold heap_ptr_at in H';unfold heap_ptr_at in Top.
rewrite Top in H';injection H' as <-.
destruct(record_groups_agree t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+ split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(catalog_reads_before_frame s t hp hp directory parts parts records zones (w2n fence) item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.

Theorem catalog_outside_message_frame {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Low & High & _).
exact(catalog_outside_message_region_frame s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176 (w2n first-w2n fence) Cover M Tables C Ptr Top D B Names Index
ltac:(apply Cover;right;auto) Low Low ltac:(lia) Keep).
Qed.
End Qz139a.

Module Qz139b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qze63 Qzd78 ProtectedGlobal Qz17c Qz2b5 Qz3c8 Qz3c9 Qz2c2 Qzde Qz4a Qzddd Qz159 Qz4f Qz18 Qz5 Qz3 Qze1 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem quiet_start_heap_frame {F}(s t:state 64 F) child rec ret hp keys:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)keys=true ->
(forall k,List.In k startup_table_keys ->List.In k keys) ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp hp /\
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Check Cover M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run.
destruct(quiet_start_keys s t child rec ret keys Check M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:forall k,List.In k startup_table_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k I;exact(Keys k(Cover k I))).
split;[constructor|exact Keys].
- exact Ptr.
- unfold heap_ptr_at;rewrite Names by(cbn;tauto);exact Ptr.
- exact Align.
- exact(conj(N.le_refl _)High).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- exact Dom.
- exact Byte.
- intros a Bound;apply Keep;destruct Fr as(_ & Limit & _);change(w2n child+280<=2965299200)in Limit.
change(w2n heap_limit)with scratchStart in High;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz139b.

Module Qz139c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzddd Qzddc Qzd66 Qzd65 Qze40 Qz1194 Qzd64 Qz8b7 Qz107e Qz118e Qz18.
Open Scope N_scope.

Theorem owned_catalog_heap_frame_before {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog [Old Top Align Span Bs Ts Dom Byte Keep] Accounts Index.
split.
- exact(owned_message_tables_frame s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(active_catalog_older_frame_before s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte (fun a _=>Keep a) _)).
intros k [<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.

Theorem owned_catalog_heap_frame {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(owned_catalog_heap_frame_before s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first (w2n fence) owns).
Qed.
End Qz139c.

Module Qz139d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qze63 Qz139b Qzd78 Qz139c Qzd66 Qz118e Qzd65 Qzd64 Qz8b7 Qz107e Qze40 Qzddd Qz159 Qzde Qz2c2 Qz18 Qz5 Qz3 Qze1 Qz81 ProtectedGlobal Qz17c Qz2b5 Qz3c8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition startup_catalog_keys:=
[strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";builder_index_name false].
Example handler_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)startup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem quiet_start_retains_owned_catalog {F}(s t:state 64 F) child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(quiet_start_heap_frame s t child rec ret hp startup_catalog_keys handler_catalog_keys
ltac:(intros k I;cbn[startup_table_keys startup_catalog_keys List.In List.map]in *;tauto)
M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame & Keys).
apply(owned_catalog_heap_frame s t hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End Qz139d.

Module Qz139e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1399 Qz381 Qzdf6 Qz139a Qz670 Qzd66 Qzd65 Qz118e Qz8b7 Qz139d ProtectedGlobal Qz17c Qz2b5 Qz159 Qz4f Qz1 Qz4a Qz18 Qz1e Qz5 Qz3 Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Example result_catalog_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)frame_results)startup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem wrapper_results_keep_catalog {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owned_message_region_frame s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp
packet 96 protected bytes Tables Ptr Top Align (conj(N.le_refl _)High) _ _ Domain Byte Owned Low End _ _ _ _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ unfold segment_apart;right;lia.
+ unfold segment_apart;right;lia.
+ unfold segment_apart;right;lia.
+ intros a _;exact(Keep a).
- refine(catalog_outside_message_region_frame s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ Owned ltac:(lia) Low End Keep).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
Qed.
End Qz139e.

Module Qz139f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz118f Qzd64 Qz118b Qz118e Qzd65 Qzd66 Qzdf2 Qze40 Qzc08 Qzd5b Qz10e4 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6aa Qz6a5 Qz8b7 Qz8f2 Qzd4 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem owned_catalog_message_record_set_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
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
exact(withdrawal_catalog_owned_record_set_before s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End Qz139f.

Module Qz13a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.



Definition query_owned (addr:word 64):=
w2n addr+20<=dimword 64 /\forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a.




Definition catalog_message_before ceiling(s:state 64 F):=
message_tables_owning s bs tx msg fence first owns /\
withdrawal_catalog_before s bs pl rows count bo arr tx log buf cell directory floor ceiling.

Lemma catalog_message_before_at_frame ceiling(s t:state 64 F):
state_frame t=state_frame s ->catalog_message_before ceiling s ->catalog_message_before ceiling t.
Proof.
intros Frame (Tables & C);split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(withdrawal_catalog_before_same_frame s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.







Theorem owned_catalog_mark_transaction_before ceiling(s t:state 64 F) addr:
mapped s ->catalog_message_before ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->catalog_message_before ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame ceiling fin t Exit(conj Warm Final)).
Qed.





Theorem owned_catalog_mark_block_before ceiling(s t:state 64 F) addr ret:
mapped s ->catalog_message_before ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->catalog_message_before ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame ceiling fin t Exit(conj Warm Final)).
Qed.





End CatalogMessageMarks.
End Qz13a0.

Module Qz13a1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz139e Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qze40 Qzd65 Qz1194 Qz118e Qz13a0 Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.

Theorem ordinary_wrapper_packet_reservation {F}(s t:state 64 F)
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
(message_tables_owning mid bs tx msg fence first(add_interval owns packet stop) ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning t bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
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
intros Mt Mc.
assert(Pt:message_tables_owning post bs tx msg fence first(add_interval owns packet stop)).
{ change(message_tables_owning(state_frame post)bs tx msg fence first(add_interval owns packet stop));rewrite Post;exact Mt. }
pose proof(withdrawal_catalog_before_same_frame mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(wrapper_results_keep_catalog post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) packet (w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _) ltac:(lia)
(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first(add_interval owns packet stop));rewrite Final;exact Lt.
- exact(withdrawal_catalog_before_same_frame last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qz13a1.

Module Qz13a2.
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
Import Qz8b7.
Import Qzd5d Qzd5e Qzce0 Qz8cb Qzc06 Qz6a8.
Import alignment.
Import Qzd5c.
Import Qzd63 Qzd64.
Import Qzd5a Qzcb7.
Import Qz670 Qze78 Qz10e3 Qz10e4 Qz10e8 Qz10e1 Qz10e0 Qze50 Qz107e.
Import Qz10e9 Qz111f Qz114e Qz1157 Qz114d Qz1156 Qz1390 Qz118b Qz116d Qz1180 Qz1136 Qz1147 Qz1104 Qz1103 Qz1146.
Theorem fresh_call_catalog_indexed_tables {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->indexed_block_tables s bs pl rows n bo arr ->
catalog_directory s hp0 directory parts records zones ->
block_catalog_views s hp0 bs parts records zones ->
catalog_address_floor directory records zones floor ->floor<=w2n hp0 ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n cell+8<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
catalog_protected_region parts records zones bs 80 ->
catalog_protected_region parts records zones cell 8 ->
catalog_protected_region parts records zones keybuf 64 ->
catalog_protected_region parts records zones (block_key_address bs)52 ->
exists tx log,heap_ptr_at s tx /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf /\w2n arr+128<=w2n keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs (hp & log & buf & old & r & H & J & Buf & Align & Arr & Fit & Bl & Gr & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
Dir LayoutFloor HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as <-.
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & Bg & Dom & Byte & Cells).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)as(fresh & Slots & Layout).
pose proof(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bl)as B.
pose proof(extend_by_transaction s t hp stop _ old fresh Gr (fun b len O=>proj2(proj2(Bounds b len O))) ltac:(lia) ltac:(lia) Dom Byte Cells Layout)as Group.

destruct(fresh_catalog_directory start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)
as(last & _ & _ & _ & FinalDir).
pose proof(proj1 FinalDir)as Last;unfold heap_ptr_at in Last,Q;rewrite Q in Last;injection Last as <-.
set(more:=with_builder_region parts hp stop).
assert(Progress:directory_growth hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->catalog_protected_region more records zones b len).
{ intros b len Min Max;pose proof Dir as(_ & _ & _ & Bound & _ & Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p & cap & P & L & R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr hp log (BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Gr ND ltac:(lia) Layout)|split;[exact Group|]].
intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
exists stop,more,records,zones;split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+ exact(catalog_table_after_growth s hp q parts records zones more records zones (proj1(proj1 Gr q Earlier))
(proj1 LayoutFloor old Bl (fun r In=>proj1(proj1 Gr r In)) q Earlier) Progress).
+ intros b len Seg.
destruct(ordered_instance_range t stop fresh _ q Layout New)as(hq & Start & _ & Rq).
pose proof(instance_segment_after_header t hq q Rq b len Seg)as Low.
pose proof(instance_span t stop q b len (proj1(proj1 Group q (in_or_app _ _ _ (or_intror New))))Seg)as(_ & End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones cell 8 CellRegion ltac:(lia) Progress)|].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(catalog_protected_region_after_growth hp parts records zones more records zones (block_key_address bs)52 CodeRegion ltac:(lia) Progress). }
intros h xs ys Heap Bx Ty G;unfold heap_ptr_at in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(bound_instance_list_unique t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In))))]).
assert(Y:fresh=ys)by(refine(bound_instance_list_unique t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_intror In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In))))]).
subst xs ys;exists r;split.
+ rewrite(run_keeps_key _ _ (proj1 fresh_keeps_index_global) (_,s)(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_keeps_index_global) _ _ Run);exact Index.
+ split;[exact Width|split;[exact Order|split]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes r) _ Content ltac:(lia) W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold contained_word in Cell;apply Cells;lia.
* split.
2:{ exact(conj Scratch(catalog_table_after_growth s hp r parts records zones more records zones Ready (proj2 LayoutFloor r Index Ready) Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k (or_intror(or_intror(ex_intro _ q(conj O Sq)))) Seg)|].
destruct(ordered_instance_range t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(instance_span t hq q b len Rq Sq);pose proof(instance_span s hp r c k Ready Seg);right;lia.
Qed.
End Qz13a2.

Module Qz13a3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition transaction_with_catalog (system:bool):prog 64:=
if system then function_body guestFn_process_unchecked_system_transaction else tx_body.
Definition transaction_after_fresh (system:bool):prog 64:=
match transaction_with_catalog system with Seq _ tail=>tail|_=>Skip end.
Example checked_transaction_fresh_prefix system:
transaction_with_catalog system=Seq Qz8c7.fresh_tx_call(transaction_after_fresh system).
Proof. destruct system;reflexivity. Qed.

Theorem returning_transaction_catalog_after_fresh_with_journal {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start(transaction_with_catalog system)s ->
evaluate(transaction_with_catalog system,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
evaluate(Qz8c7.fresh_tx_call,s)=(None,mid) /\
evaluate(transaction_after_fresh system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(returning_sequence Qz8c7.fresh_tx_call (transaction_after_fresh system)s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Site:reached Qz1e.entry_call start Qz8c7.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf)))))))))).
Qed.

Theorem returning_transaction_catalog_after_fresh {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start(transaction_with_catalog system)s ->
evaluate(transaction_with_catalog system,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
evaluate(Qz8c7.fresh_tx_call,s)=(None,mid) /\
evaluate(transaction_after_fresh system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
destruct(returning_transaction_catalog_after_fresh_with_journal start s t system lower bo arr pl rows n bs cell rv M B U P Cut At Run C CellOrder)
as(w_mid & w_tx & w_log & w_keybuf & w_directory & w_floor & _ & Result).
exists w_mid,w_tx,w_log,w_keybuf,w_directory,w_floor;exact Result.
Qed.
End Qz13a3.

Module Qz13a4.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz8e9 Qz5fa Qz382 Qz600 Qz333 Qz3ac Qze1.
Import Qz7c1 Qz44f Qz1 Qzab6 Qz8e6 Qz4a6 Qz3b7 Qz4a5.
Import Qz8c7.
Import Qz8d4 Qz8df.
Import Qz8bc.
Definition fork_target_mark(p:prog 64):=List.existsb(fun k=>target_allocation k p)system_target_globals.
Lemma before_target_nibble {F} a b(s u:state 64 F) p:fork_target_mark p=true ->List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true ->code s=guest_table ->
fork_target_mark(Seq a b)=false ->excludes_site fork_target_mark before_database_calls a=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros Mark Early C Off Clean Path.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem fork_alloc_after_nibble {F}(start u:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->
fork_target_mark p=true ->reached Qz1e.entry_call start p u ->
exists buf,FLOOKUP(globals u)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals u).
Proof.
intros M Base Mark Path.
assert(Early:List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[rewrite <-Bad in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_target_nibble first_initializer _ entry u p Mark Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_target_nibble sha_start _ a u p Mark Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_target_nibble sponge_start _ b u p Mark Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_target_nibble mpt_ssz_start _ c u p Mark Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_target_nibble mpt_start _ d u p Mark Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & Within & _ & Table).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ fork_target_mark ltac:(vm_compute;reflexivity) Marks Writes Floor p u T5 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exists buf;split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End Qz13a4.

Module Qz13a5.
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
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8bc Qz13a4.
Example fork_sponge_checks:
forallb(excluded_entry fork_target_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry fork_target_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_target_sponge {F} a b (s dest:state 64 F) p:
code s=guest_table ->fork_target_mark(Seq a b)=false ->excludes_site fork_target_mark early_calls a=true ->fork_target_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 fork_sponge_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem fork_alloc_after_sponge {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
fork_target_mark p=true ->reached Qz1e.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_target_sponge first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_target_sponge sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_target_sponge sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ fork_target_mark (proj2 fork_sponge_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qz13a5.

Module Qz13a6.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz8e9 Qz5fa Qz382 Qz600 Qz333 Qz3ac Qze1.
Import Qz7c1 Qz44f Qz1 Qzab6 Qz8e6 Qz4a6 Qz3b7 Qz4a5.
Import Qz8c7.
Import Qz8d4 Qz8df.
Import Qz8bc.
Import Qz13a4 Qz954 Qz953.
Theorem fork_target_index_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->fork_target_mark p=true ->reached Qz1e.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_target_nibble first_initializer _ entry u p Mark Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_target_nibble sha_start _ a u p Mark Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_target_nibble sponge_start _ b u p Mark Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_target_nibble mpt_ssz_start _ c u p Mark Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_target_nibble mpt_start _ d u p Mark Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable fork_target_mark ltac:(vm_compute;reflexivity) p u T5 Mark) as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz13a6.

Module Qz13a7.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qz8bc Qz13a4 Qz13a5 Qz8e9 Qz44f Qz2b5.
Import alignment.
Import Qz13a6 Qzb1e.
Theorem returned_fork_target_descriptor_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall hdr,descriptor_order start hdr ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_index_workspace start u _ M B Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|].
intro hdr;right;intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End Qz13a7.

Module Qz13a8.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qz8bc Qz13a4 Qz13a5 Qz8e9 Qz44f Qz2b5.
Import alignment.
Import Qzab6 Qz8e8.
Definition target_allocation_nibble_check k:=keeps_key nibble_key after_mpt_calls (Seq(allocate_global_bytes k 24)(target_suffix k)).
Example target_allocation_nibble_checks:forallb target_allocation_nibble_check system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returned_fork_target_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr nib,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)nibble_key=Some(ValWord nib) /\aligned 3 ptr /\w2n nib+64<=w2n ptr /\w2n sponge_frontier<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_alloc_after_nibble start u _ M B Chosen Reach)as(nib & Nib & nbase & NH & NLo & _).
destruct(fork_alloc_after_sponge start u _ M B Chosen Reach)as(sbase & SH & SLo & _).
unfold heap_ptr_at in H;rewrite H in NH,SH;injection NH as <-;injection SH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,nib;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split].
- pose proof((proj1(forallb_forall _ _))target_allocation_nibble_checks key Member)as Q.
rewrite(run_keeps_key _ _ (proj1 nibble_key_checked) (_,u) (proj1 Mu) Q _ _ Body);exact Nib.
- exact(conj Al(conj NLo SLo)).
Qed.
End Qz13a8.

Module Qz13a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1 Qz1c7 Qz8be Qz17c ProtectedGlobal Qz8db Qz8b9 Qz8bc Qzac7 Qzabc Qz7ca.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz13a7 Qzb1e Qz3ab Qzac8 Qz13a8 Qz44f Qz8e9 Qz8bb.
Theorem allocated_system_lookup_word {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached Qz1e.entry_call start sys s ->
List.In key system_target_globals ->
exists p last nib, (forall hdr,descriptor_order start hdr p) /\ FLOOKUP(globals last)nibble_key=Some(ValWord nib) /\ w2n nib+64<=w2n p /\ w2n sponge_frontier<=w2n p /\ allocated_through(w2n p+24)(globals last) /\ reached post_fork last sys s /\ FLOOKUP(globals s)key=Some(ValWord p) /\
forall q probe,reached Qz1e.entry_call start q probe ->memory probe p=memory last p ->installed_index_miss probe p.
Proof.
intros M Base Site K;destruct(system_fork_frame start s (proj1 M) Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(returned_target_prefix start u v key ret K M Base At Run)as(p & hi & Ptr & Al & Fit & Bytes & Flag).
destruct(returned_fork_target_order start u v key ret K M Base At Run)as(q & nib & Q & Nib & _ & Lo & Sp).
rewrite Ptr in Q;injection Q as <-.
destruct(returned_fork_target start u v key ret K M Base At Run)as(q & Q & _ & Room).
rewrite Ptr in Q;injection Q as <-.
pose proof(f_equal (@globals 64 F)Frame:globals last=globals v)as G.
destruct(returned_fork_target_descriptor_order start u v key ret K M Base At Run)as(q & Q & Ordered).
rewrite Ptr in Q;injection Q as <-.
exists p,last,nib;split;[exact Ordered|];rewrite G;split;[exact Nib|split;[exact Lo|split;[exact Sp|split;[exact Room|]]]];split;[exact From|split].
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),(f_equal (@globals 64 F)Frame:globals last=globals v);exact Ptr. }
intros q probe Visit Kept;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(prefix_lookup_from_word v probe p hi Al Fit (path_code _ _ (proj1 M) _ _ Visit));[| | |exact Bytes|exact Flag].
- rewrite D,(reached_domain _ _ _ _ At),(reached_domain _ _ _ _ Visit);reflexivity.
- rewrite B,(Qz7ca.reached_byte_order _ _ _ _ At),(Qz7ca.reached_byte_order _ _ _ _ Visit);reflexivity.
- rewrite Kept;exact(f_equal(fun z:state 64 F=>memory z p)Frame).
Qed.


Corollary actual_allocated_system_lookup_word {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start sys s ->
has_word s(strlit "target")ptr ->
exists last nib, (forall hdr,descriptor_order start hdr ptr) /\ FLOOKUP(globals last)nibble_key=Some(ValWord nib) /\ w2n nib+64<=w2n ptr /\ w2n sponge_frontier<=w2n ptr /\ allocated_through(w2n ptr+24)(globals last) /\ reached post_fork last sys s /\
forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory last ptr ->installed_index_miss probe ptr.
Proof.
intros M Base Site Target;destruct(system_target_origin start s ptr (proj1 M) Site Target)as(k & Member & Global).
destruct(allocated_system_lookup_word start s k M Base Site Member)as(p & last & nib & Ordered & Nib & Lo & Sp & Room & Path & Ptr & Read).
rewrite Global in Ptr;injection Ptr as <-;exists last,nib;auto 10.
Qed.
End Qz13a9.

Module Qz13aa.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Qzce0 Qz8c7 Qz10e3 Qz10e0 Qzd5d Qz159 Qz5d5 Qz8de Qz1e Qz18 Qz5 Qz3 Qze1 Qz81.
Open Scope N_scope.
Local Opaque evaluate.

Theorem fresh_indexed_keeps_before_block {F}(start s t:state 64 F) lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock s ->indexed_block_tables s bs pl rows n bo arr ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run a Low Early.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & H & _ & _ & _ & _ & Keep).
destruct I as(hp & log & buf & items & r & H' & _ & _ & _ & _ & _ & _ & _ & _ & Ranges & _).
assert(Top:w2n bs+80<=w2n hp)
by(exact(proj2(proj2(Ranges bs 80 (or_introl(conj eq_refl eq_refl)))))).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
exact(Keep a Low ltac:(lia)).
Qed.
End Qz13aa.

Module Qz13ab.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a9 Qzab6 Qz5bd Qzf7 Qz8e9 Qzcee Qzd14 Qz159 Qz4f Qzcdb Qz8d7 Qz17c ProtectedGlobal Qz1 Qz5d5 Qz23 Qz450 Qz54 Qze3 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_witness_keeps_target input ctxt s0 k sys s t hp target lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->
reached body sys after_block_read s ->has_word sys(strlit "target")target ->
heap_ptr_at s hp ->w2n target+8<=w2n hp ->w2n hp<=w2n heap_limit ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t target=memory s target.
Proof.
intros D start Sys At Target Hp Fit Top U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(actual_allocated_system_lookup_word start sys target M (declaration_base _ _ _ D) Sys Target)
as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals s)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body sys after_block_read s Cs ltac:(vm_compute;reflexivity) At)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post)).
exact Nib. }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
apply(witness_word_kept s t target rv (path_code _ _ (proj1 M) _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib target lower rv D Root Hp Top Fit N Nlo Sp U P Run Time).
Qed.
End Qz13ab.

Module Qz13ac.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz8be Qzac8 Qz13a8 Qz8bc Qz8db Qz5bd Qz8e8 Qz8e9 Qzab6 Qz44f Qz54 Qz1051 Qzf7 Qzdf7 Qz8f2 Qz17c Qz1 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst system_fork_return.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Example system_builder_key_checked:keeps_key builder_key after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_builder_key_frame {F}(s t:state 64 F)p:
code s=guest_table ->reached body s p t ->
FLOOKUP(globals t)builder_key=FLOOKUP(globals s)builder_key.
Proof.
intros C At.
exact(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ C system_builder_key_checked At)).
Qed.










Record system_builder_geometry {F}(s:state 64 F)(bs tx arr buf:word 64)(floor:N):Prop:={
system_builder_key: FLOOKUP(globals s)builder_key=Some(ValWord buf);
system_builder_storage_key: storage_key_order bs tx;
system_builder_storage_key_bound: w2n(block_key_address bs)+64<=w2n arr+128;
system_builder_buffer_order: w2n arr+128<=w2n buf;
system_builder_buffer_alignment: aligned 3 buf;
system_builder_buffer_bound: w2n buf+64<=w2n tx;
system_builder_floor: w2n arr+128<=floor
}.
End Qz13ac.

Module Qz13ad.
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
Import Qz13a3 Qz11e5 Qz1191 Qz1393 Qz118b Qzd64 Qz8b7 Qz13a9 Qzce6 Qz8cc Qz8c7 Qzde0 Qzbfc Qz13aa Qz13ab Qz7 Qz44f Qz1c3 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz23 Qz450 Qz10aa Qzdf7 Qz6ad Qz8d7.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Theorem returning_system_catalog_after_ext_code_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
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
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached Qz1e.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S))) Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(output_active_catalog_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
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
destruct(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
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
End Qz13ad.

Module Qz13ae.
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
Import Qz32b.
Import Qz3b8 Qze3.
Fixpoint route_root_checks (ds:list lexical_edge)(mark:prog 64->bool)(root:prog 64):bool:=match ds with
|[]=>true
|_::rest=>let tag:=path_mark rest mark in
negb(tag root) && excludes_site(disallowed_parent tag(immediate_mark tag))(fun _=>true)root && route_root_checks rest mark root end.
Theorem recover_relative_route {F} ds mark body goal root(start entry last:state 64 F):
unique_route ds mark body goal ->route_root_checks ds mark root=true ->code start=guest_table ->
reached Qz1e.entry_call start root entry ->reached root entry goal last ->
exists s,reached root entry body s /\follows_route ds body s goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p U Checks C Base Reach.
- destruct U as[-> _];exists last;split;[exact Reach|split;reflexivity].
- cbn[unique_route]in U;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct U as[((Decl & Parents) & Only & _ & _) Tail].
cbn[route_root_checks]in Checks;apply andb_true_iff in Checks as[Q More];apply andb_true_iff in Q as[Off OK];apply Bool.negb_true_iff in Off.
destruct(IH b Tail More C Base Reach)as(u & At & Steps).
destruct(reached_incoming _ _ _ Decl Parents root entry u b (path_code _ _ C _ _ Base) OK Off At (unique_mark _ _ _ _ Tail))
as(a & s & V & Step & [Marked|(f & args & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected (immediate_mark(path_mark rest mark)) _ _ _ _ C (reached_trans _ _ _ _ _ _ Base V) Marked)as In;rewrite Only in In;destruct In as[<-|[]].
exists s;split;[exact V|exists b,u;auto].
Qed.
End Qz13ae.

Module Qz13af.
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
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import Qz31b Qz4a8 Qz8da Qz8be Qz8db Qz8bc Qz8cc Qz4f9 Qz8ae Qz5d5 Qz330 Qz776 Qze3 Qz2ac Qz4ff.
Theorem system_message_target_binding {F}(start last:state 64 F) msg ptr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_route last ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->has_word last(strlit "target")ptr ->gas_cell last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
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
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_target_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exact(Cell eq_refl).
Qed.
End Qz13af.

Module Qz13b0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ad Qz11e5 Qz1393 Qz118b Qz1194 Qzd64 Qz8b7 Qzd65 Qzd61 Qz107e Qzdf7 Qz10aa Qz1c3 Qz6ad Qzde8 Qzde9 Qzdeb Qzdec Qz4ff Qz8cc Qz3b7 Qz3b8 Qz1c7 Qz7ca Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz23 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz159 Qz450 Qz44f Qz118e Qz184 Qzd4 Qz13ae Qzcc1 Qz4f9 Qz13af.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Example system_constructor_catalog_globals:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
withdrawal_catalog_before wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_system_catalog_after_ext_code_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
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
pose proof(withdrawal_catalog_before_seed ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog Ptr (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Mr Group Before Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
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

Theorem returning_system_catalog_at_wrapper_before input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_before wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(w_wrapper & w_last & w_msg & w_tx & w_log & w_buf & w_directory & w_floor & w_fence & w_first & _ & Result).
exists w_wrapper,w_last,w_msg,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qz13b0.

Module Qz13b1.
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
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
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
destruct(ordinary_wrapper_packet_reservation wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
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

Theorem returning_system_catalog_at_reserved_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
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
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(w_process & w_mid & w_frame & w_msg & w_te & w_wrapper & w_returned & w_before & w_last & w_packet & w_tx & w_log & w_buf & w_directory & w_floor & w_fence & w_first & _ & Result).
exists w_process,w_mid,w_frame,w_msg,w_te,w_wrapper,w_returned,w_before,w_last,w_packet,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qz13b1.

Module Qz13b2.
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
Import Qze99 Qze97.
Import Qz1055 Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Import Qz1081.
Import Qz6fe Qz64f Qz628 Qz629 Qz8b8 Qz630 Qz14b.
Import Qz1082 Qz1083 Qz874 Qz873 Qzeed Qzefe Qz600 Qz632 Qz5bf Qz8eb.
Import Qzed2 Qzc0c Qz137c.
Import Qzdfb Qzdc3 Qz2ac Qz63 Qzde9 Qz382 Qzd76 Qz3ba Qz4a1 Qzddd Qz10ff Qz1c7.
Import Qzd7f.
Import Qz1399 Qz381.
Definition packet_apart_at {F}(s:state 64 F)bs bo out address:=
forall hp r,heap_ptr_at s hp ->retained_read_row s hp bo out bs r ->table_address r=address ->
forall b n,retained_read_regions bs r b n ->segment_apart b n out 96.
End Qz13b2.

Module Qz13b3.
Import Qzddd Qz4f Qz4a.
Import Qz159.
Import Qzdbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qzef Qzde.
Import Qz3b5 Qz896 Qz5fa Qz895 Qze1 Qz8af Qz899 Qze3 Qz23 Qz5d5 Qz330 Qz1da Qz2ea Qz2e0 Qz3b4 Qz54.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdbd Qz8b2 Qzd76 Qz3b6 Qz3b8 Qz4a6 Qzd4.
Import Qzd64 Qzddb Qzde9 Qz2b5 Qz2ac.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Definition opening_catalog_names:=map strlit ["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts"].
Example opening_catalog_names_kept:forallb opening_group_key opening_catalog_names=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz6f5 Qze14 Qze11 Qze15 Qzd65 Qzd7b.
Import Qz450 Qz6b4 Qze43 Qz63 Qz897 Qzd7f Qzbfc Qz1082 Qz13b2.
Lemma process_heap_after_open input ctxt s0 k lower s t frame msg hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last /\state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/ i=160 ->exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart) ->message_warm_handle after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(post2 & Same2 & Frame2);rewrite Run in Same2;injection Same2 as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz81.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
destruct(opened_root_heap_words input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg Bm Sized)as(Link & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(opening_uses_clock e mid _ Body)as Spent.
pose proof(opening_entry_arenas start e (lower+1) M (declaration_base _ _ _ D) Prior Saved AtOpen ltac:(unfold after in Tm;cbn [set_var set_locals clock]in Tm;lia))as Arena.
destruct(open_preserves_arenas e mid _ (path_mapped _ _ _ _ M AtOpen) Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & ScratchHi & _).
pose proof(proj1(frame_open_record_order e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab Sized Bm Slot Tabs).
Qed.
Lemma active_process_open_read_frame_and_globals input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp & old & fresh & H & Al & Hi & _).
destruct(process_heap_after_open input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg (proj1 Fields) H Al Hi Run Time)
as(after & last & At & Ev & Cut & Exit & Cur & Names & Layout & Packet & Link & Keep & Fr & Keys & Handles).
assert(Env:empty_message after msg te).
{ destruct Fields as(Sized & OrderEnv & Cell & Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold gas_cell;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(message_access_handles s bs tx msg fence first _ Warm)]].
Qed.
End Qz13b3.

Module Qz13b4.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b3 Qz118b Qze25 Qz139c Qzd66 Qze40 Qzd64 Qz8b7 Qz1194 Qz118e Qz184 Qz4a Qzd65 Qz159 Qzddd Qze11 Qz8af Qz8b2 Qz899 Qzdbd Qz3b4 Qz1da Qzdfe Qz107e Qz5d5 Qz1c6 Qz54 Qz1 Qzd4 Qz23 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem process_open_before_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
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
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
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
pose proof(owned_catalog_heap_frame_before s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index) as Owned.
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

Theorem process_open_preserves_owned_before input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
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
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(process_open_before_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after & last & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);intros a Bound;apply Keep;lia.
Qed.
End Qz13b4.

Module Qz13b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz118b Qz139c Qz13a0 Qzd66 Qze40 Qz107e Qzd64 Qz8b7 Qz1194 Qz118e Qz184 Qz1191 Qzd65 Qzddd Qze11 Qz8af Qzdbd Qz621 Qze01 Qz3b4 Qz1da Qzdfe Qze47 Qze17 Qz3d2 Qze48 Qz36e Qz2b5 Qz36d Qz4e8 Qz8b1 Qz55 Qz7ca Qz1c7 Qz159 Qzd4 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_prepare_dispatch_with_outcome {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended val finish,
(reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised val,ended) /\state_frame finish=state_frame ended /\
journal_child_exit raised s finish t (ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\gas_cell dispatch child 112=Word msg /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
active_block_transaction_tables dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning dispatch bs tx msg fence first owns /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first) /\
active_child finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\state_frame dispatch=state_frame depth)) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M (Rec & Ev & _) Link (Size & Gap & Env & Zero) Inputs Handle Cover Warm C Run.
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ed Dom L E Z PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof Warm as(hp & old & fresh & warm & Ptr & Align & Hi & _).
assert(Top:heap_ptr_at depth hp)by(unfold heap_ptr_at;now rewrite Globals).
pose proof(reached_domain _ _ _ _ Depth)as Domain.
pose proof(Qz7ca.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(owned_catalog_heap_frame_before s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Globals))as Kept.
destruct(@catalog_message_before_at_frame F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
ceiling depth dispatch Frame Kept)as(WarmE & Bound).
pose proof(message_group_block_rows dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:system_recipient_inputs dispatch msg bs).
{ change(system_recipient_inputs(state_frame dispatch)msg bs);rewrite Frame;change(system_recipient_inputs depth msg bs).
unfold system_recipient_inputs,gas_cell in *;now rewrite Mem. }
assert(WarmHandle:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg).
unfold message_warm_handle,gas_cell in *;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:gas_cell dispatch child 112=Word msg)by(change(gas_cell(state_frame dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first).
{ intros Slot;change(leaf_table_slot(state_frame dispatch)msg 152 first);rewrite Frame.
change(leaf_table_slot depth msg 152 first).
destruct Slot as [D F'];split;[now rewrite Domain|unfold gas_cell in *;now rewrite Mem]. }
assert(ChildFinish:active_child finish child).
{ unfold active_child.
rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun);exact Ed. }
assert(DepthSlots:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite <-Globals;apply(empty_depth_keeps_journal depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End Qz13b5.

Module Qz13b6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz118b Qz139c Qz13a0 Qzd66 Qze40 Qz107e Qzd64 Qz8b7 Qz1194 Qz118e Qz184 Qz1191 Qzd65 Qzddd Qze11 Qz8af Qzdbd Qz621 Qze01 Qz3b4 Qz1da Qzdfe Qze47 Qze17 Qz3d2 Qze48 Qz36e Qz2b5 Qz36d Qz4e8 Qz8b1 Qz55 Qz7ca Qz1c7 Qz159 Qzd4 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b5.
Theorem system_prepare_dispatch_with_owned_catalog_before {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended val finish,
reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised val,ended) /\state_frame finish=state_frame ended /\
journal_child_exit raised s finish t (ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\gas_cell dispatch child 112=Word msg /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
active_block_transaction_tables dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning dispatch bs tx msg fence first owns /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first) /\
active_child finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\state_frame dispatch=state_frame depth).
Proof.
intros M Layout Link Empty Inputs Handle Cover Warm Catalog Run.
destruct(system_prepare_dispatch_with_outcome s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
M Layout Link Empty Inputs Handle Cover Warm Catalog Run)as[Skip|(raised & dispatch & ended & val & finish & Facts & Outcome)].
- now left.
- right;exists raised,dispatch,ended,val,finish;exact Facts.
Qed.
End Qz13b6.

Module Qz13b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz13a0 Qzd65 Qz8b7 Qz8c3 Qz8f2 Qzdd9 Qz8d7 Qzcdb Qz1c6 Qz8b8 Qz54 Qz7 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop)
(AtFrame:forall s t,state_frame t=state_frame s ->Catalog s ->Catalog t)
(TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->Catalog t)
(BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t)
(s t:state 64 F) addr rv:
mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Catalog en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm (AtFrame u m Frame U) Ticket Key Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t (eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me (AtFrame z en Entry Zt) Ticket Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t (eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.




Theorem owned_catalog_optional_account_before ceiling(s t:state 64 F) addr rv:
mapped s ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(owned_catalog_mark_transaction_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(owned_catalog_mark_block_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
s t addr rv).
Qed.

End OwnedAccountLookup.
End Qz13b7.

Module Qz13b8.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117f Qz1182 Qz118b Qz118e Qz118d Qz1180 Qz114a Qz111f Qz114e Qz1157 Qz107e Qzd64 Qz8b7 Qzc08 Qz670 Qzc06 Qz159 Qz4f Qz8e9 Qzcee Qzd14 Qz8d7 Qz1181 Qzde2 Qz44f Qz23 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3 Qz17c.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
withdrawal_catalog_before last bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
apply(catalog_reads_before_frame en last hp top directory parts parts records zones ceiling item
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
End Qz13b8.

Module Qz13b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a0 Qz13b7 Qz13b8 Qzd65 Qze40 Qze19 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qz8d7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_owned_catalog_optional_before input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1e.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
refine(owned_catalog_optional_account_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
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
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qz13b9.

Module Qz13ba.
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
Import Qz13b9 Qz13a0 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz118b Qzd65 Qzddc Qzddd Qze40 Qz8b7 Qzd64 Qz8f2 Qz1c3 Qz23 Qz44f Qz64 Qz54 Qz906 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_owned_catalog_account_before input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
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
assert(Z:Catalog z).
{ apply(system_owned_catalog_optional_before input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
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
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.
End Qz13ba.

Module Qz13bb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1190 Qz118e Qz118f Qzd64 Qzc08 Qz8b7 Qzd71 Qz8f2 Qzdef Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz159 Qz662 Qz670 Qz8c3 Qz8d5 Qz184 Qz54 Qzd4 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem catalog_code_mark_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let addr:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
pose proof(withdrawal_catalog_before_same_frame s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(active_record_set en fin bs pl rows n bo arr tx log builder false row _ addr (n2w 1) rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(withdrawal_catalog_owned_record_set_before en fin bs pl rows n bo arr tx log buf cell directory floor
false row (table_address item) addr(n2w 1)rv (fun _ _=>False) ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction) ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction) Body)as(Final & _).
split.
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(withdrawal_catalog_before_same_frame fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End Qz13bb.

Module Qz13bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1148 Qz11e5 Qz13bb Qz1147 Qz1158 Qz114e Qz118b Qz118d Qz118e Qz114a Qz111f Qz1157 Qz107e Qz116d Qzdef Qzd64 Qz8b7 Qz8f2 Qzc09 Qzc06 Qzc08 Qz670 Qz9d Qz159 Qz10aa Qz1c3 Qz23 Qz55 Qz5 Qz3 Qz81 Qze1 Qz1 Qz18 Qz1e Qz2ac Qze3.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma active_catalog_storage_key_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
refine(catalog_reads_before_frame s t hp hp directory parts parts records zones ceiling item
Dir Reads DirKeep Name ltac:(now rewrite Globals) Ready _).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp item b len Ready Seg)as(L & H).
apply Around;right;lia.
Qed.

Theorem output_active_catalog_get_code_before input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_code)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
- exact(active_catalog_storage_key_before s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early (f_equal snd Data) Domain Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(active_catalog_storage_key_before s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(catalog_code_mark_before u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia) Key Mark)as(Marked & Done).
pose proof(mapped_preserved _ _ _ _ Mark Mu)as Mm.
exact(active_catalog_storage_key_before mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia) ltac:(lia) Early (f_equal snd Final) DomainFinal ByteFinal (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Qz13bc.

Module Qz13bd.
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
Import Qz13ba Qz13a0 Qz13bc Qz118e Qze31 Qz118b Qzd65 Qzdf7 Qze41 Qz621 Qze40 Qz8b7 Qz8f2 Qz1c3 Qz23 Qz44f Qzbfc Qz906 Qz54 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Theorem system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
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
{ apply(system_owned_catalog_account_before input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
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
pose proof(output_active_catalog_get_code_before input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_before_same_frame post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qz13bd.

Module Qz13be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e5 Qz1191 Qz118b Qzd64 Qz8b7 Qzdfe Qze18 Qz621 Qze01 Qzdc8 Qze05 Qz8cc Qzde Qz184 Qz3d2 Qz1c3 Qz44f Qz8f2 Qzd4 Qz54 Qz1c6 Qz5d5 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qzd65 Qze31 Qz13bd Qz13a0 Qze40 Qz118e Qz4a Qze77 Qze11 Qzd0e Qz870 Qz3e4 Qz17c Qzd66 Qzdf7 Qzd5e Qz1c7 Qzd6f Qz662 Qz670 Qzd60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Definition after_dispatch_recipient_code:=local_tail recipient_code_site.

Theorem system_dispatch_recipient_owned_catalog input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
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
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns.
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
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- split;[|exact FinalTables].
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
End Qz13be.

Module Qz13bf.
Import Qz8b7.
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
Import Qz13a9 Qzab6 Qz5bd Qzf7.
Theorem active_block_lookup_operand input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
has_word sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(memory(state_frame last)target=memory st target);now rewrite Eq.
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(actual_allocated_system_lookup_word start sys target M (declaration_base _ _ _ D) Sys Target)as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_process_unchecked_system_transaction) sys after_block_read before Cs ltac:(vm_compute;reflexivity) AtW)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post));exact Nib. }
destruct Gw as(hp & old & fresh & Hp & _ & Hi & BsFit & TxFit & _).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(witness_word_kept before done_ target rv (path_code _ _ (proj1 M) _ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia) N Nlo Sp U P Read ltac:(lia)). }
change(memory(state_frame last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(state_frame before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept (n2w 88)(w2n bs+80-88)target);[change(memory(state_frame en)target=memory st target);now rewrite Entry|left;unfold withdrawal_block_regions;right;right;right;right;right;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qz13bf.

Module Qz13c0.
Import Qz8b7.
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
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qz1196 Qz13bf Qze40 Qzd5d.
Theorem dispatch_ext_code_operand input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
has_word sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction_words mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & Wa).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:framed_table_word owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\memory result target=memory after target).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|change(memory(state_frame result)target=memory after target);now rewrite Hit].
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction_words m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & Wz).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
destruct(dispatch_block_lookup_words input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time)as(End & Wb).
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(state_frame result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(reached_trans _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(active_block_lookup_operand input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P (message_group_block_rows z bs pl rows n bo arr tx log builder msg fence first owns Cover G3) Floor K3 Low ltac:(lia) Read Time Target),(Wz target Obs).
change(memory(state_frame m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr & Wr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(state_frame ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv target (path_mapped _ _ _ _ M Root) (message_group_block_rows lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl) Buf (proj1 Order)(proj2 Order) Code ltac:(lia) ltac:(lia)).
pose proof Gr as(h2 & _o & _f & _w & H2 & _ & _ & Bf & Tf & Mf & Mt & End & _);unfold heap_ptr_at in H,H2;rewrite H in H2;injection H2 as <-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(state_frame mark)target=memory ex target);now rewrite Entry.
Qed.
End Qz13c0.

Module Qz13c1.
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
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09.
Import Qze2b Qze41 Qze31 Qze18 Qzdc8 Qzdfe Qzdc9 Qze06 Qz3e4 Qz870 Qze08 Qze05 Qzd0e.
Import Qze53 Qze58.
Import Qz13c0.
Theorem system_dispatch_startup_operand input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
dispatch_order en(child+n2w 112)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
has_word sys(strlit "target")operand ->gas_cell en msg 104=panSem.Word operand ->
gas_cell ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _ & Field104 & _);rewrite Field104 in Op;injection Op as <-;rewrite Field in Target;injection Target as <-.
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
pose proof(dispatch_ext_code_operand input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call Targ ltac:(unfold sourceBase in Low;lia) High)as Hold.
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
destruct(delegation_guard_startup input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R)as[Disabled|Same].
all:change(gas_cell(state_frame ended)msg 168=panSem.Word(n2w 1) \/memory(state_frame ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+ change(memory(state_frame gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(state_frame ex)ptr=memory en ptr);now rewrite Frame,Eq.
+ pose proof G as(hp0 & o & f & w & _ & _ & Hi & Bf0 & Tf0 & Mf0 & Top0 & Hf & _);change(w2n heap_limit)with scratchStart in Hi;lia.
+ intro E;pose proof(f_equal (@w2n 64) E)as V;rewrite frame_slot_offset in V by(pose proof(w2n_lt hp);lia);lia.
+ intro E;pose proof(f_equal (@w2n 64) E)as V;rewrite frame_slot_offset in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz13c1.

Module Qz13c2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qze1f Qze0b Qz1194 Qzd64 Qz118e Qz118b Qz8b7 Qzde Qz4a Qz4d Qz159 Qz4f Qz18 Qz1e Qz5 Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate.

Theorem returning_delegation_fee_catalog_before {F}(s t:state 64 F) child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(fee_for fee,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(active_catalog_older_frame_before s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A (conj(N.le_refl _)Limit) Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz13c2.

Module Qz13c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze20 Qze0c Qzd66 Qzd65 Qz6aa Qzd5d Qzc08 Qz8c5 Qzd60 Qzc0c Qzd5f Qzc06 Qz670 Qz159 Qz4f Qz184 Qze0b Qz54 Qz1 Qzd4 Qz5 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate.

Theorem warm_message_retains_peers {F}(s t:state 64 F) child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_warm,s)=(None,t) ->
exists hp old fresh warm,heap_ptr_at s hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
instance_group s hp owns((old++fresh)++warm) /\
List.NoDup(map table_address((old++fresh)++warm)) /\
forall peer b len a,List.In peer((old++fresh)++warm) ->table_address peer<>tab ->
instance_segments peer b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G Run.
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
destruct G as(hp & old & fresh & warm & Ptr & A & Limit & Bs & Tx & Msg & Top & End
& Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds).
destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & item & post & Found & Row).
pose proof Row as((_ & Field) & Width & Stride).
change(gas_cell s msg 152=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item ((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:instance_ready setter hp item).
{ change(instance_ready(state_frame setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(state_frame setter));rewrite Input;exact M. }
assert(P:heap_ptr_at setter hp).
{ change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact Ptr. }
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact Block|split;[exact Tr|split;[exact Warm|split;[exact Group|split;[exact Unique|]]]]]].
intros peer b len a InPeer Diff Segment Cell.
pose proof(proj1(proj1 Group peer InPeer))as ReadyPeer.
pose proof ReadyPeer as(Floor & W & Str & Contents).
destruct(table_contents_segments _ _ _ _ _ _ Contents Floor Str b len Segment)as(Low & Length & High).
assert(Away:forall c bytes,instance_segments item c bytes ->segment_apart b len c bytes).
{ intros c bytes Chosen.
exact(proj2 Group item peer InItem InPeer ltac:(congruence) b len c bytes Segment Chosen). }
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Output,<-Input.
exact(instance_setter_observes_segment setter last hp item key (n2w 1) rv b len R Ms P Limit
ltac:(now rewrite <-Addr) Key V Low Length High Away SetRun a Cell).
Qed.
End Qz13c3.

Module Qz13c4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0c Qze21 Qz13c3 Qze40 Qzd66 Qzd65 Qzd64 Qz8b7 Qz118b Qz111f Qz114b Qz114a Qz1157 Qz118d Qz118e Qz114e Qz1180 Qz114d Qz114c Qz10e4 Qzc0c Qz6aa Qzd5d Qz8c5 Qzd5e Qzd60 Qzc08 Qzc06 Qz662 Qz670 Qz159 Qz4f Qz184 Qze0b Qz64c Qz5bc Qz334 Qz3ab Qz17c Qz107e Qz54 Qz1 Qzd4 Qz5 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition warm_catalog_family f := bool_decide(f=strlit "warm_address") || setter_family f.
Example warm_catalog_globals_checked:
forallb(fun k=>forallb(Qz17c.entry_ok k warm_catalog_family)(functions guestAst) &&
keeps_key k warm_catalog_family delegated_warm)
[strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem warm_message_retains_fenced_catalog {F}(s t:state 64 F) child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
ceiling<=w2n tab ->
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
apply(Observe b len L Size);[pose proof(proj1 Reads b len D);lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:instance_ready t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item) _ Content (proj1 Span) W eq_refl Domain Byte).
intros b len a S C;destruct(table_contents_segments _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2 Reads item Index Ready b len S);lia|exact C]. }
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
exact(catalog_reads_before_frame s t hp top directory segments segments records zones ceiling item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End Qz13c4.

Module Qz13c5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze22 Qz13c2 Qz13c4 Qz118e Qz1194 Qzd65 Qzd66 Qze40 Qz8b7 Qzde Qz184 Qze0b Qzaa3 Qz118b Qz159 Qz662 Qz670 Qzd4 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz1 Qz54 Qze3 Qz2ac.

Open Scope N_scope.
Local Opaque evaluate.

Theorem finished_warming_catalog {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
exact(proj2(active_catalog_older_frame_before copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge Before.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(returning_delegation_fee_catalog_before s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write Before.
exact(proj2(warm_message_retains_fenced_catalog s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory (w2n fence) Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End Qz13c5.

Module Qz13c6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz13be Qz118b Qzd64 Qz8b7 Qz1194 Qz118e Qz184 Qz4a Qze11 Qzde Qz3d2 Qz107e Qzdc9 Qze06 Qze0b Qze2a Qze23 Qze10 Qzd62 Qze01 Qze1e Qzaa3 Qz9d Qz54 Qze3 Qz81 Qze1 Qz18 Qz1e Qz5 Qz3 Qz13c5 Qzd66 Qz662 Qzd65 Qzd4 Qz159 Qz4f Qz7ca Qz1c7 Qz1 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Definition dispatch_catalog_after_address_copy {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).

Theorem dispatch_catalog_through_delegation_copy {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->
dispatch_catalog_after_address_copy s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold dispatch_catalog_after_address_copy.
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
pose proof(withdrawal_catalog_before_same_frame s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]].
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
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
refine(finished_warming_catalog copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) _ Tail).
exact(allocated_message_query hp stop owns Al Room).
Qed.
End Qz13c6.

Module Qz13c7.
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
Import Qz13bd Qz13a0 Qz118e Qze1e Qze2a Qz9a6 Qze0b Qzaa3 Qzd65 Qzd62 Qz8b7 Qzd66 Qz662 Qz8f2 Qz621 Qzdf7 Qz1c3 Qz23 Qz8b8 Qz81 Qze1 Qz2ac Qz5 Qz3 Qz1 Qz18 Qz1e Qze3 Qz54 Qz5d5 Qz1c6 Qz44f.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

Theorem delegated_code_owned_catalog_before input ctxt s0 k out sys dispatch warmed fin key stop lower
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
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post.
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
pose proof(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qz13c7.

Module Qz13c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz139a Qz118e Qz107e Qze27 Qze29 Qze51 Qze1e Qz621 Qz4e8 Qzde Qz4a Qze0b Qze09 Qz17c ProtectedGlobal Qz2b5 Qzd4 Qzd66 Qzd65 Qz8b7 Qz1c7 Qz159 Qz4f Qz54 Qz5d5 Qz1c6 Qz378 Qz2ac Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qze3 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false].
Example delegated_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.

Local Lemma dispatch_catalog_message_frame (s t:state 64 F) p res depth:
forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k depth) p (Check k In) s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(catalog_outside_message_frame s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover (path_mapped _ _ _ _ M At) G Bound Ptr Top Domain Byte
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.

Theorem delegated_result_catalog_before (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(delegated_result_tail,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(delegated_result_tables en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem final_dispatch_catalog_before (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(finished_dispatch_tables start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.
End Qz13c8.

Module Qz13c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13c6 Qz13c7 Qz13c8 Qz13be Qz118e Qze25 Qze09 Qz13a0 Qze23 Qze10 Qze1e Qze0b Qz4e8 Qzde Qz3d2 Qz621 Qze01 Qzd65 Qzd66 Qzd62 Qz8b7 Qzdf7 Qz8f2 Qz1c3 Qz23 Qz450 Qzd4 Qz44f Qz5d5 Qz1c6 Qz8b8 Qz54 Qz2ac Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qze3 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem normal_system_dispatch_owned_catalog input ctxt s0 k out sys dispatch ended post resumed lower rv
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
dispatch_catalog_after_address_copy post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_before ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_before ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intros s At Tables Catalog Final.
destruct(final_dispatch_catalog_before dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split.
- change(message_tables_owning(state_frame ended)bs tx msg fence first base);now rewrite Frame.
- exact(withdrawal_catalog_before_same_frame last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before). }
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- exact(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(delegated_code_owned_catalog_before input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & Tables & Code).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(delegated_result_catalog_before dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
apply(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qz13c9.

Module Qz13ca.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import Qze47 Qze04 Qz139c Qzd66 Qz107e Qz118e Qzd65 Qzd64 Qz8b7 Qze40 Qz8b1 Qzddd Qz159 Qz3b4 Qz1da Qz7ca Qz55 Qze3 Qz54 Qz1c7 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate.

Theorem prepared_owned_catalog_after_child {F}(after finish final:state 64 F) child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
journal_child_exit false after finish final (ValWord child) ->
active_child finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->
message_tables_owning finish bs tx msg fence first owns ->
withdrawal_catalog_before finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish.
Proof.
intros Cover (launch & At & Data & Run) Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(reached_domain _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(Qz7ca.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Top:heap_ptr_at launch hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(owned_catalog_heap_frame finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Names))as(Warm & Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold active_child;now rewrite Names|]]].
exact(conj Warm(conj Before Mem)).
Qed.
End Qz13ca.

Module Qz13cb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qz13c6 Qze24 Qze25 Qzaa3 Qz118e Qz1194 Qzd65 Qzd64 Qz8b7 Qzd66 Qze40 Qz159 Qz4f Qz1e Qz2ac Qz18 Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.

Theorem exceptional_delegation_owned_catalog {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->dispatch_catalog_after_address_copy s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M (gate & ended & Here & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns).
rewrite Exit;exact(raised_delegation_tables gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & ws & Ptr & Al & High & _).
assert(Top:heap_ptr_at last h)by(unfold heap_ptr_at;rewrite Globals;exact Ptr).
pose proof(proj2(active_catalog_older_frame_before copied last h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Mc Block Catalog Ptr Top Al (conj(N.le_refl _)High) Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(withdrawal_catalog_before_same_frame last t bs pl rows n bo arr tx log buf cell directory floor _ (eq_trans Exit End) Last).
Qed.
End Qz13cb.

Module Qz13cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz1 Qzde Qz4a Qzd4 Qz8b0 Qz899 Qz8b1 Qzf3e Qz173 Qz8c Qz51 Qz50 Qz378 Qz1c6 Qz8f Qz8b2 Qz81 Qze1 Qz64e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qzf40 Qze26 Qzd66 Qz4f Qz159 Qz2ac Qzde9 Qz2b5 Qz3c9.
Lemma heap_away_child child a:frame_record child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L & Bound & _) Low i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma refill_call_heap_word {F}(s t:state 64 F)child a:
mapped s ->frame_record child ->active_child s child ->w2n a<scratchStart ->evaluate(refill_call,s)=(None,t) ->
locals t=locals s /\active_child t child /\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & _ & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in *.
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L0).
destruct(active_frame_read en child 192 M Fr Ev ltac:(lia) eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(function_body guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(active_child mid child);unfold active_child;rewrite(full_globals_sound _ _ (preserves_key_sound _ 0) _ Check en mid _ (proj1 M) Body);exact Ev|].
apply(refill_frame_writes en mid child left spill v Ev L0 S Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma halt_call_heap_word {F}(s t:state 64 F)child err a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "perr")err ->w2n a<scratchStart ->
evaluate(halt_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & A & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Err;rewrite Err in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L0).
destruct(active_frame_read en child 184 M Fr Ev ltac:(lia) eq_refl)as(spent & S).
apply(halt_frame_writes en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma cleanup_heap_word {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
w2n a<scratchStart ->a<>(msg+n2w 48)%w ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & _ & Wu).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_heap_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_heap_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply(heap_away_child child a Fr Low);lia].
Qed.
End Qz13cc.

Module Qz13cd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz1 Qzde Qz4a Qzd4 Qz8b0 Qz899 Qz8b1 Qzf3e Qz173 Qz8c Qz51 Qz50 Qz378 Qz1c6 Qz8f Qz8b2 Qz81 Qze1 Qz64e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qzf40 Qze26 Qzd66 Qz4f Qz159 Qz2ac Qzde9 Qz2b5 Qz3c9.
Import Qz13cc Qz54 Qz36d Qzf3e Qzf3f Qzf41 Qze45 Qz5d5 Qz2e0 Qzddc.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cleanup_message_tables {F}(s t:state 64 F) child bs tx msg fence first owns bank err rv:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores Checks s t _ (proj1 M) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_fields_frame s t bs tx msg fence first owns hp hp [48] _ Reg G H _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- intros i [<-|[]];lia.
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- intros a Bound Away;exact(cleanup_heap_word s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48 (or_introl eq_refl)) Run).
Qed.
Theorem matched_handler_tables {F}(start h t:state 64 F) lower child bs tx msg fence first owns rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
owns fence(w2n first-w2n fence) ->message_tables_owning h bs tx msg fence first owns ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->message_tables_owning t bs tx msg fence first owns.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(handler_message_region start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
assert(Gu:message_tables_owning u bs tx msg fence first owns)by(change(message_tables_owning(state_frame u)bs tx msg fence first owns);now rewrite Frame).
apply(cleanup_message_tables u t child bs tx msg fence first owns bank err rv (mapped_preserved _ _ _ _ Call Mh) Fr);try assumption.
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;rewrite Names;exact Msg.
- unfold has_word;rewrite Names;exact Bank.
- unfold has_word;rewrite Names;exact Err.
Qed.
End Qz13cd.

Module Qz13ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.

Theorem matched_handler_footprint {F}(start h t:state 64 F) lower child msg rv keys:
forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)keys=true ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
(forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(handler_message_region start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
pose proof(mapped_preserved _ _ _ _ Call Mh)as Mu.
split.
- intros k I;rewrite forallb_forall in Check.
rewrite(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores (Check k I) u t _ (proj1 Mu) Rest).
now rewrite(f_equal (@globals _ _) Frame:globals u=globals h).
- assert(Evu:active_child u child)by(change(active_child(state_frame u)child);now rewrite Frame).
assert(Msgu:has_word u(strlit "msg")msg)by(unfold has_word;now rewrite Names).
assert(Banku:has_word u(strlit "prep_reservoir")bank)by(unfold has_word;now rewrite Names).
assert(Erru:has_word u(strlit "perr")err)by(unfold has_word;now rewrite Names).
intros a Older Away;rewrite(cleanup_heap_word u t child msg bank err rv a Mu Fr Evu Msgu Banku Erru Older Away Rest).
now rewrite(f_equal (@memory _ _) Frame:memory u=memory h).
Qed.
End Qz13ce.

Module Qz13cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cd Qz13ce Qz139a Qz118e Qz1194 Qzd65 Qzd64 Qz8b7 Qz107e Qz5d5 Qz8b1 Qzf3e Qz36d Qze45 Qz4f Qz159 Qzde Qz4a Qzd66 Qz2b5 ProtectedGlobal Qz17c Qz1 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.

Definition cleanup_catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false].
Example cleanup_checks_catalog:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)cleanup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_handler_owned_catalog {F}(start h t:state 64 F) lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
message_tables_owning h bs tx msg fence first owns ->
withdrawal_catalog_before h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(matched_handler_tables start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(matched_handler_footprint start h t lower child msg rv cleanup_catalog_keys cleanup_checks_catalog
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(catalog_outside_message_frame h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte (Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) _).
intros a Older Away;apply Words.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz13cf.

Module Qz13d0.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Section UniqueSite.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Definition children_safe(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>off a && off b
|While _ _=>false
|Dec _ _ _ b=>off b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f && off b
|Call _ f _=>outside f|_=>true end.
Definition single_choice(p:prog 64):bool:=match p with
|Seq a b=>off a ||off b
|While _ b=>off p
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f ||off b
|_=>true end.
Definition separated(p:prog 64):bool:=if mark p then children_safe p else single_choice p.
Hypothesis closed:forallb(excluded_entry mark outside)(functions guestAst)=true.
Local Opaque guestAst guest_table evaluate.
Lemma no_marked_child {F} p (s:state 64 F) q t:code s=guest_table ->children_safe p=true ->child_run p s q t ->off q=true.
Proof.
intros C Q H;destruct H;cbn[children_safe]in Q.
- exact Q.
- exact(proj1(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- apply andb_true_iff in Q as[A B];destruct(negb _);assumption.
- apply(excluded_body mark outside closed _ _ _ _ _ _ C H);destruct kind as[[dst [[tag [k h]]|]]|];cbn[children_safe]in Q;try exact Q;exact(proj1(proj1(andb_true_iff _ _)Q)).
- apply(excluded_body mark outside closed _ _ _ _ _ _ C H);exact(proj1(proj1(andb_true_iff _ _)Q)).
- discriminate Q.
- discriminate Q.
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
Qed.
Lemma call_child_deterministic {F}(s:state 64 F) f args a x rt b y sh:
Qz81.entry_call s f args a x rt ->Qz81.entry_call s f args b y sh ->a=b /\ x=y.
Proof. intros(v & V & L & _)(w & W & R & _);rewrite V in W;injection W as <-;rewrite L in R;now injection R. Qed.
Lemma live_child_unique {F} p(s:state 64 F)q t r u:
code s=guest_table ->single_choice p=true ->child_run p s q t ->child_run p s r u ->off q=false ->off r=false ->q=r /\t=u.
Proof.
intros C Safe A B;destruct A;inversion B;subst;cbn[single_choice]in Safe;intros Q R;
try solve[split;congruence|apply orb_true_iff in Safe;intuition congruence].
all:try match goal with E:Qz81.entry_call ?st ?f ?args ?a ?ls ?rt,G:Qz81.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
first [constr_eq E G;fail 1|destruct(call_child_deterministic _ _ _ _ _ _ _ _ _ E G)as[? ?];subst] end.
all:try solve[split;congruence].
all:try solve[apply orb_true_iff in Safe as[Name|Suffix];[match goal with E:Qz81.entry_call _ _ _ ?b _ _,No:off ?b=false |- _=>pose proof(excluded_body mark outside closed _ _ _ _ _ _ C E Name);congruence end|congruence]].
1: rewrite H in H6;injection H6 as <-;split;reflexivity.
all:apply orb_true_iff in Safe as[Name|Suffix];try congruence.
all:match goal with E:Qz81.entry_call _ _ _ ?b _ _,N:off ?b=false |- _=>assert(X:off b=true)by(eapply excluded_body;[exact closed|exact C|exact E|exact Name]);congruence end.
Qed.
End UniqueSite.
End Qz13d0.

Module Qz13d1.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Import Qz13d0 Qz32a Qz4f9.
Section UniqueExecution.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Hypothesis closed:forallb(excluded_entry mark outside)(functions guestAst)=true.
Context {F:Type}.
Inductive focused(p:prog 64)(s:state 64 F):prog 64->state 64 F->Prop:=
| focus_here:focused p s p s
| focus_next q t r u:mark p=false ->single_choice mark outside p=true ->child_run p s q t ->off q=false ->focused q t r u ->focused p s r u.
Lemma focus_extend p s a x q t:focused p s a x ->mark a=false ->single_choice mark outside a=true ->child_run a x q t ->off q=false ->focused p s q t.
Proof. intro Path;induction Path;intros;[eapply focus_next;eauto;constructor|eapply focus_next;eauto]. Qed.
Lemma marked_focused root start p s:code start=guest_table ->
(forall q u,reached root start q u ->separated mark outside q=true) ->
reached root start p s ->off p=false ->focused root start p s.
Proof.
intros C Check At;induction At as[|a x q t Before IH Edge];intros Live;[constructor|].
pose proof(path_code _ _ C _ _ Before)as Cx.
assert(P:off a=false)by(destruct(off a)eqn:A;[assert(Dead:off q=true)by(exact(exclusion_step mark outside closed _ _ _ _ Cx Edge A));congruence|reflexivity]).
pose proof(Check _ _ Before)as Safe;unfold separated in Safe;destruct(mark a)eqn:Mark.
- assert(Dead:off q=true)by(exact(no_marked_child mark outside closed _ _ _ _ Cx Safe Edge));congruence.
- exact(focus_extend _ _ _ _ _ _ (IH P) Mark Safe Edge Live).
Qed.
Lemma focused_unique p s q t:focused p s q t ->mark q=true ->code s=guest_table ->
forall r u,focused p s r u ->mark r=true ->q=r /\t=u.
Proof.
intro A;induction A as[p s|p s a x q t M Choice Edge Live More IH];intros End C r u B Other;inversion B;subst;try solve[congruence|auto].
match goal with E:child_run p s ?b ?y, L:off ?b=false |- _=>
destruct(live_child_unique mark outside closed p s a x b y C Choice Edge E Live L)as[Eq St];subst end.
eapply IH;[exact End|exact(child_code _ _ _ _ C Edge)|eassumption|exact Other].
Qed.
Theorem unique_marked_state root (start:state 64 F) p s t:
code start=guest_table ->guest_sites(fun a=>negb(separated mark outside a))root=[] ->mark p=true ->
reached root start p s ->reached root start p t ->s=t.
Proof.
intros C Static Mark A B.
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(separated mark outside a)eqn:Q;[reflexivity|].
assert(Bad:negb(separated mark outside a)=true)by(now rewrite Q).
pose proof(reached_selected (fun z=>negb(separated mark outside z)) _ _ _ _ C V Bad)as In;rewrite Static in In;contradiction. }
assert(Live:off p=false)by(destruct p;cbn[off excludes_site];rewrite Mark;reflexivity).
exact(proj2(focused_unique _ _ _ _ (marked_focused _ _ _ _ C All A Live) Mark C _ _ (marked_focused _ _ _ _ C All B Live) Mark)).
Qed.
End UniqueExecution.
End Qz13d1.

Module Qz13d2.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz1e Qzcc1 Qzcb8 Qz876.
Definition beacon_site_mark(p:prog 64):=match p with
| Seq(Call _ f (Var Global k::_)) _=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Definition outside_beacon:=outside_names(List.map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block"]).
Example beacon_unique_check:
forallb(excluded_entry beacon_site_mark outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated beacon_site_mark outside_beacon p)) Qz1e.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
End Qz13d2.

Module Qz13d3.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Definition preparation_mark(p:prog 64):=match p with If _ (DecCall _ _ f [] _) _=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Definition above_system:=map strlit ["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"].
Definition outside_preparation:=outside_names(map strlit ["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++above_system).
Definition preparation_conflict p:=negb(separated preparation_mark outside_preparation p).
Lemma unique_system_site {F} mark p(sys s t:state 64 F):
forallb(excluded_entry mark outside_preparation)(functions guestAst)=true ->
forallb(excluded_entry (fun q=>negb(separated mark outside_preparation q))(outside_names above_system))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside_preparation q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys p s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=function_body guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside_preparation q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside_preparation q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside_preparation p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside_preparation Closed root sys p s
(marked_focused mark outside_preparation Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside_preparation Closed root sys p t C Safe B Live) Hit)).
Qed.
Example preparation_unique_tables:
forallb(excluded_entry preparation_mark outside_preparation)(functions guestAst)=true /\
forallb(excluded_entry preparation_conflict (outside_names above_system))(functions guestAst)=true /\
excludes_site preparation_conflict (outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem unique_system_preparation {F}(sys s t:state 64 F):
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys preparation s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys preparation t ->s=t.
Proof. destruct preparation_unique_tables as(A & B & C);exact(unique_system_site preparation_mark preparation sys s t A B C eq_refl). Qed.
Import Qz329.
Example prepared_unique_tables:
forallb(excluded_entry prepared_mark outside_preparation)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated prepared_mark outside_preparation q))(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated prepared_mark outside_preparation q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem unique_system_prepared {F}(sys s t:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys prepared s ->reached(function_body guestFn_process_unchecked_system_transaction)sys prepared t ->s=t.
Proof. destruct prepared_unique_tables as(A & B & C);exact(unique_system_site prepared_mark prepared sys s t A B C eq_refl). Qed.
End Qz13d3.

Module Qz13d4.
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
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz5ff Qz13d3 Qz1398 Qz876 Qz628 Qz13d0 Qz318.
Import Qz13d1 Qz32b.
Local Definition outside_incorporation:=outside_names(strlit "process_unchecked_system_transaction"::above_system).
Local Lemma unique_incorporation_site {F} mark p(sys s t:state 64 F):
forallb(excluded_entry mark outside_incorporation)(functions guestAst)=true ->
forallb(excluded_entry (fun q=>negb(separated mark outside_incorporation q))(outside_names above_system))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside_incorporation q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys p s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=function_body guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside_incorporation q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside_incorporation q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside_incorporation p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside_incorporation Closed root sys p s
(marked_focused mark outside_incorporation Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside_incorporation Closed root sys p t C Safe B Live) Hit)).
Qed.
Example incorporate_once_checks:
forallb(excluded_entry system_incorporate_site outside_incorporation)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated system_incorporate_site outside_incorporation q))(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated system_incorporate_site outside_incorporation q))(outside_names above_system)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_incorporation_packet_floor input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv before packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys system_incorporate_then_mark before ->has_word before(strlit "out")packet ->
w2n arr+128<=w2n packet /\w2n bs+80<=w2n packet.
Proof.
intros D start Out Site U P Cut Run S CellFit Seen Held.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_before input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first &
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
destruct(shaped_one val Shape)as(packet0 & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
destruct(ordinary_wrapper_result_path wrapper returned msg ptr packet0 (proj1 Mw) Message Region Field Lo R)
as(proc & mid & child & post & ended & stop & _ & _ & _ & _ & _ & _ & _ & _ & MsgEnd & _).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct incorporate_once_checks as(One & Two & Three).
pose proof(unique_incorporation_site system_incorporate_site system_incorporate_then_mark sys _ before One Two Three eq_refl
(path_code _ _ (proj1 M) _ _ At) Next Seen)as <-.
unfold has_word in Held;rewrite bind_same in Held;injection Held as <-.
destruct Warm as(h & os & fs & ws & _ & _ & _ & BsEnd & TxEnd & Fence & _).
lia.
Qed.
End Qz13d4.

Module Qz13d5.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d1 Qz13d2 Qzc63.
Import Qz3b7 Qz8cc Qz4a6.
Import Qz13d4 Qz13d3.
Import Qz1da.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition starts_system_process(p:prog 64):=match p with
| Seq(If _ (Raise k _) panLang.Skip)(Seq panLang.Skip (Dec _ _ _ (Dec _ _ _ (DecCall _ _ f _ _))))=>
bool_decide(k=strlit "EvmErr") &&bool_decide(f=strlit "frame_open")
|_=>false end.
Local Abbreviation bad:=(fun p=>negb(separated starts_system_process outside_preparation p)).
Example process_entry_unique_checks:
forallb(excluded_entry starts_system_process outside_preparation)(functions guestAst)=true /\
forallb(excluded_entry bad (outside_names above_system))(functions guestAst)=true /\
excludes_site bad (outside_names above_system) body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_process_unique {F}(s x y:state 64 F):
code s=guest_table ->reached body s process_body x ->reached body s process_body y ->x=y.
Proof.
destruct process_entry_unique_checks as(Closed & Scopes & Body).
exact(unique_system_site starts_system_process process_body s x y Closed Scopes Body eq_refl).
Qed.
End Qz13d5.

Module Qz13d6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13d5 Qzdbd Qz44f Qzdf7 Qz8b8.
Definition system_child_keeps_words {F}(sys:state 64 F) lower bs pl rows n bo arr cell (protect:word 64->Prop):Prop:=
forall after last frame msg te tx log buf directory floor fence first target owns,
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached body sys process_child_tail after ->evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->has_word sys(strlit "target")target ->gas_cell after msg 24=Word target ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->gas_cell after frame 112=panSem.Word msg ->empty_message after msg te ->
leaf_table_slot after msg 152 first ->message_warm_handle after frame msg ->system_recipient_inputs after msg bs ->
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
message_tables_owning after bs tx msg fence first owns ->
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory after a.

Theorem system_process_words_from_child input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv (protect:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
system_child_keeps_words sys lower bs pl rows n bo arr cell protect ->
forall en end_ frame msg,reached body sys process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),end_) ->has_word en(strlit "msg")msg ->
forall a,protect a ->w2n a+8<=w2n msg ->memory end_ a=memory en a.
Proof.
intros D start Out Site U P Cut Run S CellFit Preserve en end_ frame message Enter Call Arg a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(returning_system_catalog_at_reserved_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_before_message input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
assert(CutTail:lower<=clock tailfin).
{ pose proof(reached_return_time _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:gas_cell after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(en=process)by(exact(system_process_unique sys en process (proj1(path_mapped _ _ _ _ Mo Site)) Enter Body));subst en.
rewrite Call in Process;injection Process as <- <-.
unfold has_word in Name;rewrite Arg in Name;injection Name as <-.
change(memory(state_frame end_)a=memory process a);rewrite MidFrame.
change(memory tailfin a=memory process a).
rewrite(Preserve after tailfin frame message te tx log buf directory floor fence first target owns Cover
(reached_trans _ _ _ _ _ _ Body TailAt) Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env (FirstChild First) Handle Recipient Ga Wa Ca a Protected Low).
apply BeforeBlock;exact Low.
Qed.
End Qz13d6.

Module Qz13d7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13d5 Qzdbd Qz44f Qzdf7 Qz8b8.
Import Qz13d6 Qzde Qz13ce Qz8b1 Qze45 Qz36d Qz4f.
Theorem system_child_catalog_words_from_dispatch input ctxt s0 k sys lower bs pl rows n bo arr cell (protect:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,protect a ->memory t a=memory s a) ->
(forall raised s t val child msg tx log buf directory floor fence first target owns,
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached body sys dispatch_body s ->evaluate(dispatch_body,s)=(preparation_outcome raised val,t) ->lower<=clock t ->
has_word sys(strlit "target")target ->gas_cell s msg 24=Word target ->frame_record child ->active_child s child ->
leaf_table_slot s msg 152 first ->dispatch_order s(child+n2w 168)%w ->gas_cell s child 112=Word msg ->system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
storage_key_order bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a) ->
system_child_keeps_words sys lower bs pl rows n bo arr cell protect.
Proof.
intros D start Sys U P Prepared Dispatch s t child msg te tx log buf directory floor fence first target owns Cover At Run Time Target TargetWord Sponge Order Floor BufLo BufFit Child Msg Layout Link Empty First Handle Inputs Group Tables Catalog a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as From.
pose proof(path_mapped _ _ _ _ M From)as Ms.
assert(Normal:forall finish,journal_child_exit false s finish t (ValWord child) ->
active_child finish child ->memory finish a=memory s a ->memory t a=memory s a).
{ intros finish (post & Site & Equal & Ready) Ev Same.
assert(Active:active_child post child)by(unfold active_child;rewrite(f_equal snd Equal:globals post=globals finish);exact Ev).
rewrite(Prepared post t child (reached_trans _ _ _ _ _ _ At Site) Active Ready Time a Protected),
(f_equal (fun pair=>fst pair a) Equal:memory post a=memory finish a);exact Same. }
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(system_prepare_dispatch_with_owned_catalog_before s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
Ms Layout Link Empty Inputs Handle Cover Tables Catalog Run)
as[Skip|(raised & dispatch & ended & val & finish & Enter & Eval & End & Journal & Ev & Slot & Recip & HandleD & Gr & Warm & Scans & Leaf & Active & Stable & depth & Prep & Depth & Same & DepthDispatch & Frame)].
- exact(Normal s Skip (proj1(proj2 Layout)) eq_refl).
- assert(Dmem:memory dispatch=memory s).
{ change(memory(state_frame dispatch)=memory s);rewrite Frame;exact(f_equal fst Same). }
pose proof(reached_return_time _ _ _ _ Enter)as Limit;rewrite Run,Eval in Limit;cbn[snd]in Limit.
assert(Tgt:gas_cell dispatch msg 24=Word target)by(unfold gas_cell;rewrite Dmem;exact TargetWord).
assert(SlotOrder:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ From Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Layout Depth Same DepthDispatch).
destruct(frame_record_room child (proj1 Layout))as(High & _);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Dispatch raised dispatch ended val child msg tx log buf directory floor fence first target owns Cover
(reached_trans _ _ _ _ _ _ At Enter) Eval ltac:(lia) Target Tgt (proj1 Layout) Ev (Leaf First) SlotOrder Slot Recip HandleD Order Floor BufLo BufFit Warm Scans a Protected Low)as Kept.
assert(Fin:memory finish a=memory s a).
{ change(memory(state_frame finish)a=memory s a);rewrite End;change(memory ended a=memory s a);now rewrite Kept,Dmem. }
destruct raised;[|exact(Normal finish Journal Active Fin)].
destruct Journal as(h & last & Visit & HF & EvalH & Tail & Names & Snap).
pose proof(reached_return_time _ _ _ _ Visit)as HTime;rewrite Run,EvalH in HTime;cbn[snd]in HTime.
pose proof(evaluate_clock _ _ _ _ EvalH)as StartH.
assert(Ah:active_child h child)by(change(active_child(state_frame h)child);now rewrite HF).
assert(Mh:has_word h(strlit "msg")msg)by(unfold has_word;now rewrite Names).
destruct(matched_handler_footprint start h last lower child msg (ValWord child) [] eq_refl M (declaration_base _ _ _ D) Un Pn
(reached_trans _ _ _ _ _ _ From Visit) ltac:(lia) (proj1 Layout) Ah Mh (Snap Stable) EvalH)as(_ & Words).
pose proof Tables as(hp & os & fs & ws & _ & _ & High & _ & _ & _ & Room & Fit & _).
change(w2n hp<=scratchStart)in High.
change(memory(state_frame t)a=memory s a);rewrite Tail;change(memory last a=memory s a).
rewrite(Words a ltac:(lia) ltac:(intros E;subst a;rewrite frame_slot_offset in Low by(pose proof(w2n_lt hp);lia);lia)).
change(memory(state_frame h)a=memory s a);rewrite HF;exact Fin.
Qed.
End Qz13d7.

Module Qz13d8.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz41a Qz3ab Qz335 ProtectedGlobal Qz334.
Import Qz603 Qz44d Qz44c Qz8.
Import Qz604 Qz5be Qz3ae Qz3ac Qz333 Qz3ad Qz332 Qz2f2 Qz318 Qz450.
Import Qz2ef Qz50c Qz2ac Qz44a.
Import Qz7c1 Qz9 Qz7c3 Qza Qz7c2 Qz3bc Qz9d Qz54.
Lemma decoder_alloc_prefix {F}(s u:state 64 F) name n tail hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached(DecCall name One(strlit "alloc")[Const n]tail)s input_call u ->
exists d,reached tail d input_call u /\memory d=memory s /\has_word d name hp /\
heap_ptr_at d(heap_next hp n) /\w2n hp+w2n n<=w2n(heap_next hp n)<=w2n heap_limit /\code d=guest_table.
Proof.
intros C Hp Hi Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?b ?st _ _=>exact(decoder_excluded b st u C (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ C En eq_refl) More) end end.
- lazymatch goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & Lookup & _)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite C in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)as(m & [= <-] & Narg & ->).
lazymatch goal with B:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
destruct(heap_alloc_return en fin n rv C Narg B)as(p & At & Room & Bound & -> & Mem & G);
assert(Cf:code fin=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C))end.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as <-.
eexists;split;[exact More|split;[exact Mem|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split;[unfold heap_ptr_at;cbn[globals set_var set_locals];rewrite G,FLOOKUP_UPDATE;reflexivity|auto]]]].
Qed.
Lemma decoder_declaration_frame {F}(s u:state 64 F) name sh e tail:
reached(Dec name sh e tail)s input_call u ->exists d,reached tail d input_call u /\state_frame d=state_frame s.
Proof.
intro Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst;eexists;split;[exact More|reflexivity].
Qed.
Lemma input_suffix_frame {F}(s u:state 64 F): code s=guest_table ->reached(Seq input_call after_decode)s input_call u ->s=u.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- destruct(reach_first _ _ _ _ More)as[(_ & ->)|(q & z2 & Edge2 & Rest)];[reflexivity|];inversion Edge2;subst.
+ lazymatch goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of Rest with reached ?b ?st _ _=>exact(decoder_excluded b st u C (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ C En eq_refl) Rest) end end.
+ exfalso;eapply decoder_excluded;[eapply path_code;[exact C|eapply reached_child;[apply reached_root|exact Edge2]]|exact(eq_refl:excludes_site decode_mark after_memory_init decode_handler=true)|exact Rest].
- exfalso;eapply decoder_excluded;[eapply path_code;[exact C|eapply reached_child;[apply reached_root|exact Edge]]|exact(eq_refl:excludes_site decode_mark after_memory_init after_decode=true)|exact More].
Qed.

Theorem post_fork_input_word {F}(s u:state 64 F)addr:
code s=guest_table ->allocated_through(w2n addr+8)(globals s) ->reached post_fork s input_call u ->
memory u addr=memory s addr /\allocated_through(w2n addr+8)(globals u).
Proof.
intros C (hp & H & Low & Hi) Path.
destruct(decoder_alloc_prefix s u _ _ _ hp C H Hi Path)as(b & B & Mb & _ & Hb & Lb & Cb).
destruct(decoder_alloc_prefix b u _ _ _ _ Cb Hb (proj2 Lb) B)as(d & D & Md & Z & Hd & Ld & CodeAtCall).
destruct Lb as(Rb & CapB);destruct Ld as(Rd & CapD);change(w2n hp+256<=w2n(heap_next hp(n2w 256)))in Rb;change(w2n(heap_next hp(n2w 256))+32<=w2n(heap_next(heap_next hp(n2w 256))(n2w 32)))in Rd.
change(reached(Seq clear_z32 (Dec (strlit "si") One (Const(n2w 0))(Dec(strlit "err_code")One(Const(n2w 0))(Seq input_call after_decode))))d input_call u)in D.
destruct(reach_first _ _ _ _ D)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- exfalso;eapply decoder_excluded;[exact CodeAtCall|exact(eq_refl:excludes_site decode_mark after_memory_init clear_z32=true)|exact More].
- lazymatch goal with E:evaluate(clear_z32,d)=(None,?m) |- _=>
destruct(dynamic_clear_range d m (Var Local(strlit "z32")) (Const(n2w 32)) _ 32 CodeAtCall Z eq_refl ltac:(vm_compute;reflexivity) ltac:(eapply N.le_trans;[exact Rd|apply N.lt_le_incl,w2n_lt]) E)as(_ & Gz & Mem);
assert(Cz:code m=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ E)CodeAtCall))end.
destruct(decoder_declaration_frame _ _ _ _ _ _ More)as(x & X & Fx).
destruct(decoder_declaration_frame _ _ _ _ _ _ X)as(y & Y & Fy).
assert(Cy:code y=guest_table)by(exact(eq_trans(f_equal (@code 64 F)Fy)(eq_trans(f_equal (@code 64 F)Fx)Cz))).
destruct(input_suffix_frame y u Cy Y).
pose proof(eq_trans(f_equal (@memory 64 F)Fy)(f_equal (@memory 64 F)Fx))as My.
pose proof(eq_trans(f_equal (@globals 64 F)Fy)(f_equal (@globals 64 F)Fx))as Gy.
change(memory y=memory z)in My;change(globals y=globals z)in Gy;split.
+ rewrite My,Mem by(left;lia);rewrite Md,Mb;reflexivity.
+ rewrite Gy,Gz;eexists;split;[exact Hd|lia].
Qed.
End Qz13d8.

Module Qz13d9.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7c2 Qz728 Qz727 Qz7c1 Qz44a.
Import Qz7c3 Qz13d8.
Definition enters_input_sequence(p:prog 64):=forall F root(start s u:state 64 F),code start=guest_table ->reached root start p s ->reached p s input_call u ->reached root start (Seq input_call after_decode)u.
Lemma input_sequence_skip a b:excludes_site decode_mark after_memory_init a=true ->enters_input_sequence b ->enters_input_sequence(Seq a b).
Proof.
intros X B F root start s u C At Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|].
inversion E;subst;[exfalso;exact(decoder_excluded _ _ _ (path_code _ _ C _ _ At) X T)|].
eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma input_sequence_decl k sh e b:enters_input_sequence b ->enters_input_sequence(Dec k sh e b).
Proof.
intros B F root start s u C At Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|].
inversion E;subst;eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma input_sequence_alloc k sh args b:enters_input_sequence b ->enters_input_sequence(DecCall k sh(strlit "alloc")args b).
Proof.
intros B F root start s u C At Path;pose proof(path_code _ _ C _ _ At)as Cs.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|];inversion E;subst.
- match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of T with reached ?body ?en _ _=>exact(decoder_excluded body en u Cs (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ Cs En eq_refl) T)end end.
- eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma input_sequence_here:enters_input_sequence(Seq input_call after_decode).
Proof. intros F root start s u C At Path;rewrite <-(input_suffix_frame s u (path_code _ _ C _ _ At) Path);exact At. Qed.
Lemma main_enters_input_sequence:enters_input_sequence(function_body guestFn_main).
Proof. repeat first[exact input_sequence_here|apply input_sequence_skip;[reflexivity|]|apply input_sequence_alloc|apply input_sequence_decl]. Qed.
Theorem reached_decoder_return {F}(start d c:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached Qz1e.entry_call start after_decode c.
Proof.
intros C At Run;destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(R:reached Qz1e.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
eapply reached_child;[eapply main_enters_input_sequence;[exact C|exact R|exact Tail]|apply seq_right_run;exact Run].
Qed.
End Qz13d9.

Module Qz13da.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1 Qz1c7 Qz8be Qz17c ProtectedGlobal Qz8db Qz8b9 Qz8bc Qzac7 Qzabc Qz7ca.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Lemma reached_system_fork_frame {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start sys s ->
exists u v ret last,reached Qz1e.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
reached Qz1e.entry_call start post_fork last /\state_frame last=state_frame v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz1e.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(reached_child _ _ _ _ _ _ From Edge)|split;[exact Frame|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]]].
Qed.
End Qz13da.

Module Qz13db.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz77f.
Import Qz876 Qz7c5 Qz7fa.
Import Qz8f5 Qz8b9 Qz5bd.
Definition system_crosses_decoder (q:prog 64):=forall F root(start s u:state 64 F) p,
mapped start ->reached root start q s ->reached q s p u ->system_body_marker p=true ->
exists d c,reached root start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c p u.
Lemma system_crosses_sequence a b:system_body_marker(Seq a b)=false ->excludes_site system_body_marker outside_system a=true ->
system_crosses_decoder b ->system_crosses_decoder(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) X Tail);congruence.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma system_crosses_declaration k sh e b:system_crosses_decoder b ->system_crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma system_crosses_allocation k sh args b:system_body_marker(DecCall k sh(strlit "alloc")args b)=false ->
system_crosses_decoder b ->system_crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At)) as C.
match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ C En eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ (proj1 header_excludes_system) q en p u C No Tail);congruence end.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma system_crosses_input:system_crosses_decoder(Seq input_call after_decode).
Proof.
intros F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) input_call _ p u (proj1(path_mapped _ _ _ _ M At)) eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem post_fork_crosses_decoder:system_crosses_decoder post_fork.
Proof. repeat first[exact system_crosses_input|apply system_crosses_sequence;[reflexivity|reflexivity|]|apply system_crosses_allocation;[reflexivity|]|apply system_crosses_declaration]. Qed.
End Qz13db.

Module Qz13dc.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e6 Qz7e5 Qz7a7 Qz289.
Import Qzbe1 Qzbe0.
End Qz13dc.

Module Qz13dd.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz7a7.
Import Qz7bf.
Definition ssz_offset_buffer {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\allocated_through(w2n scratch+64)(globals s).
Theorem initialized_ssz_offset_buffer {F}(s t:state 64 F) ret:mapped s ->ssz_offset_buffer s ->
evaluate(function_body guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->ssz_offset_buffer t.
Proof.
intros M (old & S & hp & H & Gap & Fit) E.
change(evaluate(Seq ssz_initial_guard (Seq(allocate_global_bytes(strlit "ssz_len_chunk")32)(Seq(allocate_global_bytes(strlit "ssz_offs")64)ssz_after_offsets)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(ssz_initial_guard,s)) as[r a] eqn:Guard in E.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) ssz_initial_guard eq_refl s a r (proj1 M) Guard) as Data.
destruct r as[r|] in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(mapped_preserved _ _ _ _ Guard M) as Ma;destruct(returning_sequence(allocate_global_bytes(strlit "ssz_len_chunk")32) _ a t ret eq_refl E) as(b & First & E1).
destruct(returning_sequence(allocate_global_bytes(strlit "ssz_offs")64) _ b t ret eq_refl E1) as(c & Second & Tail).
destruct(allocate_global_layout a b _ 32 hp (proj1 Ma) ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H) Fit eq_refl First) as(Room1 & Hi1 & _ & G1).
set(scratch:=heap_next hp(n2w 32)) in *;pose proof(mapped_preserved _ _ _ _ First Ma) as Mb.
destruct(allocate_global_layout b c _ 64 scratch (proj1 Mb) ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity) Hi1 eq_refl Second) as(Room2 & Hi2 & _ & G2).
pose proof(mapped_preserved _ _ _ _ Second Mb) as Mc.
assert(Floor:allocated_through(w2n scratch+64)(globals c)) by(exists(heap_next scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(run_keeps_key _ _ ssz_allocations_preserve_offsets (ssz_after_offsets,c) (proj1 Mc) eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(credit_check_sound _ (unrelated_heap_floor _) allocator_only (allocator_heap_floor _) ssz_after_offsets eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End Qz13dd.

Module Qz13de.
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
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7bf Qz7c0 Qz7c1 Qz3b7 Qza.
Import Qz13dd Qz927 Qz13a4 Qz7c2 Qz8e9 Qzab6.
Theorem fork_target_ssz_workspace {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->
fork_target_mark p=true ->reached Qz1e.entry_call s p u ->ssz_offset_buffer u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_target_nibble first_initializer _ entry u p Mark Early C eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem) C) as Ca.
destruct(before_target_nibble sha_start _ a u p Mark Early Ca eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha) Ca) as Cb.
destruct(before_target_nibble sponge_start _ b u p Mark Early Cb eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) as Cc.
destruct(before_target_nibble ssz_start after_ssz_startup c u p Mark Early Cc eq_refl eq_refl T3) as(d & SSZ & T4).
destruct workspace_path_checks as(_ & Pre & Post & PostSafe & Ex & NoInit & Marks & Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(run_keeps_key _ _ Pre (sponge_start,b) Cb eq_refl _ _ Sponge) as Z3.
pose proof(run_keeps_key _ _ Pre (sha_start,a) Ca eq_refl _ _ Sha) as Z2.
pose proof(run_keeps_key _ _ Pre (first_initializer,entry) C eq_refl _ _ Mem) as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as(hp & Hp & Lo & Hi).
assert(Old:ssz_offset_buffer c) by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(64<=w2n hp<=w2n heap_limit);change(2701132496<=w2n hp) in Lo;lia]]).
destruct(ordinary_call_exit _ _ _ _ _ SSZ Logic.I) as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_init")=Some([],(function_body guestFn_ssz_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc Fn Look) as ->.
assert(Mc:mapped c) by(exact(mapped_preserved _ _ _ _ Sponge (mapped_preserved _ _ _ _ Sha (mapped_preserved _ _ _ _ Mem M)))).
destruct(initialized_ssz_offset_buffer (set_locals ls2(dec_clock c)) z rv Mc Old Run) as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cc) as Cz.
set(d:=set_locals(locals c)z) in T4.
exists scratch;split;[rewrite(proj2(reached_keeps_key _ _ Post after_ssz_startup d p u Cz PostSafe T4));exact Sc|].
refine(runtime_heap_floor after_ssz_startup d (w2n scratch+64) Cz _ fork_target_mark ltac:(vm_compute;reflexivity) Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_ssz_startup d q y Cz NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz13de.

Module Qz13df.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qz8bc Qz13a4 Qz13a5 Qz8e9 Qz44f Qz2b5.
Import alignment.
Import Qz13de Qz7c2.
Definition target_ssz_check k:=keeps_key(strlit "ssz_offs")after_ssz_calls(Seq(allocate_global_bytes k 24)(target_suffix k)).
Example target_ssz_checks:forallb target_ssz_check system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returned_fork_target_ssz_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord scratch) /\w2n scratch+64<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_ssz_workspace start u _ M B Zero Chosen Reach)as(scratch & Word & hs & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct workspace_path_checks as(_ & _ & ClosedSSZ & _).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(run_keeps_key _ _ ClosedSSZ (_,u) (proj1 Mu) Q _ _ Body);exact Word.
Qed.
End Qz13df.

Module Qz13e0.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7c7 Qz1f1.
Import Qzbdd.
Definition stateless_input_word_bytes input (start final:state 64 HostMemory) base scratch addr (cell:word_lab 64):=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists entry last ret,memory entry addr=cell /\reached Qz1e.entry_call start stateless_decoder_body entry /\
evaluate(stateless_decoder_body,entry)=(Some(panSem.Return ret),last) /\memory final=memory last /\
has_word entry(strlit "p")base /\has_word entry(strlit "len")(n2w(LENGTH input)) /\
FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\heap_ptr_at entry si /\
input_window entry base input 0 (guest_input_length input) /\
w2n scratch+32<=w2n base /\w2n base+guest_input_length input+8<=w2n si /\w2n si<=w2n heap_limit /\guest_input_length input<=134217712.
Theorem returning_input_word_bytes input (start s t:state 64 HostMemory) base scratch addr ret:
mapped start ->reached Qz1e.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n addr+8<=w2n base ->w2n base<=w2n heap_limit ->
be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
stateless_input_word_bytes input start t base scratch addr (memory s addr).
Proof.
intros M R Hp Sc Low Below Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(returned_blob_preserves_older_word input base addr en z val C Hp Fit Below Al Oracle Host Dom Call)as Keep end.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(returned_input_bytes input base en z val C Hp Al BE Oracle Host Dom Call)) as Bytes;destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz81.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz1e.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact Keep|];split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End Qz13e0.

Module Qz13e1.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7c8 Qz7c9 Qz7c7 Qz1f1.
Import Qz7ca Qz13e0 Qzbe0.
Theorem guest_decoder_word_bytes input (start s t:state 64 HostMemory) base scratch addr ret:
mapped start ->reached Qz1e.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n heap_limit ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
stateless_input_word_bytes input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Gap Below Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz1e.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
rewrite <-(host_precheck_older_word s a scratch addr (proj1 Ms) Sc Gap Pre).
exact(returning_input_word_bytes input start a t base scratch addr ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) ltac:(lia) Below Fit (eq_trans(reached_byte_order _ _ _ _ Ra) BE) Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoded_word_bytes input(start s t:state 64 HostMemory)base scratch addr:
mapped start ->reached Qz1e.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n heap_limit ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
stateless_input_word_bytes input start t base scratch addr(memory s addr).
Proof.
intros M Site Hp Sc Gap Below Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz81.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz1e.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(guest_decoder_word_bytes input start en u base scratch addr rv M At Hp Sc Gap Below Fit BE Al O H Dom Run) as Bytes end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exact Bytes.
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Theorem installed_decoder_word_bytes input ctxt s0 k s t base scratch addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
heap_ptr_at s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->
stateless_input_word_bytes input (set_clock k s0) t base scratch addr(memory s addr).
Proof.
intros D At Run Hp Sc Gap Below;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz450.declaration_base _ _ _ D).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & Fit & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
exact(main_decoded_word_bytes input start s t base scratch addr M At Hp Sc Gap Below Fit (declarations_byte_order _ _ _ D) Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run).
Qed.
End Qz13e1.

Module Qz13e2.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz7c6 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz1f1 Qz1f0 Qz8c Qz4c Qz50.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qz7c9 Qz23 Qza Qz278.
Import Qz7ca Qz7c8 Qz1f7 Qz7e1 Qz7e2 Qz844 Qz51 Qz4f Qz2ac.
Import Qz13e0.
Definition request_decoder_word_view input (start final:state 64 HostMemory) base scratch addr (cell:word_lab 64):=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in let pl:=heap_next si(n2w 96) in let np:=(base+n2w 18)%w in
exists b z n ret,memory b addr=cell /\reached Qz1e.entry_call start request_payload_declarations b /\
evaluate(request_payload_declarations,b)=(Some(panSem.Return ret),z) /\memory final=memory z /\
has_word b(strlit "np")np /\has_word b(strlit "nlen")n /\has_word b(strlit "si")si /\
FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\heap_ptr_at b pl /\
w2n np+w2n n<=w2n si /\w2n scratch+32<=w2n np /\w2n si+96<=w2n pl /\w2n pl<=w2n heap_limit /\
input_window b np input 18 (w2n n).
Theorem decoded_request_word_view input (start final:state 64 HostMemory) base scratch addr cell:
mapped start ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->stateless_input_word_bytes input start final base scratch addr cell ->payload_start input=62 /\request_decoder_word_view input start final base scratch addr cell.

Proof.
intros M AddrLo AddrHi (en & last & ret & Incoming & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
set(n:=n2w(LENGTH input):word 64) in *;change(guest_input_length input) with (w2n n) in *.
change(w2n si<=2952790016) in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n) by(unfold stop;rewrite <- (n2w_w2n n) at 1;apply frame_slot_offset;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64) by(change(w2n scratch+16<18446744073709551616);lia).
destruct(checked_outer_input input start en last scratch base n stop ret M Visit Sc ltac:(lia) P Len ltac:(lia) Bytes Ev)
as(First & outer & R1 & E1 & G1 & P1 & N1 & Fit1 & Cells1).
destruct(outer_allocation_data start outer last scratch (base+n2w 2)%w (n-n2w 2)%w si stop ret M R1
ltac:(rewrite G1;exact Sc) ltac:(unfold heap_ptr_at in *;rewrite G1;exact Hp) P1 N1 ltac:(lia) Cap Fit1 E1)
as(alloc & done1 & wit & R2 & E2 & M1 & G2 & P2 & O & W & Fit2 & Cells2).
destruct(allocated_request_words start alloc done1 scratch (base+n2w 2)%w wit si ret M R2
ltac:(rewrite G2,G1;exact Sc) ltac:(unfold heap_ptr_at in *;rewrite G2,G1;exact Hp) P2 O W ltac:(lia) Cap E2)
as(b & done2 & R3 & E3 & M2 & G3 & SiRoom & Hi & Si & Np & Nlen & Min & Cells3).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16) with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18) by(apply frame_slot_offset;change(w2n base+18<18446744073709551616);lia).
assert(Window:input_window b (base+n2w 18)%w input (request_start input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes (18+j) ltac:(lia)) as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j)) by(apply frame_slot_offset;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j /\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j /\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8) by(apply frame_slot_offset;lia).
assert(Dom:memaddrs b=memaddrs en) by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en) by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by (try lia;intro Eq;apply(f_equal w2n) in Eq;lia);exact Original. }
pose proof(checked_payload_start input start b done2 scratch (base+n2w 18)%w (wit-n2w 16)%w stop ret M R3
ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc) Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia) E3) as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[rewrite Cells3,Cells2,Cells1 by(try lia;intro Eq;apply(f_equal w2n)in Eq;rewrite ?frame_slot_offset in Eq by lia;lia);exact Incoming|];split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem (eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold heap_ptr_at;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
End Qz13e2.

Module Qz13e3.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz8e9 Qz5fa Qz382 Qz600 Qz333 Qz3ac Qze1.
Import Qz7c1 Qz44f Qz1 Qzab6 Qz8e6 Qz4a6 Qz3b7 Qz4a5.
Import Qz8c7.
Import Qz8d4 Qz8df.
Import Qz8bc.
Import Qz13a4 Qz954 Qz953.
Theorem fork_target_hash_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->fork_target_mark p=true ->reached Qz1e.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ allocated_through(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_target_nibble first_initializer _ entry u p Mark Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_target_nibble sha_start _ a u p Mark Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_target_nibble sponge_start _ b u p Mark Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_target_nibble mpt_ssz_start _ c u p Mark Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_target_nibble mpt_start _ d u p Mark Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable fork_target_mark ltac:(vm_compute;reflexivity) p u T5 Mark) as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz13e3.

Module Qz13e4.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qz8bc Qz13a4 Qz13a5 Qz8e9 Qz44f Qz2b5.
Import alignment.
Import Qz13e3 Qz927 Qzb1e.
Theorem returned_fork_target_hash_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_hash_workspace start u _ M B Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|].
intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End Qz13e4.

Module Qz13e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1 Qz1c7 Qz8be Qz17c ProtectedGlobal Qz8db Qz8b9 Qz8bc Qzac7 Qzabc Qz7ca.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz13a7 Qzb1e Qz3ab Qzac8 Qz13a8 Qz44f Qz8e9 Qz8bb.
Import Qz2ac Qz23 Qz13da Qz13db Qz13d8 Qz13dc Qz13df Qz7c0 Qz7c2 Qza Qz44b Qz4f.
Import SourceSemantics.
Import Qz159 Qz13e1 Qz13e2 Qz844 Qz7e1 Qz7c9 Qz845 Qz7ca Qz79f.
Import Qz13e4 Qz927 Qz13a9.
Theorem system_operand_workspace_order {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start sys s ->has_word s(strlit "target")ptr ->
w2n sponge_frontier<=w2n ptr /\(forall hdr,descriptor_order start hdr ptr) /\
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr).
Proof.
intros M Base Site Target;destruct(actual_allocated_system_lookup_word start s ptr M Base Site Target)as(last & nib & Ordered & _ & _ & Sp & _).
split;[exact Sp|split;[exact Ordered|]].
destruct(system_target_origin start s ptr (proj1 M) Site Target)as(key & K & Global).
destruct(reached_system_fork_frame start s (proj1 M) Site)as(u & v & rv & post & At & Run & Visit & Frame & From & Cl).
destruct(returned_fork_target_hash_order start u v key rv K M Base At Run)as(q & Q & Order).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),(f_equal (@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as <-;exact Order.
Qed.
End Qz13e5.

Module Qz13e6.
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
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7bf Qz7c0 Qz7c1 Qz3b7 Qza.
Import Qz7c2 Qz7e8.
Import Qz927 Qz13a4 Qz7e9.
Theorem fork_target_length_workspace {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->
fork_target_mark p=true ->reached Qz1e.entry_call s p u ->length_workspace u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_target_nibble first_initializer _ entry u p Mark Early C eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem) C) as Ca.
destruct(before_target_nibble sha_start _ a u p Mark Early Ca eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha) Ca) as Cb.
destruct(before_target_nibble sponge_start _ b u p Mark Early Cb eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) as Cc.
destruct(before_target_nibble ssz_start after_ssz_startup c u p Mark Early Cc eq_refl eq_refl T3) as(d & SSZ & T4).
destruct workspace_path_checks as(_ & _ & _ & _ & Ex & NoInit & Marks & Pure);destruct length_path_checks as(Pre & Post & PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(run_keeps_key _ _ Pre (sponge_start,b) Cb eq_refl _ _ Sponge) as Z3.
pose proof(run_keeps_key _ _ Pre (sha_start,a) Ca eq_refl _ _ Sha) as Z2.
pose proof(run_keeps_key _ _ Pre (first_initializer,entry) C eq_refl _ _ Mem) as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as(hp & Hp & Lo & Hi).
assert(Old:length_workspace c) by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n heap_limit);change(2701132496<=w2n hp) in Lo;lia]]).
destruct(ordinary_call_exit _ _ _ _ _ SSZ Logic.I) as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_init")=Some([],(function_body guestFn_ssz_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc Fn Look) as ->.
assert(Mc:mapped c) by(exact(mapped_preserved _ _ _ _ Sponge (mapped_preserved _ _ _ _ Sha (mapped_preserved _ _ _ _ Mem M)))).
destruct(initialized_length_workspace (set_locals ls2(dec_clock c)) z rv Mc Old Run) as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cc) as Cz.
set(d:=set_locals(locals c)z) in T4.
exists scratch;split;[rewrite(proj2(reached_keeps_key _ _ Post after_ssz_startup d p u Cz PostSafe T4));exact Sc|].
refine(runtime_heap_floor after_ssz_startup d (w2n scratch+32) Cz _ fork_target_mark ltac:(vm_compute;reflexivity) Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_ssz_startup d q y Cz NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz13e6.

Module Qz13e7.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qz8bc Qz13a4 Qz13a5 Qz8e9 Qz44f Qz2b5.
Import alignment.
Import Qz13e6 Qz7e9 Qz7c2.
Definition target_ssz_check k:=keeps_key(strlit "ssz_len_chunk")after_ssz_calls(Seq(allocate_global_bytes k 24)(target_suffix k)).
Example target_ssz_checks:forallb target_ssz_check system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returned_fork_target_length_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_length_workspace start u _ M B Zero Chosen Reach)as(scratch & Word & hs & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct length_path_checks as(_ & ClosedSSZ & _).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(run_keeps_key _ _ ClosedSSZ (_,u) (proj1 Mu) Q _ _ Body);exact Word.
Qed.
End Qz13e7.

Module Qz13e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1 Qz1c7 Qz8be Qz17c ProtectedGlobal Qz8db Qz8b9 Qz8bc Qzac7 Qzabc Qz7ca.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz13a7 Qzb1e Qz3ab Qzac8 Qz13a8 Qz44f Qz8e9 Qz8bb.
Import Qz2ac Qz23 Qz13da Qz13db Qz13d8 Qz13dc Qz13df Qz7c0 Qz7c2 Qza Qz44b Qz4f.
Import SourceSemantics.
Import Qz13e7 Qz7e9 Qz7e8 Qz159 Qz13e1 Qz13e2 Qz844 Qz7e1 Qz7c9 Qz845 Qz7ca Qz79f.
Theorem system_request_decoder_target input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys s ->has_word s(strlit "target")ptr ->
exists d c base scratch, reached Qz1e.entry_call start input_call d /\evaluate(input_call,d)=(None,c) /\
reached after_decode c sys s /\heap_ptr_at d base /\w2n scratch+64<=w2n ptr /\w2n ptr+8<=w2n base /\
(exists buf,FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) /\w2n buf+32<=w2n ptr) /\request_decoder_word_view input start c base scratch ptr (memory d ptr) /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory d ptr ->installed_index_miss probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(system_target_origin start s ptr (proj1 M) Site Target)as(key & K & Global).
destruct(reached_system_fork_frame start s (proj1 M) Site)as(u & v & rv & last & At & Run & Visit & Frame & From & Cl).
pose proof(f_equal (@globals 64 _) Frame:globals last=globals v)as G.
pose proof(path_mapped _ _ _ _ M Visit)as Ml.
destruct(post_fork_crosses_decoder _ post_fork last last s sys Ml (reached_root _ _) From eq_refl)as(d & c & To & Dec & Rest).
pose proof(reached_trans _ _ _ _ _ _ Visit To)as Rd.
destruct(returned_target_prefix start u v key rv K M Base At Run)as(p & hi & Ptr & Al & Fit & Bytes & Flag).
assert(P:p=ptr).
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),G,Ptr in Global;now injection Global. }
subst p;destruct(returned_fork_target start u v key rv K M Base At Run)as(q & Q & _ & Floor);rewrite Ptr in Q;injection Q as <-.
destruct(returned_fork_target_ssz_order start u v key rv K M Base (initial_ssz_offset_literal _ _ D) At Run)as(q & scratch & Q & S & Low);rewrite Ptr in Q;injection Q as <-.
assert(Fl:allocated_through(w2n ptr+8)(globals last))by(rewrite G;destruct Floor as(hp & H & L & F);exists hp;split;[exact H|lia]).
destruct(post_fork_input_word last d ptr Cl Fl To)as(Md & hp & Hp & Bnd & _).
destruct workspace_path_checks as(_ & _ & Closed & _).
assert(Sd:FLOOKUP(globals d)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite(proj2(reached_keeps_key _ _ Closed post_fork last input_call d Cl ltac:(vm_compute;reflexivity) To)),G;exact S).
pose proof(installed_decoder_word_bytes input ctxt s0 k d c hp scratch ptr D Rd Dec Hp Sd ltac:(lia) Bnd)as WB.
destruct(decoded_request_word_view input start c hp scratch ptr (memory d ptr) M ltac:(lia) Bnd WB)as(_ & View).
destruct(returned_fork_target_length_order start u v key rv K M Base (initial_length_chunk _ _ D) At Run)as(q & buf & Q & Buf & Bounds);rewrite Ptr in Q;injection Q as <-.
destruct length_path_checks as(_ & KeepBuf & _).
assert(Dbuf:FLOOKUP(globals d)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(proj2(reached_keeps_key _ _ KeepBuf post_fork last input_call d Cl ltac:(vm_compute;reflexivity) To)),G;exact Buf).
assert(Cbuf:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(run_keeps_key _ _ KeepBuf (input_call,d) (proj1(path_mapped _ _ _ _ M Rd)) eq_refl _ _ Dec);exact Dbuf).
exists d,c,hp,scratch;split;[exact Rd|split;[exact Dec|split;[exact Rest|split;[exact Hp|split;[exact Low|split;[exact Bnd|split;[exists buf;auto|split;[exact View|]]]]]]]].
intros q probe Reach Keep;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(prefix_lookup_from_word v probe ptr hi Al Fit (path_code _ _ (proj1 M) _ _ Reach));[| | |exact Bytes|exact Flag].
- rewrite Dom,(reached_domain _ _ _ _ At),(reached_domain _ _ _ _ Reach);reflexivity.
- rewrite Endian,(Qz7ca.reached_byte_order _ _ _ _ At),(Qz7ca.reached_byte_order _ _ _ _ Reach);reflexivity.
- rewrite Keep,Md;exact(f_equal(fun z:state 64 _=>memory z ptr)Frame).
Qed.
End Qz13e8.

Module Qz13e9.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz78f Qz790 Qz791 Qz16d Qz9e.
Import Qz792.
Definition protects_older_payload_word keys(p:prog 64):=forall F(s t:state 64 F) pl scratch addr,
mapped s ->has_word s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->width_slots s keys ->
evaluate(p,s)=(None,t) ->globals t=globals s /\memory t addr=memory s addr.
Lemma payload_protects_upper keys off e:0<off<136 ->protects_older_payload_word keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
eapply(store_above s t (increment(strlit "pl")(n2w off)) e _ (w2n pl+1) M (increment_eval _ _ _ _ Pl));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->protects_older_payload_word keys(panLang.Store(offset_destination off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
destruct(stored_value _ _ _ _ Put) as(v & V);destruct(Words k InK v V) as(w & ->).
assert(D:eval s(offset_destination off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold offset_destination;destruct(N.eqb_spec off 0) as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn [eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(store_scalar_other _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only (arithmetic_reader 5) p=true ->protects_older_payload_word keys p.
Proof. intros H F s t pl scratch addr M _ _ _ _ _ E;pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) p H s t None(proj1 M)E) as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs addr)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,Qz42.framed k x=true) ->protects_older_payload_word keys x ->protects_older_payload_word keys y ->protects_older_payload_word keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch addr M P Sc Before Fit W E;destruct(seq_done _ _ _ _ E) as(u & H & T).
destruct(X F s u pl scratch addr M P Sc Before Fit W H) as(G & Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k) by(intro k;exact(Qz42.framed_sound k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:has_word u(strlit "pl")pl) by(unfold has_word;rewrite L;exact P).
assert(Wu:width_slots u keys) by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch addr (mapped_preserved _ _ _ _ H M) Pu ltac:(rewrite G;exact Sc) Before Fit Wu T) as(Gt & M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->protects_older_payload_word(k::keys)body ->
protects_older_payload_word keys(Dec k sh (Op op args)body).
Proof.
intros Diff Inner F s t pl scratch addr M P Sc Below Fit W E;destruct(normal_decl _ _ _ _ _ _ E) as(v & u & Ev & Body & ->).
destruct(op_returns_word s op args v Ev) as(w & ->).
assert(Wb:width_slots (set_var k(ValWord w)s)(k::keys)).
{ intros nm [<-|InK] v V;cbn [locals set_var set_locals] in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k)) in V;[injection V as <-;exists w;reflexivity|congruence].
- destruct(decide(k=nm)) as[->|Ne];[injection V as <-;eauto|exact(W nm InK v V)]. }
exact(Inner F (set_var k (ValWord w)s) u pl scratch addr M (bind_other _ _ _ _ _ Diff P) Sc Below Fit Wb Body).
Qed.
Theorem older_word_to_payload_split:protects_older_payload_word [] raw_to_split.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|
apply payload_protects_upper;lia|
apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|
apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|
apply payload_readonly;vm_compute;reflexivity].
Qed.
End Qz13e9.

Module Qz13ea.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz78f Qz790 Qz791 Qz16d Qz9e.
Import Qz793.
Definition older_payload_stores(p:prog 64):=forall F(s t:state 64 F)pl addr ret,mapped s ->has_word s(strlit "pl")pl -> w2n addr<=w2n pl ->
w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Lemma payload_return_base:older_payload_stores(panLang.Return(loc "pl")).
Proof. intros F s t pl addr ret M P Below Fit E;pose proof(returned_expression _ _ _ _ E) as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret) in V;rewrite P in V;injection V as <-;apply return_local_state in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl addr:mapped s ->has_word s(strlit "pl")pl -> w2n addr<=w2n pl ->0<off<136 ->w2n pl+136<dimword 64 ->
evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->has_word t(strlit "pl")pl /\memory t addr=memory s addr.
Proof.
intros M P Below O Fit Put;split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact P|].
apply(store_above s t (increment(strlit "pl")(n2w off)) e _ (w2n pl+1) M (increment_eval _ _ _ _ P));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->older_payload_stores p ->
older_payload_stores(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl addr ret M P Below Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & End).
destruct(payload_upper_step off e s u pl addr M P Below Off Fit Put) as(Pu & W).
destruct(Tail F u t pl addr ret (mapped_preserved _ _ _ _ Put M) Pu Below Fit End);split;congruence.
Qed.
Example installed_payload_upper:older_payload_stores after_fixed_count.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Lemma older_word_after_split:older_payload_stores payload_after_split.
Proof.
intros F s t pl addr ret M P Below Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Rest);destruct(return_after_store _ _ _ _ _ _ Rest) as(v & Put2 & Bind).
destruct(payload_upper_step 32 _ s u pl addr M P Below ltac:(lia) Fit Put) as(Pu & Wu);pose proof(mapped_preserved _ _ _ _ Put M) as Mu.
destruct(payload_upper_step 40 _ u v pl addr Mu Pu Below ltac:(lia) Fit Put2) as(Pv & Wv);pose proof(mapped_preserved _ _ _ _ Put2 Mu) as Mv.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP] in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e) as[x|] eqn:X in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val (n2w 44) (proj1 Mv) eq_refl ltac:(discriminate) Body) as MG end.
set(bound:=set_var (strlit "nwd") val (set_locals(locals v) z)).
change(evaluate(after_fixed_count,bound)=(Some(panSem.Return ret),last)) in Tail.
assert(Mb:mapped bound) by exact(mapped_preserved _ _ _ _ Body Mv).
assert(Pb:has_word bound(strlit "pl")pl) by(apply bind_other;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl addr ret Mb Pb Below Fit Tail) as(Eq & W).
split;[exact Eq|change(memory last addr=memory s addr);rewrite W;change(memory z addr=memory s addr);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End Qz13ea.

Module Qz13eb.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz13e9 Qz13ea Qz794.
Theorem payload_keeps_older_word {F}(start s t:state 64 F) pl scratch hp addr ret:mapped start ->
reached Qz1e.entry_call start after_raw_install s ->has_word s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr<=w2n pl ->heap_ptr_at s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(after_raw_install,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(checked_prefix_path _ _ _ _ payload_split_point _ _ _ _ _ Site E) as(b & last & Path & R & Slots & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
assert(Small:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
destruct(older_word_to_payload_split F s pre pl scratch addr Ms Pl Sc Below Small ltac:(intros k Bad;contradiction) Cut) as(G & W).
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl;change(memory pre=memory b) in Mem;change(globals pre=globals b) in Gl.
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite <-Gl,G;exact H).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R) as Mb.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R Run) as(vs & pc & ls & rt & val & z & last2 & Args & Look & Visit & Call & Rc & Body).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(split_ssz_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite(proj1 Mb) in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(installed_split_prefix start st z val hp M Mb Visit Hb ltac:(lia) Call addr ltac:(lia)) as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:has_word bound(strlit "pl")pl) by(apply bind_other;[discriminate|exact Pb]);destruct(older_word_after_split F bound last2 pl addr ret (path_mapped _ _ _ _ M Rc) P ltac:(lia) Small Body) as(Out & End) end.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(final & Run2 & D);rewrite E in Run2;injection Run2 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last3 & Args2 & Look2 & Call2 & Body2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Mb),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Body in Body2;injection Body2 as <-.
split;[exact Out|pose proof(f_equal fst D) as Dt;change(memory t=memory last2) in Dt;rewrite Dt;rewrite End;change(memory z addr=memory s addr);rewrite Keep;change(memory b addr=memory s addr);rewrite <-Mem;exact W].
Qed.
End Qz13eb.

Module Qz13ec.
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
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz791 Qz16d Qz9e.
Import Qz794 Qz790 Qz78f.
Import Qz1f0 Qzd4 Qz7ca Qzbf0.
Import GasLimit.
Import Qz13eb.
Theorem returned_payload_older_word {F}(start s t:state 64 F) raw pl scratch addr ret:mapped start ->reached Qz1e.entry_call start (function_body guestFn_decode_payload) s ->
has_word s(strlit "p")raw ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->w2n addr+8<=w2n pl ->w2n pl<=w2n heap_limit ->
evaluate(function_body guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Proof.
intros M Site P Hp Sc Below Gap Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
set(tail:=match function_body guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq payload_length_gate tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence payload_length_gate tail s t ret eq_refl E) as(a & Gate & Rest).
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) payload_length_gate eq_refl s a _ (proj1 Ms) Gate) as Data.
assert(Sa:reached Qz1e.entry_call start tail a) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Sa Rest) as(vs & pc & ls & rt & val & z & end_ & Args & Look & Visit & Alloc & Bound & Stores).
injection Args as <-;pose proof(mapped_preserved _ _ _ _ Gate Ms) as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (n2w 136) val (proj1 Ma) eq_refl Alloc) as(h & Ptr & Room & Lim & -> & Mem & G) end.
change(heap_ptr_at a h) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n pl+136<=w2n(heap_next pl(n2w 136))) in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st) in Stores,Bound end.
assert(Pl:has_word b(strlit "pl")pl) by apply bind_same.
assert(Raw:has_word b(strlit "p")raw) by(apply bind_other;[discriminate|change(has_word a(strlit "p")raw);unfold has_word;rewrite(Qz42.framed_sound (strlit "p") payload_length_gate eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(return_after_store _ _ _ _ _ _ Stores) as(u & Put & End).
pose proof(increment_eval b (strlit "pl") pl (n2w 0) Pl) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word b u _ (loc "p") pl raw Dest Raw Put) as(_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(L & G2).
assert(Pu:has_word u(strlit "pl")pl) by(unfold has_word;rewrite L;exact Pl).
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136)))) by(rewrite G2;change(globals b) with(globals z);rewrite G;change(globals a |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136)))=globals s |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136))));rewrite (f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached Qz1e.entry_call start after_raw_install u) by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
assert(Mu:mapped u) by exact(path_mapped _ _ _ _ M Su).
assert(Ru:has_word u(strlit "p")raw) by(unfold has_word;rewrite L;exact Raw).
assert(Old:memory u addr=memory s addr).
{ rewrite Other by(intro Eq;subst;lia);change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun m=>m addr)(f_equal fst Data:memory a=memory s)). }
destruct(payload_keeps_older_word start u end_ pl scratch (heap_next pl(n2w 136)) addr ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc) ltac:(lia) ltac:(unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity) Room Lim End)as(Rv & W).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest) as(args2 & body2 & loc2 & sh2 & val2 & end2 & final & Args2 & Look2 & Call2 & Tail2 & ->).
injection Args2 as <-;unfold lookup_code in Look2;rewrite(proj1 Ma),alloc_lookup_fields in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as <- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as <-;split;[exact Rv|exact(eq_trans W Old)].
Qed.
End Qz13ec.

Module Qz13ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz98c.
Import Qz98d Qz175.
Import Qz98e Qz98f Qz79b Qz7ab Qz7b3 Qz2ac Qz2b5 Qz17c ProtectedGlobal.
Import GasLimit.
Import Qz990 Qzd24 Qz7aa Qz7b1 Qz7b3 Qz1f0 Qzd4.
Import Qz13ec.
Theorem binding_preserves_older_word {F}(start s t:state 64 F) si pl scratch raw n addr ret:
mapped start ->reached Qz1e.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n addr ->w2n addr+8<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->

extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros M Site Si H Sc Low Old Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(returned_payload_older_word start entry z raw pl scratch addr val M Visit eq_refl H Sc ltac:(lia) ltac:(lia) Hi Call) as(_ & Written).
destruct(installed_payload_hash_layout start entry z pl (before_payload pl) scratch raw n val M Ms Visit H Hi ltac:(lia) Sc
ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap Call) as(hp & Hz & Bound & -> & Layout).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b) in * end.
assert(Sib:has_word inst(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
pose proof(increment_eval inst(strlit "si")si(n2w 0) Sib) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word inst u _ (loc "pl") si pl Dest (bind_same _ _ _) Put) as(_ & W & Rest).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) payload_body eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
assert(Ru:reached Qz1e.entry_call start input_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:has_word u(strlit "si")si) by(unfold has_word;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sz).
assert(Hu:heap_ptr_at u hp) by(unfold heap_ptr_at;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout)) as PlRoom.
assert(Frame:memory last addr=memory u addr).
{ apply(input_fields_frame F start u last si addr scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|left;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
change(memory last addr=memory s addr);rewrite Frame,Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Written.
Qed.
End Qz13ed.

Module Qz13ee.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz7c6 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz1f1 Qz1f0 Qz8c Qz4c Qz50.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qz7c9 Qz23 Qza Qz278.
Import Qz7ca Qz7c8 Qz1f7 Qz7e1 Qz7e2 Qz844 Qz51 Qz4f.
Import Qz845 Qzbef Qz79b Qze0 Qz788 Qz8c Qz2e9 Qz79d Qz9e Qz7c6 Qze1 Qzf7 Qz2ac.
Local Opaque guestAst evaluate_decls.

Import Qzd28 Qzd26.
Import Qz13ed Qz13e2.
Theorem request_decoder_preserves_older_word input start final base scratch addr cell:
mapped start ->request_decoder_word_view input start final base scratch addr cell ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n heap_limit ->
memory final addr=cell.
Proof.
intros M (s & t & len & ret & Incoming & Site & Run & Last & Np & Len & Si & Sc & Hp & Room & Away & Sep & Cap & Bytes) Low Old BaseHi.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *.
set(np:=(base+n2w 18)%w) in *;set(pl:=heap_next si(n2w 96)) in *;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap |- *.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site Run) as(v0 & t0 & V0 & R0 & E0 & Mem0).
destruct(op_returns_word _ _ _ _ V0) as(lo & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R0 E0) as(v1 & t1 & V1 & R1 & E1 & Mem1);destruct(op_returns_word _ _ _ _ V1) as(vh & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 E1) as(v2 & t2 & V2 & R2 & E2 & Mem2);destruct(op_returns_word _ _ _ _ V2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(C:mapped b) by exact(path_mapped _ _ _ _ M R2).
assert(L:has_word b(strlit "o_pl")lo) by(unfold b;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(V:has_word b(strlit "o_vh")vh) by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(Q:has_word b(strlit "nlen")len) by(unfold b;repeat(apply bind_other;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64) by(pose proof(w2n_lt pl);lia).
destruct(checked_request_frame start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply bind_same) Q E2)
as(c & Rc & Ec & Lc & Gc & A & B & D & Keep).
destruct(checked_prefix_path _ _ _ _ payload_after_offset_check _ _ _ _ _ R2 E2) as(after & last & Path & _ & _ & _).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & _).
destruct(checked_request_payload b pre scratch lo vh rq len np si (proj1 C) Sc L V ltac:(apply bind_same) Q ltac:(lia) Room Cut) as(-> & Sl).
assert(Len44:44<=w2n len) by(change(w2n(n2w 44:word 64)) with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw) by(unfold np,raw;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w) in *.
assert(Args:extra.OPT_MMAP(eval c)payload_args=Some[ValWord raw;ValWord n]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:has_word b(strlit "np")np) by(unfold b;repeat(apply bind_other;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44) by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44) by(rewrite <-Plus;apply frame_slot_offset;pose proof(w2n_lt si);lia).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc;change(has_word b(strlit "si")si);unfold b;repeat(apply bind_other;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite Gc;exact Sc).
assert(Hc:heap_ptr_at c pl) by(unfold heap_ptr_at;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32) by(change(w2n pl<=2952790016) in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in BaseHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(binding_preserves_older_word start c t2 si pl scratch raw n addr ret M Rc Sic Hc ScC Low ltac:(lia) Sep Cap Size Args Ec)as W.
rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2),W,Keep by lia;exact Incoming.
Qed.
End Qz13ee.

Module Qz13ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1 Qz1c7 Qz8be Qz17c ProtectedGlobal Qz8db Qz8b9 Qz8bc Qzac7 Qzabc Qz7ca.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz13a7 Qzb1e Qz3ab Qzac8 Qz13a8 Qz44f Qz8e9 Qz8bb.
Import Qz2ac Qz23 Qz13da Qz13db Qz13d8 Qz13dc Qz13df Qz7c0 Qz7c2 Qza Qz44b Qz4f.
Import SourceSemantics.
Import Qz159 Qz13e1 Qz13e2 Qz844 Qz7e1 Qz7c9 Qz845 Qz7ca Qz79f.
Import Qz13e8 Qz13ee Qz7c4.
Theorem decoded_system_operand input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys s ->has_word s(strlit "target")ptr ->
exists d c base scratch,heap_ptr_at d base /\w2n ptr+8<=w2n base /\FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr /\reached Qz1e.entry_call start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c sys s /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory c ptr ->installed_index_miss probe ptr).
Proof.
intros D start Site Target.
destruct(system_request_decoder_target input ctxt s0 k s ptr D Site Target)as(d & c & hp & scratch & Rd & Dec & Rest & H & Low & Before & (buf & Buf & Bound) & View & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(source_decoder_heap start d input_call M (declaration_base _ _ _ D) eq_refl Rd)as(h & Ptr & _ & Fit & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
pose proof(request_decoder_preserves_older_word input start c hp scratch ptr (memory d ptr) M View ltac:(lia) Before Fit)as Frame.
exists d,c,hp,buf;split;[exact H|split;[exact Before|split;[exact Buf|split;[exact Bound|]]]];split;[exact Rd|split;[exact Dec|split;[exact Rest|]]];intros q probe At Word;apply(Test q probe At);exact(eq_trans Word Frame).
Qed.
End Qz13ef.

Module Qz13f0.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz159.
Import Qz170 Qz74 Qz50 Qz55 Qz4f5 Qz42 Qz18 Qz51 Qz708.
Import Qz7ce Qze6 Qz383.
Import Qz90 Qz8f Qz56.
Import Qz7cf Qz75 Qz70.
Import Qz7d0.
Import Qz7d1 Qz9f Qz374 Qzab Qz1c6 Qz4d Qz6c Qz63 Qz67.
Import Parameters.
Import Qz7d2 Qz4a.
Import Qz698 Qz7d3 Qz7d4 Qze7 Qz416 Qz1c6 Qz82 Qz2b5 ProtectedGlobal Qz42 Qz8f Qz2f Qz2ac Qz7 Qz173.
Import alignment.
Import Qz7d5 Qz2cb.
Import Qz7d6 Qz6 Qz2.
Import Qz7d7 Qz40 Qz55.
Import Qz7d8.
Import Qz7cc Qz7cd Qzbea Qz4a Qz3ab.
Import Qz44f Qz44e Qz17c Qz41a.
Local Opaque guestAst evaluate functions.
Import Qzbeb Qz8e8 Qzbec Qz876 Qz881.
Import Qzbed.
Theorem setup_header_older_words {F}(s u:state 64 F) p si pl high st pad out:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->has_word s(strlit "pl")pl ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->
reached Qz7cc.attempt_validation s p u ->tail_marker p=true ->
exists v,reached Qz7cd.headers_after v p u /\mapped v /\database_workspace v high st pad out /\
has_word v(strlit "si")si /\has_word v(strlit "pl")pl /\
forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M ((hp & fp & sp & P & O) & (other & Ptr & Floor & Cap) & St & Pad & Out) Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P) in Ptr;injection Ptr as <-.
destruct(setup_passes_headers s u p si (proj1 M) Si Path Mark) as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en) by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:arena_pointers en hp fp sp) by(unfold arena_pointers;rewrite G;exact P).
pose proof(fun a L R Top=>validated_headers_preserve_cell en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) As Ap L R Top Run) as Keep.
destruct(Keep si S B ltac:(lia)) as(fin & Grow & Pf & Of & SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(mapped_preserved _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart) in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _) headers_scratch_keys) as(Ks & Kp).
destruct(proj1(andb_true_iff _ _) checked_scratch_keys) as(Ts & Tp).
split;[etransitivity;[exact(run_keeps_key _ _ Ts (_,en) (proj1 Me) Ks _ _ Run)|cbn [snd];rewrite G;exact St]|].
split;[etransitivity;[exact(run_keeps_key _ _ Tp (_,en) (proj1 Me) Kp _ _ Run)|cbn [snd];rewrite G;exact Pad]|].
etransitivity;[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me) eq_refl _ _ Run)|cbn [snd];rewrite G;exact Out]. }
split;[apply bind_other;[discriminate|exact Si]|];split;[apply bind_other;[discriminate|exact Pl]|].
intros a Lst Lpad High;destruct(Keep a ltac:(lia) ltac:(lia) ltac:(lia)) as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qz13f0.

Module Qz13f1.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Import Qz880.
Import Qz19a Qz76 Qz63 Qz335 Qz5ba Qz3ab Qz334 Qz2b5 Qzb.
Import Qz881.
Import Qz882 Qz77f Qz7c5 Qz44a Qz318.
Import Qz876 Qzbc6 Qz883.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:
code s=guest_table ->tail_marker p=true ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->
exists pc ls rt ret t,Qz81.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q (set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(pc & b & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Import Qzbf7.
Theorem setup_database_pair_older_words {F}(s u:state 64 F)si n m low high st pad out p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 48=panSem.Word(n2w n) ->n<1073741824 ->gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->
low<=w2n si ->w2n si+72<=high ->high<dimword 64 ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists z,reached code_database_tail z p u /\mapped z /\database_workspace z high st pad out /\
(forall a,low<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\
(forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Bound Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u (strlit "nodedb") 40 _ p (proj1 M) Mark Path) as(pc & ls & rt & ret & t & Site & Run & Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x) in * end.
destruct(database_record_frame s t si 40 n low high st pad out (strlit "nodedb") pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Loc by discriminate;exact Si).
assert(Code:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Keep;[exact M0| |];rewrite frame_slot_offset by lia;lia. }
destruct(setup_database_binding b u (strlit "codedb") 56 _ p (proj1 Mb) Mark Rest) as(q & ls2 & rt2 & rv & last & Call & End & Tail).
destruct(database_record_frame b last si 56 m low high st pad out (strlit "codedb") q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)
as(Mz & Wz & Kept & Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End Qz13f1.

Module Qz13f2.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qzbac Qz8e8 Qz17c Qz1c6.
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb.
Import Qzd29.
Import Qzd2a Qzbe8 Qz625.
Theorem setup_operand_workspace input ctxt s0 k d c p u addr base buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
heap_ptr_at d base ->w2n addr+8<=w2n base ->FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) ->w2n buf+32<=w2n addr ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n addr) ->
exists si pl fin key b,memory b addr=memory c addr /\w2n addr+16<=w2n si /\digit_workspace_before start si /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_withdrawal_slice(memory b)pl /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n addr) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark Hbase AddrHi Buf AddrLo Order.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base0 & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
unfold heap_ptr_at in Hbase,Hp;rewrite Hbase in Hp;injection Hp as <-.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
pose proof Hbase as Hp;unfold heap_ptr_at in Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qz450.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
rewrite Buf in Sc;injection Sc as <-.
exists si,pl,fin,key,b;split;[rewrite MemB,Saved by lia;reflexivity|split;[lia|]];split.
{ intros ws Hw;destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)as(w & Hd & _ & lim & Hlim & Fits).
unfold heap_ptr_at in Hw,Hd;rewrite Hw in Hd;injection Hd as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(installed_withdrawal_inputs input ctxt s0 k d c base D At Dec Hp)as Slice;apply(withdrawal_slice_transfer (memory c)(memory b)pl Slice).
intros off [->| ->];rewrite MemB;apply Saved;rewrite frame_slot_offset by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|exact(Order out Init)].
+ destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.

Qed.
End Qz13f2.

Module Qz13f3.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qzbac Qz8e8 Qz17c Qz1c6.
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb.
Import Qzbe9 Qzbed Qzbec Qzbf6 Qzbf7 Qzbf8 Qz88f Qz6ad Qz881.
Import Qzd29 Qzd2a Qzd2b.
Import Qze3 Qz13d9 Qz13e5 Qz13ef Qz8e6 Qz8b9 Qz32a Qz13f0 Qz13f1 Qz13f2 Qzabc Qzb1e.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Example decoded_path_to_initialized_tail:before_cut tail_marker system_body_marker safe_before_init after_decode=true /\guest_sites tail_marker after_decode=[initialized_attempt_tail].
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_system_operand input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys s ->has_word s(strlit "target")ptr ->
exists u si pl (fin bs:word 64),reached Qz1e.entry_call start initialized_attempt_tail u /\reached initialized_attempt_tail u sys s /\has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\
memory u si=Word pl /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\
allocated_through(w2n fin)(globals u) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ w2n fin<=w2n bs /\(forall hdr,descriptor_order start hdr ptr) /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory u ptr ->installed_index_miss probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(system_operand_workspace_order start s ptr M (Qz450.declaration_base _ _ _ D) Site Target)as(Sp & Ordered & HashOrder).
destruct(decoded_system_operand input ctxt s0 k s ptr D Site Target)as(d & c & base & buf & Hp & Before & Buf & Below & At & Run & AfterDecode & Test).
pose proof(mapped_preserved _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mc.
destruct system_entry_after_state_init as(Closed & _ & Bad).
destruct decoded_path_to_initialized_tail as(Safe & Unique).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 Mc) Safe Bad AfterDecode)as(q & u & Mk & Suffix & From).
pose proof(reached_selected tail_marker after_decode c u q (proj1 Mc) Suffix Mk)as Member;rewrite Unique in Member;destruct Member as[<-|[]].
destruct(setup_operand_workspace input ctxt s0 k d c _ u ptr base buf D At Run Suffix Mk Hp Before Buf Below HashOrder)
as(si & pl & fin & key & b & Old & PtrSi & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_older_words v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a ltac:(lia) ltac:(lia) B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
destruct(setup_database_pair_older_words db u si n m (w2n ptr) _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by(assert(Base0:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia);rewrite Kz by lia;apply Slots;lia. }
pose proof(reached_decoder_return start d c (proj1 M) At Run)as Rc.
exists u,si,pl,fin,bs;split;[exact(reached_trans _ _ _ _ _ _ Rc Suffix)|];split;[exact From|split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]]]].
split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact Size|split;[exact Fl|split;[exact Bstate|split;[exact Bfloor|split;[exact Ordered|]]]]]]]].
intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq,Keep by lia;exact Old.
Qed.
End Qz13f3.

Module Qz13f4.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qzc46 Qzbbf Qzc48 Qzc49 Qz6ad Qzc47.
Import Qzd2a Qz927 Qzd29 Qzd2c.
Import Qz13f3 Qzabc.
Theorem header_operand_inputs input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->
exists h hdr si pl key bs arr n,w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\(forall hdr,descriptor_order start hdr ptr) /\(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory h ptr ->installed_index_miss probe ptr) /\reached Qz1e.entry_call start header_binding h /\
reached header_binding h (function_body guestFn_process_unchecked_system_transaction) sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_withdrawal_slice(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root Target;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(initialized_system_operand input ctxt s0 k sys ptr D Root Target)as(st & si0 & pl0 & cap0 & bs0 & Reach & From & Si0 & Pl0 & _ & Sp & PtrSi & _ & _ & _ & _ & _ & Ordered & Test).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold has_word in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(system_scan_validates_header_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
unfold has_word in Si0;rewrite Si in Si0;injection Si0 as <-.
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Sp|split;[exact PtrSi|split;[exact Ordered|split;[intros q probe At Eq;apply(Test q probe At);now rewrite Eq,Mem|]]]];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold heap_ptr_at in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qz13f4.

Module Qz13f5.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzd2a Qzd2d Qzd3a Qzd29 Qzd2e.
Import Qzd3b Qzc0b Qz8f2.
Import Qz13f4 Qzabc.
Theorem returning_system_header_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists out (si pl bs hp:word 64),allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached Qz1e.entry_call start constructor_tail out /\reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_operand_inputs input ctxt s0 k sys ptr D Root Target)
as(h & hp & si & pl & key & bs & arr & n & Sp & PtrSi & Ordered & Test & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).

destruct(reached_header_block_tables input ctxt s0 k h D Site)as(bs' & hp' & B' & H' & KeyEnd & Layout).
rewrite Bs in B';injection B' as <-;unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h (function_body guestFn_process_unchecked_system_transaction) sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body (set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction) sys (proj1 Mh) (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run end.
assert(At:reached Qz1e.entry_call start payload_header_body entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:has_word entry(strlit "si")si)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail) as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
change(clock sys<=clock fin)in Cl.
destruct(memory h ptr)as[first]eqn:A;destruct(memory h(ptr+n2w 8)%w)as[second]eqn:B.
pose proof(proj1(returning_header_pair input ctxt s0 k entry fin hp si pl arr n ret lower ptr first second D At H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V ltac:(split;[exact A|exact B]) Sp ltac:(lia) (Ordered hp) Prior Saved Run ltac:(lia)))as Held.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)).
exists out,si,pl,bs,hp;split;[exact(returning_payload_header_floor entry fin (w2n hp) ret (proj1 Mh) ltac:(exists hp;split;[exact H|lia]) Run)|split;[exact(returning_validated_header_table input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|]];split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[unfold out,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[|]]]]]]].
+ change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,entry)(proj1 Mh) eq_refl _ _ Run);exact Bs.
+ intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq;exact Held.
Qed.
End Qz13f5.

Module Qz13f6.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzd3c Qzd2a Qzd29.
Import Qz13f5 Qzabc.
Theorem system_validation_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists out (si pl bs hp:word 64),guest_arenas out /\allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached Qz1e.entry_call start validation_site out /\reached validation_site out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_header_operand input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(out & si & pl & bs & hdr & Floor & Tab & At & End & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) constructor_tail out _ sys (proj1(path_mapped _ _ _ _ M At)) eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip block_hash_allocation)out (function_body guestFn_process_unchecked_system_transaction)sys)in End.
destruct(system_scan_sequence panLang.Skip block_hash_allocation out sys eq_refl eq_refl (proj1(path_mapped _ _ _ _ M At)) End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(system_versioned_table_frame start out sys hdr lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit) Next Floor Tab Prior Saved Cut)
as(v & Visit & Rest & Av & Fv & Sv & Kv & Tv).
destruct(system_validation_table_frame start v sys hdr M Visit Rest Av Fv Tv)
as(last & Reach & Tail & Al & Fl & Sl & Kl & Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite <-(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) validation_site last _ sys (proj1(path_mapped _ _ _ _ M Reach)) eq_refl Tail));exact Bsys. }
exists last,si,pl,bs,hdr;split;[exact Al|];split;[exact Fl|split;[exact Tl|split;[exact Reach|split;[exact Tail|]]]].
split;[unfold has_word;rewrite Sl,Sv;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bend|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kl,Kv;try reflexivity;lia.
Qed.
End Qz13f6.

Module Qz13f7.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz924 Qz44f Qz41a.
Import Qz7c1 Qz935 Qz2f0 Qz31a.
Import Qz953.
Import Qzb6a Qz7c2.
Import Qzbc4 Qz625 Qz624 Qzbe7.
Import Qz6ad.
Import Qz13a4 Qz8bc.
Definition digit_init_call (f:funname):=bool_decide(f=strlit "u256_ws_init") || before_database_calls f.
Example workspace_excludes_system_target:
List.forallb(excluded_entry fork_target_mark digit_init_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_system_target_workspace {F} b(s u:state 64 F)p:code s=guest_table ->fork_target_mark p=true ->
reached(Seq workspace_start b)s p u ->exists t,evaluate(workspace_start,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ workspace_excludes_system_target workspace_start _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem fork_target_digit_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
fork_target_mark p=true ->reached Qz1e.entry_call start p u ->
exists ws,heap_ptr_at(startup_mpt_state start)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;assert(Early:List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_target_nibble first_initializer _ entry u p Mark Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_target_nibble sha_start _ a u p Mark Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_target_nibble sponge_start _ b u p Mark Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_target_nibble mpt_ssz_start _ c u p Mark Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_target_nibble mpt_start _ d u p Mark Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
change(reached(Seq workspace_start after_workspace)e p u)in T5.
destruct(before_system_target_workspace _ e u p (proj1 Me) Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e))by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(before_workspace_arenas _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws (proj1 Me) H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(mapped_preserved _ _ _ _ Init Me)as Mf.
refine(runtime_heap_floor after_workspace f (w2n ws+640)(proj1 Mf) _ fork_target_mark ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros z y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_workspace f _ _ (proj1 Mf) ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct z;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qz13f7.

Module Qz13f8.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qz8bc Qz13a4 Qz13a5 Qz8e9 Qz44f Qz2b5.
Import alignment.
Import Qz624 Qz13f7 Qz927 Qzb1e.
Theorem returned_fork_target_digit_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,heap_ptr_at(startup_mpt_state start)out ->w2n out+640<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_digit_workspace start u _ M B Zero Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|].
intros idx' Fetch;unfold heap_ptr_at in Installed,Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End Qz13f8.

Module Qz13f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1 Qz1c7 Qz8be Qz17c ProtectedGlobal Qz8db Qz8b9 Qz8bc Qzac7 Qzabc Qz7ca.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz13a7 Qzb1e Qz3ab Qzac8 Qz13a8 Qz44f Qz8e9 Qz8bb.
Import Qz2ac Qz23 Qz13da Qz13db Qz13d8 Qz13dc Qz13df Qz7c0 Qz7c2 Qza Qz44b Qz4f.
Import SourceSemantics.
Import Qz159 Qz13e1 Qz13e2 Qz844 Qz7e1 Qz7c9 Qz845 Qz7ca Qz79f.
Import Qz13f8 Qz624 Qz927 Qz13a9.
Theorem system_operand_digit_order {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->reached Qz1e.entry_call start sys s ->has_word s(strlit "target")ptr ->
(forall out,heap_ptr_at(startup_mpt_state start)out ->w2n out+640<=w2n ptr).
Proof.
intros M Base Zero Site Target;destruct(system_target_origin start s ptr (proj1 M) Site Target)as(key & K & Global).
destruct(reached_system_fork_frame start s (proj1 M) Site)as(u & v & rv & post & At & Run & Visit & Frame & From & Cl).
destruct(returned_fork_target_digit_order start u v key rv K M Base Zero At Run)as(q & Q & Order).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),(f_equal (@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as <-;exact Order.
Qed.
End Qz13f9.

Module Qz13fa.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qz625 Qzd3d Qzd3e Qzcaa Qzd2a.
Import Qzc0b Qz8f2.
Import Qz13f6 Qz13f9 Qzabc.
Theorem system_environment_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists out (si pl bs hp:word 64),allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached Qz1e.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_validation_operand input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & (hp & fp & sp & P & O) & (floor & Heap & Low & High) & T & Visit & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & B & Test).
rewrite(proj1 P)in Heap;injection Heap as <-.
pose proof(system_operand_digit_order start sys ptr M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) Root Target) as Digit.
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)
as(ws & HpW & W).
specialize(Digit ws HpW).

pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz1e.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
assert(Writes:header_digit_words en ws)by(exact(validator_division_frame start en ws M At W)).
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
destruct(returning_validation_table en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia) T Writes Body)as(_ & Tout).
exists (set_locals(locals s)mid),si,pl,bs,hdr;split;[exact Floor|split;[exact Tout|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
split;[exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split]]]]]].
+ change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(header_body,en)(proj1 Ms) eq_refl _ _ Body);exact B.
+ intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qz13fa.

Module Qz13fb.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qz63 Qz17c.
Import Qz334 Qz87 Qz335.
Import Qz1c5 Qzd3d Qzd3f Qzc49.
Import Qzc0b Qz8f2.
Import Qz13fa Qzabc.
Theorem system_execute_suffix_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists out (si pl bs hp:word 64),allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached Qz1e.entry_call start execute_suffix out /\reached execute_suffix out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_environment_operand input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & (floor & Ptr & Low & High) & Table & Site & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & SlotCheck);destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-(f_equal snd Mg:globals last=globals t);exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms) eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists t,si,pl,bs,hdr;split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))]. }
split.
- apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split;[unfold has_word;rewrite SiT;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[rewrite Gbs;exact Bs|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qz13fb.

Module Qz13fc.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d1 Qz13d2 Qzc63.
Definition execute_suffix_mark(p:prog 64):=match p with
| Seq(Call _ f _) _=>bool_decide(f=strlit "execute_block") |_=>false end.
Definition outside_execute:=outside_names(List.map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example execute_suffix_unique_check:
forallb(excluded_entry execute_suffix_mark outside_execute)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated execute_suffix_mark outside_execute p)) Qz1e.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem unique_execute_suffix_state {F}(start s t:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start execute_suffix s ->
reached Qz1e.entry_call start execute_suffix t ->s=t.
Proof.
intros C A B;destruct execute_suffix_unique_check as[Closed Static].
exact(unique_marked_state _ _ Closed Qz1e.entry_call start execute_suffix s t C Static eq_refl A B).
Qed.
End Qz13fc.

Module Qz13fd.
Import Qz8b8 Qz54 Qz150 Qze7.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qz450 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzd40 Qzd3d Qz1c5 Qz362 Qz40 Qz4d Qzd29 Qzd41 Qz1c3 Qzc47 Qzb1d Qze0 Qzd4.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F) si pl bs:
has_word entry(strlit "si")si ->withdrawal_objects entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->
w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached block_body entry(function_body guestFn_process_unchecked_system_transaction)sys ->
exists s rows n,reached block_body entry output_init s /\reached output_init s(function_body guestFn_process_unchecked_system_transaction)sys /\
state_frame s=state_frame entry /\withdrawal_inputs s pl rows n bs.
Proof.
intros Si (Obj & rows & n & Rslot & Nslot & Rlow & End) Bs Gap Size Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v |- _=>
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W);
unfold has_word in X;rewrite Si in X;injection X as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply bind_other;[discriminate|apply bind_same]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qzc0b Qz8f2.
Import Qz13fb Qz13fc.
Theorem initialized_output_target_payload input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
has_word sys(strlit "target")target ->exists s hdr pl rows n bs,w2n target+16<=w2n pl /\reached Qz1e.entry_call start output_init s /\reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr /\w2n bs<=w2n hdr /\withdrawal_inputs s pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables s bs.
Proof.
intros D start Sys Cut Prior Saved Target.
destruct(initialized_execute_suffix_group input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & Floor & T & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
destruct(system_execute_suffix_operand input ctxt s0 k sys lower target D Sys Target Cut Prior Saved)
as(s' & si' & unused_pl & unused_bs & unused_hp & _ & _ & Visit' & _ & Slot & Front' & Bound & _).
assert(s'=s)by(exact(unique_execute_suffix_state start s' s (evaluate_decls_functions _ guestAst s0 D) Visit' Visit));subst s'.
unfold has_word in Slot;rewrite Si in Slot;injection Slot as <-.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with has_word ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:has_word entry(strlit "si")si)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached Qz1e.entry_call start block_body entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out & rows & n & R & Rsys & Eq & W).
exists out,hdr,pl,rows,n,bs;split;[lia|];split;[exact(reached_trans _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(initial_block_tables(state_frame out)bs);rewrite Eq;exact Group]]]]]]].
+ change(allocated_through(w2n hdr)(globals(state_frame out)));rewrite Eq;exact Floor.
+ change(sponge_block_table (state_frame out) hdr);rewrite Eq;exact T.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qz13fd.

Module Qz13fe.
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
Import Qzcab Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb1 Qzcb2 Qz1c3 Qzcac Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Import Qzd42 Qzd44 Qzd41.
Import Qz1bf Qza1 Qz1c1 Qz2f5 Qz4a Qz4f Qzc5e Qz184.
Import alignment.
Import Qzcb9.


Import Qzc0b Qz8f2.
Import Qz13fd.
Theorem initialized_cleared_target_payload input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
has_word sys(strlit "target")target ->exists t hdr bo hp fp sp pl rows n bs,w2n target+16<=w2n pl /\reached Qz1e.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\w2n bs<=w2n hdr /\withdrawal_inputs t pl rows n bs /\leaf_table_slot t bo 64(n2w 0) /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables t bs.
Proof.
intros D start Sys Cut Prior Saved Target;destruct(initialized_output_target_payload input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s & hdr & pl & rows & n & bs & Earlier & At & R2 & Floor & T & Below & W & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
pose proof(output_initialize_withdrawals _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia) W A B)as Wt;destruct(initialized_output_prefix_frame _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep) end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(heap_next bo(n2w 88)));lia).
assert(Z:gas_cell t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(allocate_output,s)=(None,?allocated),Clear:evaluate(clear_output,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(output_request_count_zero allocated t bo (proj1(mapped_preserved _ _ _ _ A Ms)) G Al Range Clear)end. }
assert(Word:leaf_table_slot t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;lia).
apply heap_word_access;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:initial_block_tables t bs).
{ apply(initial_block_tables_frame s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End Qz13fe.

Module Qz13ff.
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
Import Qzc0b Qz8f2.
Import Qz13fe.
Theorem initialized_beacon_target_payload input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
has_word sys(strlit "target")target ->exists b hdr bo arr pl rows n bs,w2n target+16<=w2n pl /\reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo /\w2n bo+88<=w2n arr /\output_fields b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables b bs /\installed_builder_regions b (w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved Target;destruct(initialized_cleared_target_payload input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s & hdr & bo & hp & fp & sp & pl & rows & n & bs & Earlier & At & From & Bo & Low & Room & P & O & Tab & Below & W & Zero & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(prepare_request_allocation s sys bo Ms F0 From)as(u & First & Ru & Fu).
destruct(publish_request_array u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v & arr & Second & Rv & Gap & Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(request_array_reaches_builder v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb & Third & Rb & Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(prefix_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(old_input_frame s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:initial_block_tables b bs).
{ apply(initial_block_tables_frame s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(same_builder_initialization s b bb (proj1 Ms) B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout;pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(returning_builder_regions _ _ _ Mb A (proj1(proj2(proj2 Fb))) H)as(Builder & lo & Limit & Pt & Bt & Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with installed_builder_regions ?st _=>set(post:=st)in * end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(old_input_frame b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:initial_block_tables post bs)by(apply(initial_block_tables_frame b post bs Gb Dom);intros;apply Kt;lia).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qz13ff.
