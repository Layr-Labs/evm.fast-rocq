From Candidate Require Import ProofBatch0059 ProofBatch0029 ProofBatch0025 ProofBatch0024 ProofBatch0042 ProofBatch0051 ProofBatch0062 ProofBatch0028 ProofBatch0011 ProofBatch0000 ProofBatch0022 ProofBatch0021 ProofBatch0001 ProofBatch0044 ProofBatch0027 ProofBatch0006 ProofBatch0002 ProofBatch0013 ProofBatch0014 ProofBatch0004 ProofBatch0053 ProofBatch0054 ProofBatch0007 ProofBatch0010 ProofBatch0055 ProofBatch0023 ProofBatch0030 ProofBatch0012 ProofBatch0036 ProofBatch0035 ProofBatch0009 ProofBatch0056 ProofBatch0058 ProofBatch0057 ProofBatch0039 ProofBatch0003 ProofBatch0034 ProofBatch0032 ProofBatch0045 ProofBatch0038 ProofBatch0061 ProofBatch0048 ProofBatch0050 ProofBatch0043 ProofBatch0041 ProofBatch0040 ProofBatch0052 ProofBatch0005 ProofBatch0031 ProofBatch0060 ProofBatch0049 ProofBatch0063 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0037 ProofBatch0066 ProofBatch0065 ProofBatch0069 ProofBatch0067 ProofBatch0071 ProofBatch0070 ProofBatch0064.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qz1680.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz166c.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz1673 Qz1671 Qz166d Qz1679 Qz167d Qz167f Qz167e Qz1560 Qz1551 Qz1556 Qz1566 Qz1466 Qz670 Qzdcb Qz4a Qz46d.
Local Opaque guest_table guestAst evaluate.
(* Every head of the rollback loop keeps the directory facts and roll_inv (the induction inside state_restore_obl_final). *)
Theorem restore_heads_all {F}(e:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
roll_inv e bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
forall w,witer Qz1ba.journal_guard journal_body e w ->
head_facts e w tx floor log kbuf address prior rn /\roll_inv w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Pe.
apply(restore_heads_inv e _ tx floor log kbuf address prior rn _ M Tx Ord Low Cap N Seed Hist).
- intros x y E(Rx & Ox & Dx);split;[exact(rt_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Rx E)|split;[exact(hist_frame x y tx log E Ox)|exact(dir_ext_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ord E Dx)]].
- exact Pe.
- intros w count Wi Hf Qw Count Pos d en hp outer rws tab key _ Fr W32 Dir Id Reg Pres Ne Al T _.
exact(targets_from_inv e w en tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key
Ord Hf Qw Count Fr W32 Dir Id Reg Pres Ne Al T).
- intros w count en fin rv d Wi Hf Qw Count Pos FrEn T K V _ Run Cf.
exact(rollback_step_core e w en fin tx floor log kbuf address prior rn count rv d bs pl rows n bo arr builder msg fence first
M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf Qw Count Pos FrEn T K V Run Cf).
Qed.
(* At any head of the rollback loop the run_frames invariant holds again, at the head's journal count. *)
Theorem restore_head_live {F}(e w:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->owner_hist e tx log ->
inner_extended e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
witer Qz1ba.journal_guard journal_body e w ->
rollback_live w bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(restore_heads_all e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(dir_ext_from_ext e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At & Dw & count & Le & Count & Keep & Dfull) & (Rw & Ow & Xw)).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp & outer & rws & Reg & _ & Id & Dir & _).
pose proof Dir as(_ & _ & _ & _ & H & _).
exists count,prior,(List.filter(fun r=>bool_decide(table_bytes r=32))rws).
assert(Cc:w2n count<=journal_capacity)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab & key & o & W0 & W8 & W24 & Kn).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
assert(Jc:forall off,off+8<=32 ->gas_cell w(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros off O;unfold gas_cell;apply Keep;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold gas_cell in *;rewrite Keep;[exact Gc|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src & Is & Ad & B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
(* The frame epilogue keeps the run_frames rollback invariant: without a restore it keeps the frame, and with one it ends
   at a rollback-loop head. *)
End Qz1680.

Module Qz1681.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz167d Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Section RollbackDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P := (fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.




End RollbackDispatch.
End Qz1681.

Module Qz1682.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz167d Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].

Import Qz1594.
Definition counter_route (op:word 64):bool:=
match dispatch_route op dispatcher with
|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys
|_=>false
end.
Lemma dispatch_counter_frame {F}(s t:state 64 F) op:
mapped s ->eval s frame_opcode_fetch=Some(ValWord op) ->counter_route op=true ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold counter_route in Check;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(dispatch_route_sound _ _ _ R (dispatch_entry s op) eq_refl)as(_ & Same & _);rewrite Same in Exec.
exact(full_globals_sound key _ (preserves_key_sound key 8) p (proj1(forallb_forall _ _)Check key In) (dispatch_entry s op) z r (proj1 M) Exec). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Keep z _ Run).
- pose proof(mapped_preserved _ (dispatch_entry s op) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
change(FLOOKUP(globals(state_frame t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _ (Keep z _ Run)).
exact(full_globals_sound key _ (preserves_key_sound key 6) exception_fn
ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) entry u _ (proj1 Mz) Body).
Qed.

Lemma counter_route_tail b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->counter_route(n2w b)=true.
Proof.
intros [Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b [144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall (fun n=>counter_route(n2w n)) _) _ b In);vm_compute;reflexivity.
Qed.
End Qz1682.

Module Qz1683.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Open Scope N_scope.
Import Qz1466.

(* Every registered storage table pointer lies at or above lo. *)
Definition pointer_floor(lo:N)(prior:list table_instance):=forall p,registered_storage_table prior p ->lo<=w2n p.

Lemma pointer_floor_nil lo:pointer_floor lo [].
Proof. intros p(src & I & _);destruct I. Qed.




Lemma pointer_floor_cons lo prior fresh:
pointer_floor lo prior ->lo<=w2n(table_address fresh) ->pointer_floor lo(fresh::prior).
Proof.
intros Fl Lo p(src & I & A & B);destruct I as[<-|I];[rewrite <-A;exact Lo|exact(Fl p(ex_intro _ src(conj I(conj A B))))].
Qed.

(* The storage write result shape: same sources, or a fresh table at the new heap pointer, with the heap pointer nondecreasing. *)
End Qz1683.

Module Qz1684.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.

Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167c Qz167b Qz166c Qz1663 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd.
Local Opaque guest_table guestAst evaluate.
(* The rollback facts that the frame_epilogue restore needs, as a frame invariant of run_frames. *)

Import Qz167d Qz1683.

(* rollback_live with the registered storage tables fixed as a parameter. *)
Definition rollback_live_p {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:=
exists rn L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory x tx floor log kbuf address prior(w2n rn) /\
journal_targets x log(w2n rn)(known_journal_table x tx address prior) /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\owner_hist x tx log /\
inner_extended x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p).

Lemma rollback_live_p_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(rn & L & R);exists rn,prior,L;exact R. Qed.

Lemma rollback_live_some_p {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->exists prior,rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof. intros(rn & prior & L & R);exists prior,rn,L;exact R. Qed.

(* The strengthened driver invariant: the rollback invariant for some registered tables, all at or above lo. *)
Definition floored_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior,rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\pointer_floor lo prior.

Lemma floored_live_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(prior & R & _);exact(rollback_live_p_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R). Qed.

Lemma rollback_live_p_frame {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
state_frame y=state_frame x ->rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
rollback_live_p y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros Fr(rn & L & N & Cap & D & T & R & O & E & Cv).
exists rn,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(full_directory_frame x y _ _ _ _ _ _ _ Fr D).
- change(journal_targets(state_frame y)log(w2n rn)(known_journal_table(state_frame y)tx address prior));rewrite Fr;exact T.
- exact(rt_frame x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(hist_frame x y _ _ Fr O).
- exact(ext_frame x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.

Theorem rollback_live_p_heap {F}(x y:state 64 F) hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live_p y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros(rn & L & N & Cap & D & T & R & O & E & Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(below_hp_frame x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry & Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(owner_hist_below x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(transaction_storage_directory_frame x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;apply Keep;unfold contained_word in Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- lia.
-- pose proof(row_segments_below x hp outer b n0 Tro Seg);lia.
-- pose proof(row_segments_below x hp r b n0(proj1(Rws r Ir))Seg);lia.
+ intros i I C0 C16.
rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After ltac:(lia) ltac:(lia) Keep)in C0.
rewrite(journal_cell_keep x y log tx hp i 16 ltac:(lia) After ltac:(lia) ltac:(lia) Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(journal_cell_keep x y log tx hp i 24 ltac:(lia) After ltac:(lia) ltac:(lia) Keep);exact P24.
+ exact(rjk_heap x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(rjk_heap x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After ltac:(lia) ltac:(lia) Keep),(journal_cell_keep x y log tx hp i 8 ltac:(lia) After ltac:(lia) ltac:(lia) Keep),(journal_cell_keep x y log tx hp i 24 ltac:(lia) After ltac:(lia) ltac:(lia) Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell in *;rewrite Keep;[exact Gc|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.

Lemma floored_live_frame {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
state_frame y=state_frame x ->floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->floored_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof. intros Fr(prior & R & Fl);exists prior;exact(conj(rollback_live_p_frame x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Fr R)Fl). Qed.
End Qz1684.

Module Qz1685.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da Qz11db.
Import Qzd5c Qz8b7 Qz11dc.
Import Qz11dd Qz472 Qz118e Qz1b3 Qz1a9 Qz1b0 Qz1b4.
Import Qz11de Qz8c7.
Import Qz10e9 Qz1157 Qz1181 Qz1182 Qz102c Qzd70 Qze78 Qz1091 Qz10bd Qz10ca Qz7c1 Qzccc.
Import Qzad2 Qz1084 Qz10cb Qz10cc Qz10c7 Qz103b Qz10cd Qz10e5 Qz10e8 Qz1155.
Import Qz10eb Qz114b Qz114a Qz111f Qz1104 Qz1103 Qz1136 Qz1147 Qz1156 Qz114e Qz114d Qz114f.
Import Qz114c Qz10ef Qz1144 Qz1105.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* bal_idx_stor's twin of separated_builder_index: a ready instance at the global, apart from the
   protected block/transaction segments and the key buffer, and covered by the catalog segments. *)
Definition separated_storage_index {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\table_bytes r=60 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs tx(old++fresh))r /\apart_from(fun b len=>b=buf /\len=64)r /\
catalog_separates_table segments records zones r.

Lemma separated_storage_index_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
state_frame t=state_frame s ->
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones ->
separated_storage_index t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(separated_storage_index(state_frame t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End Qz1685.

Module Qz1686.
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
Import Qzd70.
Import Qz10e9 Qz10ef Qz10e4 Qz10e8 Qz107e.

Import Qz1157 Qz114d Qz1104.
Import Qz115a Qz1685 Qz11bd.


(* Storage twins of CatalogIndexPeerSet (bal_idx_stor in place of bal_idx_accts). *)
Theorem catalog_index_owned_set_origin_storage {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_storage_index t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
instance_ready s hp r /\instance_ready t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(extra:=fun b len=>instance_segments r b len \/external b len).
assert(Extra:forall h,heap_ptr_at s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len [Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct Ready as(L & _ & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->apart_from extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k [Segment|Other] Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len (or_intror(or_intror(ex_intro _ item(conj In Field)))) Segment)as Separate'.
unfold segment_apart in *;tauto. }
assert(Orig:active_block_transaction_tables s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep & _).
assert(SameName:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(exact(run_keeps_key _ _ (proj1 storage_allocation_keeps_index) (function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run)).
assert(ReadyAtExit:instance_ready t top r).
{ pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content (Grow hp H) W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x (or_intror(or_introl Seg)) Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold heap_ptr_at in P';rewrite P in P';injection P' as <-.
destruct(record_groups_agree t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+ exact ReadyAtExit.
+ split;[|split;[exact Scratch|]].
* intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- destruct(proj2(proj1 Full q In)c k b len (or_intror(or_introl Seg)) Sq);unfold segment_apart;auto.
* intros b len Piece;destruct(SeparatedRanges b len Piece)as((p & size & Owned & L & U) & Away).
split;[exists p,size;auto|exact Away].
Qed.
End Qz1686.

Module Qz1687.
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
Import alignment.
Import Qzddb Qzd5b.
Import Qz102e Qz1049 ProtectedGlobal Qz74 Qz10c7 Qz103a Qz378.
Import Qz10e9 Qz10eb Qz107e.
Import Qzdef Qz8f2 Qzc01 Qz9d Qzdf0.
Import Qz1157 Qz54.
Import Qz1158 Qz1685 Qz11bd.


(* Storage twins of CatalogIndexStorageKey (bal_idx_stor in place of bal_idx_accts). *)
Theorem separated_storage_key_index_frame_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_storage_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
separated_storage_index t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
pose proof(Qzdef.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart,buf in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(instance_span s hp r b len Ready Seg);unfold contained_word in Cell;right;lia.
Qed.
End Qz1687.

Module Qz1688.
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
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157.
Import Qz1182 Qz1685 Qz11bd Qz1181.

Example witness_preserves_storage_index:forallb(Qz17c.entry_ok (builder_index_name true) ws_member)(functions guestAst)=true /\keeps_key (builder_index_name true) ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Storage twins of CatalogIndexWitness (bal_idx_stor in place of bal_idx_accts). *)
Lemma separated_index_older_frame_storage {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name true)=FLOOKUP(globals en)(builder_index_name true) ->
separated_storage_index en bs pl rows n bo arr tx log builder buf segments records zones ->
separated_storage_index last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old Name Index.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(record_groups_agree last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame en last hp next _ _ _ (table_lanes r) _ Content (proj1 Span) W eq_refl Dom Byte _).
intros b len x Seg [Cell End];pose proof(instance_span en hp r b len Ready Seg).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qz1688.

Module Qz1689.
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
Import alignment.
Import Ast.
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef.
Import Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159 Qz81 Qze1 Qz1c7.
Import Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e Qz631 Qz630 Qz628 Qze3.
Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz5ad Qz158 Qz189 Qz16b Qz647 Qz649.
Import Qz648 Qz54 Qz64a Qz50e Qz607 Qz3ab Qz5af Qz54b Qz64b Qz64c Qz334 Qz5b9.
Import Qz64d Qz515 Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672.
Import Qz670 Qz66f Qz662 Qz673 Qzd4 Qz153 Qz184 Qz674 Qz14e Qz521 Qz151 Qz527.
Import Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qz675 Qz8bf Qz690 Qz66e Qz671 Qz8c0.
Import Qz693 Qz676 Qzcb4 Qz6a5.
Import Qz6a6 Qz8c5 Qz6a4 Qz385 Qz63 Qz5ba Qz6aa Qz1c6 Qz4d Qz9f Qzcb5.
Import Qzcb6 Qz17c Qz6a3 Qzcb7 Qz5ac Qzd5a Qz102e Qz103a Qzd60 Qzc0c Qzc08.
Import Qzc09 Qzc06 Qz10bf Qze97 Qz107e Qzd5d Qz10e1 Qze96 Qze98 Qzd5f Qz10ee Qz1154.
Import Qze7 Qz156 Qz8f Qz88a Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qz14b.
Import Qz26 Qz1045 Qz1046 Qz8c Qz1d0 Qz710 Qz1044 Qz679 Qz1048 Qzbfc Qz173 Qz1049.
Import Qza1 Qz17b Qze8d Qz104a Qz471 Qz2ac Qz104b Qz1051 Qz488 Qz107a Qz1052.
Import Qz318 Qz44a Qz10e6 Qz31e Qz31f Qz10d0 Qz1152 Qz651 Qz1153 Qz10e7 Qz107f Qz107b.
Import Qz1055 Qz1079 Qzebc Qz1076 Qz682 Qzdc9 Qze0 Qz1080 Qz1056 Qzefe Qzf83 Qzcd8.
Import Qzef0 Qzed5 Qzeed Qzeef Qze99 ProtectedGlobal Qz87 Qz4e Qz76 Qz335.
Import Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207.
Import Qzc Qz7f Qz365 Qz175 Qzd0 Qzdf Qz393 Qz35d Qz364 Qz65.
Import Qz2 Qz394 Qzde Qz395 Qz396 Qz82 Qz7 Qz1c5 Qz398 Qz38b Qz30a.
Import Qz68 Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f Qz3a0.
Import Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8.
Import Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449 Qz411.
Import Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz382 Qz17a Qz31a Qz31c Qz31d.
Import Qzf7 Qz602 Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fa.
Import Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz10 Qzd1.
Import Qz95a Qzfd Qz103f Qz1040 Qz1041 Qzfe9 Qz10f4 Qz105e Qz10f5 Qzfe7 Qz10f6 Qz10f7.
Import Qz10f8 Qz10fb Qz10fc Qz10ff Qz70 Qz75 Qz8e Qz62 Qz90 Qz6b.
Import Qz47 Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz64e Qz64f Qz650 Qz655 Qz3b8 Qz32b.
Import Qz67a Qz656 Qz67b Qz657 Qz67c Qz67d Qz14a Qz67e Qz627 Qz56f Qz67f Qz152.
Import Qz591 Qz680 Qz681 Qzef Qz8c3 Qz63e Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz15a Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd.
Import Qz8de Qz8f3 Qzbfe Qzbff Qzbfd Qz663 Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c.
Import Qzed2 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).

(* The live bal_idx_stor table: a ready instance at the global's address with 60-byte keys, apart
   from the protected regions and from the 64-byte key buffer. *)
Import Qz11bd.
Definition placed_index_live {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=
exists hp ix,heap_ptr_at s hp /\aligned 3 hp /\w2n h0<=w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\table_bytes ix=60 /\instance_ready s hp ix /\apart_from(with_builder_buffer owns buf)ix /\table_address ix=table_address ref /\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma placed_index_frame {F} ref h0 buf owns (s t:state 64 F):
state_frame t=state_frame s ->placed_index_live ref h0 buf owns s ->placed_index_live ref h0 buf owns t.
Proof.
intros E (hp & ix & H & A & Rg & G & W & R & Sep & Addr & Orig).
exists hp,ix;split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|split;[exact A|split;[exact Rg|]]].
split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)));now rewrite E|split;[exact W|split;[change(instance_ready(state_frame t)hp ix);now rewrite E|auto]]].
Qed.
Section Alloc.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Context(ref:table_instance).
Lemma placed_index_allocation:forall s t rv,reached root start (index_record_alloc true)s ->has_word s(strlit "kb")buf ->
placed_index_live ref h0 buf owns s ->evaluate(index_record_alloc true,s)=(Some(panSem.Return rv),t) ->
placed_index_live ref h0 buf owns t /\owns_kept owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp & r & H & A & (Lo & Max) & Name & Width & Ready & Apart & Addr & Prior).
destruct(builder_index_allocation_returned_setter true s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source true s en C Site)as(tab & key & val & Table & T & Kk & V).
rewrite(proj2(reached_keeps_key _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key true s en buf C K Site)as Arg.
destruct(observed_output_floor table_set_entry_observer(index_record_alloc true)s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(storage_setter_heap_range initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia) Site a);unfold contained_word in Cell;unfold segment_apart in Ap2;lia. }
assert(Bounds:forall b len,with_builder_buffer owns buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl ltac:(pose proof(w2n_lt h0);lia) T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away2 & Rel & Words).
assert(Glob:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true)).
{ exact(run_keeps_key _ _(proj1 storage_allocation_keeps_index)(index_record_alloc true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(replace_arrays r arrays);split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia) Site x);unfold contained_word in Cell;unfold segment_apart in Ap2;lia.
Qed.

End Alloc.
End Qz1689.

Module Qz168a.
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
Import alignment.
Import Ast.
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef.
Import Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159 Qz81 Qze1 Qz1c7.
Import Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e Qz631 Qz630 Qz628 Qze3.
Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz5ad Qz158 Qz189 Qz16b Qz647 Qz649.
Import Qz648 Qz54 Qz64a Qz50e Qz607 Qz3ab Qz5af Qz54b Qz64b Qz64c Qz334 Qz5b9.
Import Qz64d Qz515 Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672.
Import Qz670 Qz66f Qz662 Qz673 Qzd4 Qz153 Qz184 Qz674 Qz14e Qz521 Qz151 Qz527.
Import Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qz675 Qz8bf Qz690 Qz66e Qz671 Qz8c0.
Import Qz693 Qz676 Qzcb4 Qz6a5.
Import Qz6a6 Qz8c5 Qz6a4 Qz385 Qz63 Qz5ba Qz6aa Qz1c6 Qz4d Qz9f Qzcb5.
Import Qzcb6 Qz17c Qz6a3 Qzcb7 Qz5ac Qzd5a Qz102e Qz103a Qzd60 Qzc0c Qzc08.
Import Qzc09 Qzc06 Qz10bf Qze97 Qz107e Qzd5d Qz10e1 Qze96 Qze98 Qzd5f Qz10ee Qz1154.
Import Qze7 Qz156 Qz8f Qz88a Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qz14b.
Import Qz26 Qz1045 Qz1046 Qz8c Qz1d0 Qz710 Qz1044 Qz679 Qz1048 Qzbfc Qz173 Qz1049.
Import Qza1 Qz17b Qze8d Qz104a Qz471 Qz2ac Qz104b Qz1051 Qz488 Qz107a Qz1052.
Import Qz318 Qz44a Qz10e6 Qz31e Qz31f Qz10d0 Qz1152 Qz651 Qz1153 Qz10e7 Qz107f Qz107b.
Import Qz1055 Qz1079 Qzebc Qz1076 Qz682 Qzdc9 Qze0 Qz1080 Qz1056 Qzefe Qzf83 Qzcd8.
Import Qzef0 Qzed5 Qzeed Qzeef Qze99 ProtectedGlobal Qz87 Qz4e Qz76 Qz335.
Import Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207.
Import Qzc Qz7f Qz365 Qz175 Qzd0 Qzdf Qz393 Qz35d Qz364 Qz65.
Import Qz2 Qz394 Qzde Qz395 Qz396 Qz82 Qz7 Qz1c5 Qz398 Qz38b Qz30a.
Import Qz68 Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f Qz3a0.
Import Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8.
Import Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449 Qz411.
Import Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz382 Qz17a Qz31a Qz31c Qz31d.
Import Qzf7 Qz602 Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fa.
Import Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz10 Qzd1.
Import Qz95a Qzfd Qz103f Qz1040 Qz1041 Qzfe9 Qz10f4 Qz105e Qz10f5 Qzfe7 Qz10f6 Qz10f7.
Import Qz10f8 Qz10fb Qz10fc Qz10ff Qz70 Qz75 Qz8e Qz62 Qz90 Qz6b.
Import Qz47 Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz64e Qz64f Qz650 Qz655 Qz3b8 Qz32b.
Import Qz67a Qz656 Qz67b Qz657 Qz67c Qz67d Qz14a Qz67e Qz627 Qz56f Qz67f Qz152.
Import Qz591 Qz680 Qz681 Qzef Qz8c3 Qz63e Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz15a Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd.
Import Qz8de Qz8f3 Qzbfe Qzbff Qzbfd Qz663 Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c.
Import Qzed2 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz11bd.
Import Qz1689.
Import Qze99 Qzc06 Qz189 Qz159.

(* companion predicate on the two concrete builder indices: mutually apart *)
Definition index_pair_apart(ai si:table_instance):=apart_from(instance_segments ai)si /\apart_from(instance_segments si)ai.




Lemma ready_below {F}(s:state 64 F)hp r:instance_ready s hp r ->forall c k,instance_segments r c k ->w2n c+k<=w2n hp.
Proof. intros(B & _ & Wide & C)c k S;destruct(table_contents_segments s hp _ _ _ _ C B Wide c k S)as(_ & _ & Hi);exact Hi. Qed.

(* each segment of a ready table is its header or starts at or above its keys array *)
Lemma ready_arrays_above {F}(s:state 64 F)hp r:
instance_ready s hp r ->forall c k,instance_segments r c k ->
(c=table_address r /\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_ & _ & _ & C);destruct C as(_ & _ & _ & _ & _ & Shape).
assert(Lay:exists pos cap',insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(table_bytes r)(table_stride r)cap' /\cap'=array_capacity(table_arrays_at r)).
{ destruct Shape as[(Lay & _ & _)|(pos & next & ((Lay & _) & _) & _)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos & cap' & ((Hd & NE & OE) & K88 & KN & _) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.

(* relocation of one index above an entry heap h0, the other ready below h0, keeps the pair apart *)



Import Qz676 Qz16b Qz5a4 Qz5ae Qz184.

Lemma slot_value_eq {F}(s:state 64 F)tab off v v':leaf_table_slot s tab off v ->leaf_table_slot s tab off v' ->v=v'.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma small_n2w_inj(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.

(* a ready instance at an empty owned table's address lies inside [tab, stop) *)
Lemma owned_table_span {F}(s:state 64 F)stop tab size stride segs hp r:
empty_owned_table s stop tab size stride segs ->instance_ready s hp r ->table_address r=tab ->
forall c k,instance_segments r c k ->w2n tab<=w2n c /\w2n c+k<=w2n stop.
Proof.
intros(ks & ns & ord & half & L & Hd & _ & _ & _ & _ & _ & End & _)(B & W & Wide & C)Addr.
destruct C as(_ & _ & _ & _ & EndR & Shape).
assert(LH:exists pos next,insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(table_bytes r)(table_stride r)(array_capacity(table_arrays_at r)) /\
node_header s(table_address r)(n2w 0)next(array_capacity(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay & Hr & _)|(pos & next & ((Lay & Hr) & _) & _)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos & next & Lr & Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88 & NO & OL) & K88 & KN & _ & _ & _ & S8 & S32 & S40 & _ & S48).
pose proof Lr as((H88' & NO' & OL') & K88' & KN' & _ & _ & _ & S8' & S32' & S40' & _ & S48').
pose proof(slot_value_eq s tab 32 _ _ S32 S32')as Ek.
pose proof(slot_value_eq s tab 40 _ _ S40 S40')as En.
pose proof(slot_value_eq s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_ & C80).
destruct(Hr 80(n2w(array_capacity(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_ & C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt heap_limit);pose proof(w2n_lt stop).
assert(Ec:2*half=array_capacity(table_arrays_at r)).
{ change((2*half)mod dimword 64=array_capacity(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(slot_value_eq s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply small_n2w_inj;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.

Import Qzcb7 Qz107e.
Example index_names:builder_index_name false=strlit "bal_idx_accts" /\builder_index_name true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.

(* base: at bal_init the account index and the storage index are allocated in consecutive intervals *)
Theorem init_pair_apart {F}(s:state 64 F)lo buf ai si ha hs:
initialized_builder_tables s lo buf builder_rows ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->
index_pair_apart ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct index_names as(Na & Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1 & _ & _ & _ & stop2 & G2 & _ & E2 & stop3 & G3 & _ & E3 & _).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(owned_table_span s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(owned_table_span s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_ & HiA);destruct(SpS c k Sc)as(LoS & _);unfold segment_apart;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS & _);destruct(SpA c k Sc)as(_ & HiA);unfold segment_apart;lia.
Qed.
End Qz168a.

Module Qz168b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz10cc Qz1052 Qz107e Qz107b Qz10c7 Qz103b Qz10bf Qze97 Qz107a Qz104a.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz10e1 Qz10cd Qz632 Qz600.
Import Qz10e5 Qz10e7 Qze99 Qze98 Qze50 Qz1c7 Qz670 Qz17c.
Import Qz10e8 Qz1152 Qz1153 Qz1154 Qzd5a Qz332 Qz602 Qz649.
Import Qz1155 Qz10e9 Qz10eb.
Import Qz114b Qz114a Qz111f Qz1104 Qz1103 Qz1136 Qz1147 Qz1156 Qz114e Qz114d Qz114f.
Import Qz114c.
Import Qz1157 Qz1685 Qz11bd.
Import Qz168a Qz11bf Qzed2 Qz10e4 Qzcb7 Qz107e.

(* Mutual apartness of the two builder indices, stated on the live globals. Ready instances are
   determined by their address, so this pins the pair at every heap pointer. *)
Definition builder_indices_apart {F}(s:state 64 F):=
forall ai si ha hs,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->index_pair_apart ai si.

Lemma init_indices_apart {F}(s:state 64 F)lo buf:
initialized_builder_tables s lo buf builder_rows ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(init_pair_apart s lo buf ai si ha hs Init). Qed.






(* An index allocation keeps a ready peer table that is apart from the allocated index and from
   the key buffer. *)



(* The account index allocation keeps the storage index separated and the pair apart. *)



(* The storage index allocation keeps the account index separated and the pair apart. *)
End Qz168b.

Module Qz168c.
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
Import Qzd70.
Import Qz10e9 Qz10ef Qz10e4 Qz10e8 Qz107e.

Import Qz1157 Qz114d Qz1104.


Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Qz102e Qz1049 ProtectedGlobal Qz74 Qz10c7 Qz103a Qz378.
Import Qz10e9 Qz10eb Qz107e.
Import Qz1157 Qz54.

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
Import alignment.
Import Qzddb Qzd5b.
Import Qz102e Qz1049 ProtectedGlobal Qz74 Qz10c7 Qz103a Qz378.
Import Qz10e9 Qz10eb Qz107e.
Import Qzdef Qz8f2 Qzc01 Qz9d Qzdf0.
Import Qz1157 Qz54.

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
Import Qzdef Qz8f2.
Import alignment.
Import Qz1144 Qz111f Qz1136 Qz114d Qz114e Qz10e4 Qz1150.
Import Qz1157 Qz1159 Qz115a.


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
Import Qz10e9 Qz107e Qz10e1.



Import Qz1685 Qz11bd Qz1157 Qz1158 Qz115a Qz115b Qz1182 Qz1686 Qz1687 Qz1688 Qz1181.

Import Qz168b Qz168a Qz11bf Qzed2 Qz10e4 Qzc09 Qz1159 Qz1049 Qz9d.

(* Both builder indices separated against the same catalog witnesses, and mutually apart. *)
Definition separated_index_pair {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones /\
builder_indices_apart s.

(* The live instances at s behind a pair invariant. *)
Lemma pair_live {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
exists hp ai si,heap_ptr_at s hp /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) /\instance_ready s hp ai /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) /\instance_ready s hp si /\
(forall b len,instance_segments ai b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) /\
(forall b len,instance_segments si b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) /\
apart_from(fun b len=>b=buf /\len=64)ai /\apart_from(fun b len=>b=buf /\len=64)si /\
w2n arr+128<=w2n(table_address ai) /\w2n arr+128<=w2n(table_address si).
Proof.
intros(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds)(Ia & Is & _).
destruct(Ia hp old fresh H B T Gr)as(ai & Na & Wa & Oa & Ra & Pa & Ka & _).
destruct(Is hp old fresh H B T Gr)as(si & Ns & Ws & Os & Rs & Ps & Ks & _).
assert(Span:forall r,instance_ready s hp r ->apart_from(builder_protected_segments bs tx(old++fresh))r ->
forall b len,instance_segments r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(instance_span s hp r b len R Seg)as(L & E).
pose proof R as(Lo & _).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold segment_apart in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.

(* The pair apartness survives any step that keeps both live instances ready (at any heap) and both globals. *)
Lemma apart_kept {F}(s t:state 64 F)ai si ha hs ha' hs':
builder_indices_apart s ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
instance_ready t ha' ai ->instance_ready t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:table_address ai'=table_address ai)by congruence.
assert(Es:table_address si'=table_address si)by congruence.
rewrite(reusable_address_unique t ha2 ha' ai' ai(fresh_instance_is_reusable _ _ _ Ra2)(fresh_instance_is_reusable _ _ _ Ra')Ea).
rewrite(reusable_address_unique t hs2 hs' si' si(fresh_instance_is_reusable _ _ _ Rs2)(fresh_instance_is_reusable _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

Lemma apart_same_frame {F}(s t:state 64 F):state_frame t=state_frame s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address ai)))in Ga.
change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address si)))in Gs.
change(instance_ready(state_frame t)ha ai)in Ra;change(instance_ready(state_frame t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

(* A memory frame on both live instances' segments keeps them ready. *)
Lemma live_kept {F}(s t:state 64 F)hp r:
instance_ready s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->instance_ready t hp r.
Proof. intros R D B K;exact(joint_ready_frame s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma separated_builder_index_same_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
state_frame t=state_frame s ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
separated_index_pair t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia & Is & Ap);split;[exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(separated_storage_index_same_frame s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(apart_same_frame s t E Ap)].
Qed.
Theorem separated_storage_key_index_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
separated_index_pair t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia & Is & Ap)Globals D Byte Around.
split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(separated_storage_key_index_frame_storage s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(pair_live s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))
as(hp & ai & si & H & Ga & Ra & Gs & Rs & Sa & Ss & _ & _ & Oa & Os).
assert(K:forall r,w2n arr+128<=w2n(table_address r) ->instance_ready s hp r ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(instance_span s hp r b len R Seg);unfold contained_word in Cell;right;unfold buf0 in *;lia. }
exact(apart_kept s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals) ltac:(now rewrite Globals)
(live_kept s t hp ai Ra D Byte(K ai Oa Ra))(live_kept s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma separated_index_older_frame_pair {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false) ->
FLOOKUP(globals last)(builder_index_name true)=FLOOKUP(globals en)(builder_index_name true) ->
separated_index_pair en bs pl rows n bo arr tx log builder buf segments records zones ->
separated_index_pair last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia & Is & Ap).
split;[exact(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(separated_index_older_frame_storage en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(pair_live en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))
as(h & ai & si & H & Ga & Ra & Gs & Rs & Sa & Ss & _).
unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
assert(K:forall r,(forall b len,instance_segments r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold contained_word in Cell;lia. }
exact(apart_kept en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks
(live_kept en last hp ai Ra D B(K ai Sa))(live_kept en last hp si Rs D B(K si Ss))).
Qed.


Theorem catalog_index_owned_set_origin_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
instance_ready s hp r /\instance_ready t top r) /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
instance_ready s hp r /\instance_ready t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal(Ia & Is & Ap) Ext Run.
destruct(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)
as(A & (h1 & t1 & ai & H1 & T1 & Ga & Ka & Ra & Ra')).
destruct(catalog_index_owned_set_origin_storage s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)
as(S & (h2 & t2 & si & H2 & T2 & Gs & Ks & Rs & Rs')).
split;[split;[exact A|split;[exact S|exact(apart_kept s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem catalog_index_owned_set_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@catalog_index_owned_set_origin_pair F);try eassumption.
Qed.
Theorem catalog_index_peer_set_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(catalog_index_owned_set_pair s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones
(fun _ _=>False) G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W].
Qed.
End Qz168c.

Module Qz168d.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz118c Qz114a Qz111f Qzc08 Qz670 Qzc06 Qz107e Qzed2 Qz10e4.

Open Scope N_scope.

Import Qz118d.

(* catalog_reads_before with the same bound for the live storage index. *)
Definition catalog_reads_before_pair {F}(s:state 64 F)hp directory segments records zones ceiling:=
catalog_reads_before s hp directory segments records zones ceiling /\
(forall item,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address item)) ->
instance_ready s hp item ->forall b len,instance_segments item b len ->w2n b+len<=ceiling).

Lemma catalog_reads_before_frontier_pair {F}(s:state 64 F)hp directory segments records zones ceiling:
catalog_directory s hp directory segments records zones ->w2n hp<=ceiling ->
catalog_reads_before_pair s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(catalog_reads_before_frontier s hp directory segments records zones ceiling Dir Bound)|].
intros item _ (Floor & Width & Stride & Contents) b len Piece.
pose proof(table_contents_segments _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_ & _ & End);lia.
Qed.

Lemma catalog_reads_before_frame_pair {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:
catalog_directory s hp directory segments records zones ->
catalog_reads_before_pair s hp directory segments records zones ceiling ->
(forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
instance_ready s hp index ->instance_ready t top index ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address sindex)) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
instance_ready s hp sindex ->instance_ready t top sindex ->
catalog_reads_before_pair t top directory more records zones ceiling.
Proof.
intros Dir (Reads & SReads) Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(catalog_reads_before_frame s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:table_address item=table_address sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(reusable_address_unique t top top item sindex
(fresh_instance_is_reusable t top item Ready)(fresh_instance_is_reusable t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End Qz168d.

Module Qz168e.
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
Import Qzdef Qz8f2.
Import alignment.
Import Qz1144 Qz111f Qz1136 Qz114d Qz114e Qz10e4 Qz1150.
Import Qz1157 Qz1159 Qz115a.
Import Qz115b Qz1685 Qz168c Qz168d.

(* Pair (account + storage index) version of CatalogIndexCodeMark. *)

Theorem catalog_index_code_mark_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder keybuf segments next records zones:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
separated_index_pair t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:separated_index_pair en bs pl rows n bo arr tx log builder keybuf segments records zones)
by(exact(separated_builder_index_same_frame_pair s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(separated_builder_index_same_frame_pair fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(catalog_index_peer_set_pair en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) _ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
End Qz168e.

Module Qz168f.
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
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Import Qz1688 Qz1182 Qz1685 Qz168c Qz168d Qz168e.

(* Pair (account + storage index) version of CatalogIndexWitness. *)

Theorem catalog_index_witness_return_pair input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->separated_index_pair en bs pl rows n bo arr tx log builder buf segments records zones ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
separated_index_pair last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(separated_index_older_frame_pair en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run).
- exact(run_keeps_key _ _ (proj1 witness_preserves_storage_index)(after_block_read,en) C (proj2 witness_preserves_storage_index) _ _ Run).
Qed.
End Qz168f.

Module Qz1690.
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
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz450 Qz10ce Qz10cf Qz1052 Qz107b Qz8d7.
Import Qz10cd Qz10bb Qz10d6 Qz10d4 Qz10d7 Qz8e8 Qzab6 Qz1051 Qz629 Qz5ff Qz628 Qz6fe Qzd6e Qz5d5 Qz17c Qzad2 Qz55 Qz6ad.
Import Qz10df Qz10bc Qz1094.
Import Qz1095 Qz10f3 Qz10e9 Qz8b7 Qz10dd Qz64f Qz10d2 Qz10d1 Qz10d0 Qz1097 Qz1032 Qz10d3.
Import alignment.

Import Qz115c Qz1179 Qz1185 Qz114c Qz118a Qz1189 Qzed2 Qz10e4 Qz1159 Qz8f2 Qz1144 Qz111f Qz114e Qz1136 Qz116d Qz1180 Qz1157 Qz54.

Import Qz118b Qz1685 Qz168c Qz168d Qz168e Qz168f.

(* Pair (account + storage index) version of CatalogAccountScan. *)

Definition withdrawal_scan_catalog_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell.

Lemma withdrawal_scan_catalog_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
state_frame t=state_frame s ->withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Frame Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+ split;[|exact(conj Floor(conj Bound Regions))].
exact(separated_builder_index_same_frame_pair s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qz1690.

Module Qz1691.
Import Base Classical.
Import words.
Import panSem.
Import Qz118d Qz118b Qz114e Qz1180 Qz111f Qz1157 Qz8b7 Qz159 Qz54 Qz1144 Qz1159.

Open Scope N_scope.

Import Qz118e Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690.

(* Pair (account + storage index) version of WithdrawalCatalogReadBound. *)

Definition withdrawal_catalog_before_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
catalog_reads_before_pair s hp directory segments records zones ceiling.

Lemma withdrawal_catalog_before_forget_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma withdrawal_catalog_before_seed_pair {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->w2n hp<=ceiling ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Hp End.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions
(catalog_reads_before_frontier_pair s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma withdrawal_catalog_before_same_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
state_frame t=state_frame s ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Same Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(separated_builder_index_same_frame_pair s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(catalog_reads_before_pair(state_frame t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qz1691.

Module Qz1692.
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
Import Qz8b7.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Import Qz10ef Qz114b Qz114a Qz1144 Qz111f Qz1136 Qz1147 Qz1105 Qz1101 Qz1051 Qz17c Qz1103 Qz1104.
Import Qz114d Qz114f Qz114e.
Import Qz1150 Qz118b Qz115a Qz1157 Qz118d Qz118e Qz116d Qz1180 Qz10e4 Qz8f2.

Import Qz118f Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691.

(* Pair (account + storage index) version of WithdrawalCatalogRecordSet. *)

Theorem withdrawal_catalog_owned_record_set_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop) ceiling:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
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
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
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
destruct(catalog_index_owned_set_origin_pair s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index (proj1 Progress) Run)
as(Index' & (h & dest & index & OldHp & NewHp & Name & Same & Old & New) & (h2 & dest2 & sindex & OldHp2 & NewHp2 & SName & SSame & SOld & SNew)).
unfold heap_ptr_at in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
unfold heap_ptr_at in OldHp2,NewHp2;rewrite(proj1 Dir)in OldHp2;injection OldHp2 as <-.
rewrite(proj1 Final)in NewHp2;injection NewHp2 as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(catalog_address_floor_after_growth hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(withdrawal_scan_regions_grow hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia) TxFit ltac:(lia) ltac:(lia) ltac:(lia) Regions).
- apply(catalog_reads_before_frame_pair s t hp top directory parts more records zones ceiling index sindex
Dir Reads (fun b len D a C=>DirKeep b len a D C) Name Same Old New SName SSame SOld SNew).
Qed.
Theorem withdrawal_catalog_owned_record_set_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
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
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _).
pose proof(withdrawal_catalog_before_seed_pair s h bs pl rows n bo arr tx log buf cell directory floor
(w2n h) Catalog Ptr (N.le_refl _))as Before.
destruct(withdrawal_catalog_owned_record_set_before_pair s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external (w2n h) Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated & Keep).
exact(conj(withdrawal_catalog_before_forget_pair t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem withdrawal_catalog_record_set_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h owns(os++fs) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set_pair s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret (fun _ _=>False) Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Run)).
Qed.
End Qz1692.

Module Qz1693.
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
Import Qzd70.
Import Qzd71.
Theorem active_record_set_with_peer_headers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall peer p a,List.In peer tx_rows ->gas_cell s tx(record_offset peer)=Word p ->p<>tab ->
contained_word p 88 a ->memory t a=memory s a) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns G Member Slot M T K V Fit Query Run.
pose proof(proj1(active_record_set s t bs pl rows n bo arr tx log builder in_block row tab key value ret G Member Slot M T K V Fit Query Run))as Done.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split.
2:{ split;[|exact W]. intros peer p x Mem Cell Diff InWord.
destruct(row_binding_member s tx _ _ peer Tx Mem)as(xs & q & ys & Eq & (_ & Sl) & _).
change(gas_cell s tx(record_offset peer)=Word(table_address q))in Sl.
rewrite Sl in Cell;injection Cell as <-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite <-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep (table_address q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto]. }
exact Done.
Qed.
End Qz1693.

Module Qz1694.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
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
Import Qzd60 Qzd6f Qz6a8.
Import Qzd70.
Import Qzd71.
Import Qz1693 Qzd64 Qzc0c Qz8c5.
Open Scope N_scope.
(* P5 head seed: the mark tables (ts+8, ts+40) differ from the six other transaction tables. *)
Lemma tx_slot_tables_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder w j a b:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In w[8;40] ->List.In j[16;32;48;64;24;56] ->gas_cell s tx w=Word a ->gas_cell s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & _ & Tx & Unique & _)Iw Ij Ga Gb Eq;subst b.
rewrite map_app in Unique;apply List.NoDup_app_remove_l in Unique.
unfold tx_rows in Tx.
inversion Tx as[|? y1 ? ys1 R1 T1];subst;clear Tx.
inversion T1 as[|? y2 ? ys2 R2 T2];subst;clear T1.
inversion T2 as[|? y3 ? ys3 R3 T3];subst;clear T2.
inversion T3 as[|? y4 ? ys4 R4 T4];subst;clear T3.
inversion T4 as[|? y5 ? ys5 R5 T5];subst;clear T4.
inversion T5 as[|? y6 ? ys6 R6 T6];subst;clear T5.
inversion T6 as[|? y7 ? ys7 R7 T7];subst;clear T6.
inversion T7 as[|? y8 ? ys8 R8 T8];subst;clear T7.
inversion T8;subst;clear T8.
destruct R1 as((_ & G1) & _);destruct R2 as((_ & G2) & _);destruct R3 as((_ & G3) & _);destruct R4 as((_ & G4) & _);
destruct R5 as((_ & G5) & _);destruct R6 as((_ & G6) & _);destruct R7 as((_ & G7) & _);destruct R8 as((_ & G8) & _).
cbn[record_offset]in G1,G2,G3,G4,G5,G6,G7,G8.
cbn[map]in Unique.
repeat match goal with H:List.NoDup(_::_)|-_ =>apply List.NoDup_cons_iff in H as[? H] end.
cbn[List.In]in Iw,Ij.
destruct Iw as[<-|[<-|[]]];destruct Ij as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
match goal with Ha:gas_cell s tx ?w=Word a,Hb:gas_cell s tx ?j=Word a |- _ =>
repeat match goal with G:gas_cell s tx w=Word(table_address ?y) |- _ =>rewrite G in Ha;injection Ha as Ha;clear G end;
repeat match goal with G:gas_cell s tx j=Word(table_address ?y) |- _ =>rewrite G in Hb;injection Hb as Hb;clear G end end;
subst a;cbn[List.In]in *;intuition congruence.
Qed.
End Qz1694.

Module Qz1695.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz118b Qz118f Qzdd7 Qz8c3 Qzd64 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzd5d Qz8b7 Qz8f2 Qzc0c Qz54 Qz8f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qzd4 Qzc08 Qzd60 Qzd5e Qz184 Qz1 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1190 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz1693 Qz1694 Qz670 Qzd64 Qzc0c.
(* P5 head seed: the 88-byte headers of the journal targets and the destruction and creation tables. *)
Definition journal_header {F}(s:state 64 F)(tx a:word 64):=
exists j tab,List.In j[16;32;48;64;24;56] /\gas_cell s tx j=Word tab /\contained_word tab 88 a.
Definition txh_or_older {F}(bs tx:word 64)(x y:state 64 F):=
forall a,(88<=w2n a /\w2n a+8<=w2n bs) \/contained_word tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma nodup_app_disjoint {A}(l1 l2:list A)x:List.NoDup(l1++l2) ->List.In x l1 ->List.In x l2 ->False.
Proof.
induction l1 as[|y ys IH];intros Nd I1 I2;[destruct I1|].
cbn in Nd;apply List.NoDup_cons_iff in Nd as(Ny & Nd).
destruct I1 as[<-|I1];[apply Ny;apply List.in_or_app;right;exact I2|exact(IH Nd I1 I2)].
Qed.
Lemma journal_row j:List.In j[16;32;48;64;24;56] ->exists r,List.In r tx_rows /\record_offset r=j.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 32 20 24 8)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)|
exists(Build_record_table 24 52 56 32)|exists(Build_record_table 56 20 24 8)];
(split;[unfold tx_rows;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma block_tx_tables_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder j a b:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In j[16;32;48;64;24;56] ->gas_cell s bs 72=Word a ->gas_cell s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Unique & _)Ij Ga Gb Eq;subst b.
destruct(row_binding_member s bs _ old account_index_table Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(xs & q & ys & Eq1 & ((_ & Gq) & _)).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs' & q' & ys' & Eq2 & ((_ & Gq') & _)).
change(gas_cell s bs 72=Word(table_address q))in Gq.
change(gas_cell s tx(record_offset r)=Word(table_address q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(nodup_app_disjoint _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem catalog_read_mark_headers {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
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
pose proof(withdrawal_scan_catalog_frame_pair s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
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
destruct(active_record_set_with_peer_headers en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Peer & Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame_pair last (set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(withdrawal_catalog_record_set_pair en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- split;[exact Keep|].
intros a(j & tab & Ij & Gj & Cj).
destruct(journal_row j Ij)as(r' & Ir & Or).
apply(Peer r' tab a Ir);[rewrite Or;exact Gj| |exact Cj].
intro SameTab;subst tab.
destruct block;cbn[row base]in De.
+ exact(block_tx_tables_apart s bs pl rows n bo arr tx log builder j _ _ Group Ij De Gj eq_refl).
+ exact(tx_slot_tables_apart s bs pl rows n bo arr tx log builder 8 j _ _ Group ltac:(left;reflexivity) Ij De Gj eq_refl).
Qed.
Theorem catalog_address_read_mark_txh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
txh_or_older bs tx s t.
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(catalog_read_mark_headers s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables & Final & Keep & Hd).
split;[exact Tables|split;[exact Final|]].
intros a[(Low & Early)|[In|H]];[| |exact(Hd a H)].
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Keep tx 72 a(or_intror(conj eq_refl eq_refl))In).
Qed.
End Qz1695.

Module Qz1696.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz118b Qz118f Qzdd7 Qz8c3 Qzd64 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzd5d Qz8b7 Qz8f2 Qzc0c Qz54 Qz8f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qzd4 Qzc08 Qzd60 Qzd5e Qz184 Qz1 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1190 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz1695 Qzc06 Qzc08 Qz159 Qz675.
(* P5 head seed: layout of the journal-target headers under the active tables. *)
Lemma journal_header_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder j tab:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->gas_cell s tx j=Word tab ->
exists hp,heap_ptr_at s hp /\88<=w2n tab /\w2n tab+88<=w2n hp /\
forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->segment_apart b len tab 88.
Proof.
intros G Ij Gj.
pose proof G as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q(old++fresh))by(apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q Iq)as((Base & Width & Str & Rep) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
destruct(table_contents_segments s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo & _ & Hi).
exists hp;rewrite Tq;refine(conj H(conj Lo(conj Hi _))).
intros b len O;exact(Apart b len _ _ O Seg).
Qed.
End Qz1696.

Module Qz1697.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz118b Qz118f Qzdd7 Qz8c3 Qzd64 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzd5d Qz8b7 Qz8f2 Qzc0c Qz54 Qz8f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qzd4 Qzc08 Qzd60 Qzd5e Qz184 Qz1 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1190 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz1695 Qz1696 Qzc06 Qzc08 Qz159 Qz675 Qzd66 Qzd65 Qzde Qz4a Qz1266 Qz4f Qzc0c Qz8c5.
Import Parameters.
(* P5 head seed: journal-target headers against the message tables and the child frame. *)
Lemma header_msg_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->journal_header s tx a ->
w2n a+8<=scratchStart /\(forall off,off+8<=176 ->a<>(msg+n2w off)%w).
Proof.
intros Cover(hp & old & fresh & warm & H & _ & Lim & _ & TF & FM & MF & FH & _ & Ts & _ & Tx & _ & Group & _ & Bounds)(j & tb & Ij & Gj & Ca).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Group q Iq)as((Base & Width & Str & Rep) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
destruct(table_contents_segments s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo & _ & Hi).
assert(Mreg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
pose proof(Apart _ _ _ _ Mreg Seg)as Sep;unfold segment_apart in Sep.
pose proof limit_scratch;rewrite<-Tq in *;destruct Ca as[C1 C2].
split;[lia|].
intros off Off Eq';apply(f_equal w2n)in Eq';rewrite frame_slot_offset in Eq' by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma header_child_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a child:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->journal_header s tx a ->frame_record child ->
forall off,off<=280 ->a<>(child+n2w off)%w.
Proof.
intros Cover O Ha(Lo & Hi & _)off Off Eq.
destruct(header_msg_layout s bs pl rows n bo arr tx log builder msg fence first owns a Cover O Ha)as(Sc & _).
apply(f_equal w2n)in Eq;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1697.

Module Qz1698.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz118b Qzd64 Qz8b7 Qz1182 Qz114b Qz114a Qz1156 Qz1136 Qzddb Qzd60 Qzd5e Qzd5d Qzc09 Qzc08 Qz670 Qzc06 Qz1180 Qz111f Qz107e Qz1157 Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz2ac Qze3 Qz159 Qz4f Qz8de Qz1 Qz118d Qz118e.
Open Scope N_scope.

Import Qz1194 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692.

(* Pair (account + storage index) version of ActiveCatalogAllocation. *)

Theorem active_catalog_older_frame_before_pair {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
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
assert(IndexNameS:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(apply Names;right;right;right;right;left;reflexivity).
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
-- exact(separated_index_older_frame_pair s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName IndexNameS Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(proj1 Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
destruct(proj1(proj2 Ix) hp os fs OldHp Block Tx Full)as(sindex & SGlobal & _ & _ & SReady & _).
refine(catalog_reads_before_frame_pair s t hp top directory parts parts records zones ceiling index sindex
Dir Reads DirectoryKeep Global IndexName Ready _ SGlobal IndexNameS SReady _).
{ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia. }
{ pose proof SReady as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes sindex) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia. }
Qed.
Theorem active_catalog_older_frame_pair {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(withdrawal_catalog_before_seed_pair s hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog OldHp (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated & Bound).
exact(conj Updated(withdrawal_catalog_before_forget_pair t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import Qz4f8 Qz679 Qz455 Qz2f2 Qz31e Qz197 Qzab5 Qz1193 Qz109b Qz54 Qz44f Qz17c Qzddd.
Example empty_storage_global:
forallb(fun k=>forallb(Qz17c.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)[builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_empty_account_catalog_pair {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start empty_sender_call s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n sponge_frontier<=w2n bs ->evaluate(empty_sender_call,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia) Run)
as(top & [Old New Align Span _ _ Domain Byte Keep] & Names).
assert(NamesS:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;assert(In2:List.In k([strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]++[builder_index_name true]))by exact In.
destruct(List.in_app_or _ _ k In2)as[I|[<-|[]]];[exact(Names k I)|].
pose proof empty_storage_global as Keys;cbn[forallb]in Keys;rewrite Bool.andb_true_r in Keys;apply andb_true_iff in Keys as(OK & Key).
exact(run_keeps_key _ _ OK (empty_sender_call,s)(proj1(path_mapped _ _ _ _ M At))Key _ _ Run). }
exact(active_catalog_older_frame_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M At) Group Catalog Old New Align Span Domain Byte (fun a _ H=>Keep a H) NamesS).
Qed.
End Qz1698.

Module Qz1699.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz1191 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.




End ActiveAccountLookup.
End Qz1699.

Module Qz169a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz64 Qz1190 Qz118b Qz117f Qz1182 Qzddd Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1195 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).


End ActiveAccountLookup.
End Qz169a.

Module Qz169b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz11e5 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).




End ExternalCode.
End Qz169b.

Module Qz169c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102e Qz103a Qzd60 Qz6a4 Qz8c5 Qzc0c Qzc08 Qzc09 Qzc06 Qz4a Qz670 Qz10bf Qz6a5.
Open Scope N_scope.
Import Parameters.
Import Qz8b7.
Import Qzd5a Qzcb7 Qze97 Qz107e Qzd5d Qz10e1 Qze96 Qze98 Qz5ad.
Import Qz10e2.
Theorem initialized_builder_index_pair {F}(s:state 64 F)lo buf hp:
sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf builder_rows ->
exists account storage (cut:word 64),
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address account)) /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address storage)) /\
table_bytes account=28 /\table_bytes storage=60 /\instance_ready s hp account /\instance_ready s hp storage /\
(forall b n,instance_segments account b n ->w2n lo<=w2n b /\w2n b+n<=w2n cut) /\
(forall b n,instance_segments storage b n ->w2n cut<=w2n b /\w2n b+n<=w2n buf).
Proof.
intros Low Fit (acct & _ & A & _ & stor & NameA & B & Ea & stop & NameS & C & Es & End).
change(w2n stop<=w2n buf)in End.
destruct(empty_row_instance s acct stor (Build_record_table 0 28 32 32) ltac:(lia)
ltac:(split;[change(table_key_width 28);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Ea)
as(ra & AddrA & SizeA & _ & ReadyA).
destruct(empty_row_instance s stor stop (Build_record_table 0 60 64 32) ltac:(lia)
ltac:(split;[change(table_key_width 60);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Es)
as(rs & AddrS & SizeS & _ & ReadyS).
assert(Lift:forall r h,instance_ready s h r ->w2n h<=w2n hp ->instance_ready s hp r).
{ intros r h (Base & Width & Wide & Content) Below;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s s h hp _ _ _ (table_lanes r) _ Content Below Width eq_refl eq_refl eq_refl _);reflexivity. }
exists ra,rs,stor;split;[rewrite AddrA;exact NameA|split;[rewrite AddrS;exact NameS|]].
split;[exact SizeA|split;[exact SizeS|split;[apply(Lift _ _ ReadyA);lia|split;[apply(Lift _ _ ReadyS);lia|]]]].
split;intros b n Seg.
- destruct(instance_span s stor ra b n ReadyA Seg)as(L & H);rewrite AddrA in L;lia.
- destruct(instance_span s stop rs b n ReadyS Seg)as(L & H);rewrite AddrS in L;lia.
Qed.
End Qz169c.

Module Qz169d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz10cc Qz1052 Qz107e Qz107b Qz10c7 Qz103b Qz10bf Qze97 Qz107a Qz104a.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz10e1 Qz10cd Qz632 Qz600.
Import Qz10e5 Qz10e7 Qze99 Qze98 Qze50 Qz1c7 Qz670 Qz17c.
Import Qz10e8 Qz1152 Qz1153 Qz1154 Qzd5a Qz332 Qz602 Qz649.
Import Qz1155 Qz10e9 Qz10eb.
Import Qz114b Qz114a Qz111f Qz1104 Qz1103 Qz1136 Qz1147 Qz1156 Qz114e Qz114d Qz114f.
Import Qz114c.
Import Qz1157 Qz1685 Qz11bd.
Import Qz168a Qz11bf Qzed2 Qz10e4 Qz107e.


Import Qz168b Qzd5d Qzcb7 Qz169c Qz8b7 Qz10e3.

(* Storage twin of initialized_builder_index_row: right after bal_init, while the block group still
   protects the whole builder arena [builder, hp), the bal_idx_stor instance is apart from the block
   prefix, the would-be transaction record at hp, every group member and the key buffer. *)
Theorem initialized_storage_index_row {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf builder_rows ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder) hp)members ->
exists r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
table_bytes r=60 /\w2n builder<=w2n(table_address r) /\instance_ready s hp r /\apart_from(builder_protected_segments bs hp members)r /\
apart_from(fun b len=>b=buf /\len=64)r.
Proof.
intros Low Before Fit Tables Group.
destruct(initialized_builder_index_pair s builder buf hp ltac:(unfold sourceBase in *;lia) Fit Tables)
as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(Order:w2n cut<=w2n buf).
{ pose proof Rs as(_ & _ & _ & C).
destruct(table_contents_segments s hp _ _ _ _ C(proj1 Rs)(proj1(proj2(proj2 Rs)))(table_address st)88)as(_ & _ & _).
- left;split;reflexivity.
- destruct(Ss(table_address st)88 ltac:(left;split;reflexivity));lia. }
assert(Floor:forall b len,instance_segments st b len ->w2n builder<=w2n b /\w2n b+len<=w2n buf).
{ intros b len Seg;destruct(Ss b len Seg);destruct(Sa(table_address ac)88 ltac:(left;split;reflexivity));lia. }
assert(Slab:withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold withdrawal_block_regions;cbn[builder_end builder_base];tauto).
exists st;split;[exact Ns|split;[exact Ws|split;[destruct(Floor(table_address st)88 ltac:(left;split;reflexivity));lia|split;[exact Rs|split]]]].
- intros b len c k Own Seg;destruct(Floor c k Seg)as(L & H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer & In & PeerSeg)]].
+ left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
+ right;lia.
+ destruct(proj1 Group peer In)as(_ & Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold segment_apart in *;lia.
- intros b len c k (-> & ->) Seg;right;specialize(Floor c k Seg);lia.
Qed.

(* Storage-index companion of indexed_block_tables (same block-level shape: the transaction
   record slot is the current heap). *)
Definition indexed_storage_block {F}(s:state 64 F)bs(arr:word 64):=
exists hp buf r,heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\table_bytes r=60 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(fun b len=>b=buf /\len=64)r /\
forall items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->(forall q,List.In q items ->instance_ready s hp q) ->
apart_from(builder_protected_segments bs hp items)r.

Theorem prepared_indexed_storage {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->
prepared_block_tables s bs pl rows n bo arr ->indexed_storage_block s bs arr /\builder_indices_apart s.
Proof.
intros Low Before(hp & log & builder & buf & items & H & J & Buf & Tables & Start & Fit & Bl & Gr & ND & Bounds).
destruct(initialized_storage_index_row s bs pl rows n log bo arr builder hp buf items Low ltac:(lia) Fit Tables Gr)
as(r & Index & Width & Order & Ready & Apart & Scratch).
split;[|exact(init_indices_apart s builder buf Tables)].
exists hp,buf,r;split;[exact H|split;[exact Buf|split;[exact Index|split;[exact Width|split;[lia|split;[exact Ready|split;[exact Scratch|]]]]]]].
intros xs Bx Rx;rewrite <-(bound_instance_list_unique s hp hp bs _ items xs Bl Bx(fun q In=>proj1(proj1 Gr q In))Rx);exact Apart.
Qed.

(* Storage twin of active_builder_index. *)



(* separated_storage_index is active_storage_index plus the catalog conjunct for the live index. *)
End Qz169d.

Module Qz169e.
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
Import Qz10e9 Qz169d Qz168b.

Example fresh_keeps_storage_global:
forallb(Qz17c.entry_ok (builder_index_name true) fresh_index_routines)(functions guestAst)=true /\
keeps_key (builder_index_name true) fresh_index_routines Qz8c7.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Storage twin of fresh_call_indexed_tables: the block-level storage-index separation at the
   fresh_tx call becomes active_storage_index for the new transaction. *)
End Qz169e.

Module Qz169f.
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
Import Qz10e9 Qz111f Qz114e Qz1157 Qz114d Qz1156 Qz116d Qz1180 Qz1136 Qz1147 Qz1104 Qz1103 Qz1146.
Import Qz110b Qzc09 Qzc06 Qz1685 Qz13a2 Qz1390 Qz169d Qz169e Qz168b Qz168a Qz169c Qz118b.

(* Storage-index twin of block_catalog_views' second component. *)
Definition block_storage_view {F}(s:state 64 F)hp segments records zones:=
forall r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) ->
instance_ready s hp r ->catalog_separates_table segments records zones r.

(* withdrawal_scan_catalog with the storage index separated against the same catalog witnesses. *)
Definition withdrawal_scan_catalog_storage {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
(catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell) /\
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones.



Theorem prepared_block_catalog_storage {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n arr ->
prepared_block_tables s bs pl rows n bo arr ->
exists hp directory last buf,
let parts:=directory_segments directory last hp in
block_storage_view s hp parts(fun _=>False)(fun _ _ _ _=>False) /\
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
{ destruct(initialized_builder_index_pair s directory buf hp ltac:(unfold sourceBase in *;lia) Fit Built)
as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(LastAc:last=table_address ac).
{ destruct index_names as(Nf & _);rewrite Nf,Index in Na;unfold ValWord in Na;congruence. }
assert(Cut:w2n last+88<=w2n cut)by(destruct(Sa(table_address ac)88 ltac:(left;split;reflexivity));rewrite LastAc;lia).
assert(StAddr:w2n cut<=w2n(table_address st))by(destruct(Ss(table_address st)88 ltac:(left;split;reflexivity));lia).
intros r Global Ready b len Segment;apply Protected.
assert(E0:table_address r=table_address st)by(rewrite Ns in Global;unfold ValWord in Global;congruence).
pose proof(instance_segment_after_header s hp r Ready b len Segment)as Earlier.
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
rewrite E0 in Earlier;unfold parts,directory_segments;repeat split;try lia;right;lia. }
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

(* Storage twin of fresh_call_catalog_indexed_tables: the first call. *)
Theorem fresh_call_catalog_indexed_storage {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->indexed_block_tables s bs pl rows n bo arr ->
catalog_directory s hp0 directory parts records zones ->
block_catalog_views s hp0 bs parts records zones ->
indexed_storage_block s bs arr ->block_storage_view s hp0 parts records zones ->
catalog_address_floor directory records zones floor ->floor<=w2n hp0 ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n cell+8<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
catalog_protected_region parts records zones bs 80 ->
catalog_protected_region parts records zones cell 8 ->
catalog_protected_region parts records zones keybuf 64 ->
catalog_protected_region parts records zones (block_key_address bs)52 ->
exists tx log,heap_ptr_at s tx /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf /\w2n arr+128<=w2n keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog_storage t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs (hp & log & buf & old & r & H & J & Buf & Align & Arr & Fit & Bl & Gr & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
Dir LayoutFloor Storage SView HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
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
destruct Storage as(hs & bufs & st & Hs & Bufs & SIndex & SWidth & SOrder & SReady & SScratch & SApartAll).
unfold heap_ptr_at in Hs;rewrite H in Hs;injection Hs as <-.
rewrite Buf in Bufs;injection Bufs as <-.
pose proof(SApartAll old Bl(fun q In=>proj1(proj1 Gr q In)))as SApart.
exists stop,more,records,zones;split.
2:{ intros h xs ys Heap Bx Ty G;unfold heap_ptr_at in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(bound_instance_list_unique t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In))))]).
assert(Y:fresh=ys)by(refine(bound_instance_list_unique t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_intror In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In))))]).
subst xs ys;exists st;split.
+ rewrite(run_keeps_key _ _ (proj1 fresh_keeps_storage_global) (_,s)(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_keeps_storage_global) _ _ Run);exact SIndex.
+ split;[exact SWidth|split;[exact SOrder|split]].
* destruct SReady as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes st) _ Content ltac:(lia) W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold contained_word in Cell;apply Cells;lia.
* split.
2:{ exact(conj SScratch(catalog_table_after_growth s hp st parts records zones more records zones SReady (SView st SIndex SReady) Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(SApart b len c k (or_introl Pfx) Seg).
-- exact(SApart b len c k (or_intror(or_introl Tx)) Seg).
-- apply in_app_or in In as[O|N];[exact(SApart b len c k (or_intror(or_intror(ex_intro _ q(conj O Sq)))) Seg)|].
destruct(ordered_instance_range t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(instance_span t hq q b len Rq Sq);pose proof(instance_span s hp st c k SReady Seg);right;lia. }
split;[exact FinalDir|split].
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
End Qz169f.

Module Qz16a0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz670.
Import Qz8f2.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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

Import Qz1393 Qz111f.
Import Qz116d Qzd57 Qz10e3 Qz1180 Qz1390 Qzc08 Qz10e9 Qzce0 Qz169e Qz168b Qzc09 Qz13a3 Qz1685 Qz168c Qz1690 Qz169f Qz169d.

(* prior_withdrawal_catalog with the storage-index seed and its catalog view on the same witnesses
   (appended last, so the original projections are unchanged). *)
Definition prior_withdrawal_catalog_pair {F}(s:state 64 F)bo arr pl rows n bs cell:=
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
catalog_protected_region parts records zones (block_key_address bs)52 /\
indexed_storage_block s bs arr /\block_storage_view s hp parts records zones /\builder_indices_apart s.

Lemma prior_withdrawal_catalog_pair_base {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog_pair s bo arr pl rows n bs cell ->prior_withdrawal_catalog s bo arr pl rows n bs cell.
Proof.
intros(A & B & C & hp & directory & parts & records & zones & keybuf & floor & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & _).
split;[exact A|split;[exact B|split;[exact C|]]].
exists hp,directory,parts,records,zones,keybuf,floor;tauto.
Qed.

Lemma scan_storage_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog_storage s bs pl rows n bo arr tx log buf cell directory floor ->builder_indices_apart s ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & (Dir & Snap & Ix & Floor & Bound & Regions) & St) Ap.
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj(conj Ix(conj St Ap))(conj Floor(conj Bound Regions))))).
Qed.

(* fresh_tx keeps both live builder indices (its writes are above the old heap), hence their apartness. *)
Lemma fresh_keeps_apart {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
indexed_block_tables s bs pl rows n bo arr ->indexed_storage_block s bs arr ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros M B At U P Cut Run (hp & log & buf & old & ai & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ga & _ & _ & Ra & _)
(hs & bufs & si & Hs & _ & Gs & _ & _ & Rs & _) Ap.
unfold heap_ptr_at in H,Hs;rewrite H in Hs;injection Hs as <-.
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Hb & _ & (_ & Dom & Byte & Older)).
unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
assert(Kept:forall r,instance_ready s hp r ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r R b len a Seg Cell;pose proof(instance_span s hp r b len R Seg)as(L & E);pose proof R as(Lo & _).
apply Older;unfold contained_word in Cell;unfold sourceBase in Lo;lia. }
exact(apart_kept s t ai si hp hp hp hp Ap Ga Ra Gs Rs
(run_keeps_key _ _ (proj1 fresh_keeps_index_global)(_,s) Code(proj2 fresh_keeps_index_global) _ _ Run)(run_keeps_key _ _ (proj1 fresh_keeps_storage_global)(_,s) Code(proj2 fresh_keeps_storage_global) _ _ Run)
(live_kept s t hp ai Ra Dom Byte(Kept ai Ra))(live_kept s t hp si Rs Dom Byte(Kept si Rs))).
Qed.

Theorem returning_transaction_catalog_after_fresh_with_journal_pair {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start(transaction_with_catalog system)s ->
evaluate(transaction_with_catalog system,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog_pair s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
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
withdrawal_scan_catalog_pair mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(returning_sequence Qz8c7.fresh_tx_call (transaction_after_fresh system)s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Site:reached Qz1e.entry_call start Qz8c7.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh(prior_withdrawal_catalog_pair_base s bo arr pl rows n bs cell C))as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key & SIx & SView & Apart).
destruct(fresh_call_catalog_indexed_storage start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia) Bs Ix Dir Views SIx SView Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj(scan_storage_pair _ _ _ _ _ _ _ _ _ _ _ _ _ Active(fresh_keeps_apart start s mid lower bs pl rows n bo arr M B Site U P Before Fresh Ix SIx Apart))Buf)))))))))).
Qed.
End Qz16a0.

Module Qz16a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz1191 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.
(* P5 (A): the optional account lookup with the observe hook widened to the tx record. *)




End ActiveAccountLookup.
End Qz16a1.

Module Qz16a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz64 Qz1190 Qz118b Qz117f Qz1182 Qzddd Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Import Qz16a1.
Local Opaque evaluate guest_table guestAst.

Import Qz1195 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
(* P5 (A): get_account with the observe hook widened to the tx record. *)


End ActiveAccountLookup.
End Qz16a2.

Module Qz16a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Import Qz16a2.
Local Opaque evaluate guest_table guestAst.


Import Qz11e5 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).
(* P5 (A): ext_code_of with the observe hook widened to the tx record. *)




End ExternalCode.
End Qz16a3.

Module Qz16a4.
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

Import Qz13ad Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz16a3 Qz1099 Qz670 Qz8c7 Qzcc9 Qzcee Qzd14.
(* P5 (A): reusable tx-record keeps for the witness read and for ext_code_of under an active catalog. *)
Theorem witness_keeps_tx input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out after_block_read u ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,contained_word tx 72 a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 In.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & BsG & _).
destruct(output_nibble_order input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(witness_word_kept u fin a0 res(path_code _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High ltac:(lia) Nib0 ltac:(lia) ltac:(lia) U P Witness WTime).
Qed.
End Qz16a4.

Module Qz16a5.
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
Import Qzdef Qz8f2.
Import alignment.
Import Qzdf0 Qz1693 Qz1694 Qz1695 Qz8c3 Qz662 Qzdef Qz670.
(* P5 head seed: the ts+40 code-key mark keeps the journal-target headers. *)
Theorem mark_active_code_key_headers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(active_record_set_with_peer_headers en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia) Covered Body)as(Done & Peer & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split;[intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C)|].
intros x(j & tab & Ij & Gj & Cx);change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
destruct(journal_row j Ij)as(r' & Ir & Or).
apply(Peer r' tab x Ir);[change(gas_cell(state_frame en)tx(record_offset r')=Word tab);rewrite Entry,Or;exact Gj| |exact Cx].
intro SameTab;subst tab.
exact(tx_slot_tables_apart s bs pl rows n bo arr tx log builder 40 j _ _ G ltac:(right;left;reflexivity) Ij(proj2 Slot)Gj eq_refl).
Qed.
End Qz16a5.

Module Qz16a6.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdf0 Qzd64 Qz8f2.
Import Qz10e9 Qz10ea Qz10ec Qz10f1 Qzdf1.
Import Qz1147 Qz1144 Qz111f Qz1136 Qz10ff Qz1104 Qzbfc.
Import Qz1148 Qz1151 Qz114e.
Import Qz1158 Qz1157 Qz115b.
Import Qz114c Qzd5e Qzd5d.
Import Qz115c Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692.

(* Pair (account + storage index) version of CatalogIndexedGetCode. *)

Import Qz1695 Qz1696 Qz16a5 Qzdef Qz4a.
(* P5 head seed: get_code keeps the journal-target headers. *)
Theorem catalog_indexed_get_code_headers {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_index_pair t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,contained_word tx 72 a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
refine(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>catalog_table_snapshot x stop bs pl rows n bo arr tx log builder more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_index_pair x bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,contained_word tx 72 a ->memory x a=memory s a) /\
(forall a,journal_header s tx a ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))) _ _ Run).
- intros x y stop more Grow Data Dom Byte (Snap & Gr & Ix & Retained & Earlier & TxKept & HdKept).
assert(Keep:unchanged_around_bytes x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(catalog_snapshot_frame_with_write x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia) Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(active_storage_key_frame x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(separated_storage_key_index_frame_pair x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
split;[intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(TxKept a In)|].
intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(HdKept a In).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(separated_storage_key_index_frame_pair s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(catalog_snapshot_frame_with_write s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(catalog_code_mark u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(catalog_index_code_mark_pair u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu (proj1 Progress) Fit Key Mark).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- split.
++ intros a L E.
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
++ split.
** intros a In.
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
rewrite(Words tx 72 a(or_intror(conj eq_refl eq_refl))In).
apply W;right;destruct In;lia.
** intros a(j & tb & Ij & Gj & Ca).
destruct(journal_header_layout s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1 & _ & Lo1 & Hi1 & Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep.
destruct(mark_active_code_key_headers u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & _ & Hd).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(Gju:gas_cell u tx j=Word tb).
{ unfold gas_cell in *;rewrite W;[exact Gj|right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
rewrite(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
apply W;unfold buf in *;destruct Ca,Sep;[right|left];lia.
Qed.
End Qz16a6.

Module Qz16a7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.

Import Qz1695 Qz16a1.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz1191 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.
(* P5 head seed: the optional account lookup with the observe hook widened by the journal-target headers. *)
Theorem active_catalog_optional_account_observe_txh {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
mapped s ->active_catalog_pair s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog_pair last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog_pair x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->active_catalog_pair y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(catalog_address_read_mark_txh x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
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
Theorem output_active_catalog_optional_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(active_catalog_optional_account_observe_txh s t addr rv observe Preserve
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
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return_pair input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qz16a7.

Module Qz16a8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz64 Qz1190 Qz118b Qz117f Qz1182 Qzddd Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Import Qz16a1.
Import Qz1695 Qz1696 Qz16a7 Qz16a2 Qz159.
Local Opaque evaluate guest_table guestAst.

Import Qz1195 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
(* P5 head seed: get_account with the observe hook widened by the journal-target headers. *)
Theorem output_active_catalog_account_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(output_active_catalog_optional_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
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
split.
- apply(AtFrame mid t Result).
exact(returning_empty_account_catalog_pair start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros a[(Low & Early)|[(Lo2 & Hi2)|(j & tb & Ij & Gj & Ca)]];[exact(Keep a ltac:(lia))|exact(Keep a ltac:(lia))|].
destruct(journal_header_layout b bs pl rows count bo arr tx log builder j tb(proj1 B)Ij Gj)as(hp' & Hp' & _ & Hi' & _).
unfold Qz159.heap_ptr_at in Ptr,Hp';rewrite Ptr in Hp';injection Hp' as <-.
apply Keep;destruct Ca;lia.
Qed.
End ActiveAccountLookup.
End Qz16a8.

Module Qz16a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Import Qz16a2.
Import Qz1695 Qz16a6 Qz16a8 Qz16a3.
Local Opaque evaluate guest_table guestAst.


Import Qz11e5 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).
(* P5 head seed: ext_code_of with the observe hook widened by the journal-target headers. *)
Theorem output_active_catalog_get_code_txh input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog_pair s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t /\
txh_or_older bs tx s t.
Proof.
intros D start Out Site (Group & Catalog) Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(catalog_indexed_get_code_headers s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia) ltac:(lia) KeyEarly (proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _ & _ & TxK & HdK).
split.
2:{ intros a[(Low & Early)|[In|H]];[|exact(TxK a In)|exact(HdK a H)];exact(active_code_operand s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia) ltac:(lia) Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b n ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem output_active_catalog_ext_code_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(output_active_catalog_account_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Preserve (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_txh input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qz16a9.

Module Qz16aa.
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

Import Qz13ad Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz16a3 Qz1099 Qz670 Qz8c7 Qzcc9 Qzcee Qzd14.
Import Qz16a4 Qz16a9 Qz1695 Qz1696 Qz4a Qz159 Qzd5d Qzd5e Qzd4.
(* P5 head seed: the witness read and ext_code_of keep the journal-target headers. *)
Lemma header_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder a:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->journal_header s tx a ->
exists hp,heap_ptr_at s hp /\w2n bs+80<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros G(j & tb & Ij & Gj & Ca).
destruct(journal_header_layout s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp & H & Lo & Hi & Ap).
assert(Pre:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity).
pose proof(Ap _ _ Pre)as Sep;unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep.
exists hp;destruct Ca;split;[exact H|lia].
Qed.
Theorem witness_keeps_headers input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out after_block_read u ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,journal_header u tx a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 Ha.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_above_block u bs pl rows n bo arr tx log builder a0 Tables Ha)as(hp & Hp & Lo & Hi).
pose proof Tables as(hp' & os & fs & Hp' & _ & High & _ & _ & BsG & _).
unfold heap_ptr_at in Hp,Hp';rewrite Hp in Hp';injection Hp' as <-.
destruct(output_nibble_order input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
apply(witness_word_kept u fin a0 res(path_code _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High Hi Nib0 ltac:(lia) ltac:(lia) U P Witness WTime).
Qed.
Lemma header_slot_kept {F}(x s:state 64 F)tx a:
w2n tx+72<dimword 64 ->(forall b,contained_word tx 72 b ->memory x b=memory s b) ->journal_header s tx a ->journal_header x tx a.
Proof.
intros Fit K(j & tb & Ij & Gj & Ca);exists j,tb;split;[exact Ij|split;[|exact Ca]].
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
unfold gas_cell in *;rewrite K;[exact Gj|unfold contained_word;rewrite frame_slot_offset by lia;lia].
Qed.
Theorem ext_code_keeps_txh input ctxt s0 k out s t addr lower rv bs pl rows count bo arr tx log buf cell directory floor:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out ext_body s ->
active_block_transaction_tables s bs pl rows count bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ext_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(active_block_transaction_tables t bs pl rows count bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog_pair t bs pl rows count bo arr tx log buf cell directory floor) /\
forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros CellFit BufFit KeyEarly ArrEnd D start Out Site Tables Catalog Floor Front Lo Hi Addr U P Run Time.
pose proof Tables as(hs & os & fs & Hs & _ & HighS & _ & TxS & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hs);lia).
refine(output_active_catalog_ext_code_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd
input ctxt s0 k out s t addr lower rv(fun x=>forall a,contained_word tx 72 a \/journal_header s tx a ->memory x a=memory s a)D Out Site(conj Tables Catalog)
Floor Front Lo Hi Addr U P _(fun _ _=>eq_refl)_ Run Time).
- intros x y Keep Seen a[In|Ha].
+ exact(eq_trans(Keep a(or_intror(or_introl In)))(Seen a(or_introl In))).
+ exact(eq_trans(Keep a(or_intror(or_intror(header_slot_kept x s tx a Fit(fun b B=>Seen b(or_introl B))Ha))))(Seen a(or_intror Ha))).
- intros en last v Here(TablesEn & _)WTime Witness Seen a[In|Ha].
+ rewrite <-(Seen a(or_introl In));exact(witness_keeps_tx input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a In).
+ rewrite <-(Seen a(or_intror Ha));exact(witness_keeps_headers input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a(header_slot_kept en s tx a Fit(fun b B=>Seen b(or_introl B))Ha)).
Qed.
End Qz16aa.

Module Qz16ab.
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

Import Qz13ad Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz16a3 Qz1099 Qz8c7 Qzcc9 Qzcee Qzd14.
Import Qz16aa Qz1695 Qz670 Qz54.
(* P5 head seed: composable keeps of the tx record plus the journal-target headers named at the start. *)
Definition txh_keep {F}(x y:state 64 F)(tx:word 64):=
forall a,contained_word tx 72 a \/ journal_header x tx a ->memory y a=memory x a.
Lemma txh_trans {F}(x y z:state 64 F)tx:
w2n tx+72<dimword 64 ->txh_keep x y tx ->txh_keep y z tx ->txh_keep x z tx.
Proof.
intros Fit K1 K2 a H;rewrite K2;[apply K1;exact H|].
destruct H as[In|Ha];[left;exact In|right;exact(header_slot_kept y x tx a Fit(fun b B=>K1 b(or_introl B))Ha)].
Qed.
Lemma txh_frame {F}(x y:state 64 F)tx:state_frame y=state_frame x ->txh_keep x y tx.
Proof. intros E a _;change(memory(state_frame y)a=memory x a);now rewrite E. Qed.
Lemma txh_mem {F}(x y:state 64 F)tx:memory y=memory x ->txh_keep x y tx.
Proof. intros E a _;now rewrite E. Qed.
Lemma txh_refl {F}(x:state 64 F)tx:txh_keep x x tx.
Proof. intros a _;reflexivity. Qed.
End Qz16ab.

Module Qz16ac.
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
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15c5 Qz1321.
Import Qze98.
Definition catalog_warm_rows {F}(s:state 64 F)hp parts records zones msg:=
catalog_protected_region parts records zones msg 176 /\
exists warm,List.Forall2(represents_block_row s msg)message_access_rows warm /\
forall r,List.In r warm ->reusable_instance_ready s hp r /\catalog_separates_table parts records zones r.

Lemma catalog_bound_warm_rows {F}(s:state 64 F)hp parts records zones msg:
catalog_warm_rows s hp parts records zones msg ->
forall warm,List.Forall2(represents_block_row s msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->
forall r,List.In r warm ->catalog_separates_table parts records zones r.
Proof.
intros(_ & ws & W & Group) warm B Ready r I.
assert(ws=warm)by(exact(reusable_bound_rows_agree s hp hp msg _ _ _ W B (fun r J=>proj1(Group r J)) Ready));subst warm;exact(proj2(Group r I)).
Qed.
Theorem catalog_warm_rows_after_growth {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:
catalog_directory s hp dir parts records zones ->directory_growth hp parts records zones more rs zs ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->catalog_warm_rows s hp parts records zones msg ->
(forall b len a,catalog_protected_region parts records zones b len ->contained_word b len a ->memory t a=memory s a) ->
catalog_warm_rows t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte (Msg & warm & Bind & Items) Keep.
assert(Below:forall b len,catalog_protected_region parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len ((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known);lia. }
assert(Protect:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more rs zs b len).
{ intros b len R;exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ R (Below b len R) Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep msg 176 a Msg))|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base & W & Wide & Live) & Sep);split.
+ split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte (fun b len a Seg=>Keep b len a(Sep b len Seg))).
+ intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qz16ac.

Module Qz16ad.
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
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15c5 Qz1321.
Theorem catalog_words_keep_runtime_tables {F}(s t:state 64 F)bs tx msg fence first hp stop owns reg
parts records zones old fresh:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->reusable_instance_group s hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
catalog_protected_region parts records zones bs 80 ->catalog_protected_region parts records zones tx 72 ->
catalog_protected_region parts records zones msg 176 ->
(forall warm,List.Forall2(represents_block_row s msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->
forall r,List.In r warm ->catalog_separates_table parts records zones r) ->
(forall b len a,catalog_protected_region parts records zones b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Tables H Top Al Grow BG TG Dom Byte B T Group Sep Bs Tx Msg Heat Keep.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os & fs & ws & Block & Tr & W & Gr & Recover).
assert(Part:forall r,List.In r(os++fs) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(Eb:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;apply(Recover t stop Top Al Grow BG TG Dom Byte).
intros a [C|[C|[C|(r & b & len & I & Seg & C)]]];[exact(Keep _ _ a Bs C)|exact(Keep _ _ a Tx C)|exact(Keep _ _ a Msg C)|].
apply(Keep b len a);[|exact C];apply in_app_or in I as[A|Hot];[exact(Sep r A b len Seg)|].
exact(Heat ws W (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r Hot b len Seg).
Qed.
End Qz16ad.

Module Qz16ae.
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
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz10e3 Qz1180.
Import Qz16ad Qz114d Qzd5d Qzd65 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qzccc Qzd64 Qz6ad Qzad2.
Theorem account_vector_runtime_tables {F}(start en b u z:state 64 F)bs tx msg fence first hp dir parts records zones owns reg old fresh
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->runtime_tables_owning u bs tx msg fence first owns ->
catalog_directory u hp dir parts records zones ->sourceBase<=w2n hp ->
List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row u tx)tx_rows fresh ->reusable_instance_group u hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
catalog_protected_region parts records zones bs 80 ->catalog_protected_region parts records zones tx 72 ->
catalog_protected_region parts records zones msg 176 ->
(forall warm,List.Forall2(represents_block_row u msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready u hp r) ->
forall r,List.In r warm ->catalog_separates_table parts records zones r) ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\
forall a,query_words key 20 a ->exists base len,parts base len /\contained_word base len a) ->
runtime_tables_owning z bs tx msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Tables Dir Low B T G Sep Bs Tx Msg Heat Operand.
pose proof (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build At)) as Here.
pose proof(path_code _ _ (proj1 M) _ _ Here)as Code.
assert(Safe:writes_other_heap cmd=true /\keeps_key(strlit "bs")after_init_name cmd=true /\keeps_key(strlit "ts")preserves_transaction_pointer cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;repeat split;reflexivity. }
destruct Safe as(Pure & Block & Tr).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & TxEnd & Fence & After & Top & _).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) Operand)
as(stop & more & rs & zs & Grow & Step & End & Keep).
assert(Range:heap_in_range u).
{ exists hp;split;[exact Ptr|exact(conj Low(conj Max Al))]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(cmd,u)
Here Pure _ _ Run Logic.I (N.le_0_l _) Range)as(h & P & _ & _ & Align).
pose proof(proj1 End)as Final;unfold heap_ptr_at in Final;rewrite Final in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(catalog_words_keep_runtime_tables u z bs tx msg fence first hp stop owns reg parts records zones old fresh
Tables Ptr Final Align Grow (run_keeps_key _ _ (proj1 block_pointer_after_init)(cmd,u) Code Block _ _ Run)
(run_keeps_key _ _ (proj1 message_transaction_pointer)(cmd,u) Code Tr _ _ Run) Dom Byte B T G Sep Bs Tx Msg Heat Keep).
Qed.
End Qz16ae.

Module Qz16af.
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
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
runtime_tables_owning s bs tx msg fence first owns /\packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s hp parts records zones msg).
Lemma scan_catalog_key_operand {F}(u:state 64 F)tx hp old fresh reg parts records zones:
List.Forall2(represents_block_row u tx)tx_rows fresh ->reusable_instance_group u hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
(forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\
reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)) ->
forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\
forall a,query_words key 20 a ->exists base len,parts base len /\contained_word base len a.
Proof.
intros Rows Group Sep Index. intros key K;destruct(Index key K)as(r & h0 & (Fit & Words) & R & Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell u tx 16=Word(table_address q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(reusable_address_unique u h0 hp r q R (proj1(proj1 Group q Iq)));congruence).
subst q;split;[exact Fit|intros a W;destruct(Words a W)as(p & l & Piece & C)].
destruct(proj1(Sep r Iq p l Piece))as(q & cap & Known & Lower & Upper);exists q,cap;split;[exact Known|unfold contained_word in *;lia].
Qed.
Theorem account_vector_scan_tables {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\
reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)) ->
registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Low (Tables & Cat) Index.
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
pose (Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>
scan_catalog_key_operand u tx hp old fresh reg parts records zones Rows Group Sep Index).
split.
- destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Packet & Heat) & IX).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Regions as(Bs & Tr & _).
eapply account_vector_runtime_tables;[exact M|exact Base|exact Root|exact Target|exact Look|exact Build|exact At|exact Run|exact Tables|exact Dir|lia|exact B|exact T|exact G|exact Sep|exact Bs|exact Tr|exact(proj1 Heat)|exact(catalog_bound_warm_rows _ _ _ _ _ _ Heat)|exact(Operand _ _ _ _ _ _ _ T G Sep)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
eapply transport_growing_packet_catalog;[exact Cat|exact Dom|exact Byte|exact(run_keeps_key _ _ vector_index_closed (cmd,u) Code Key _ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep (Packet & Heat).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))
as(top & more & rs & zs & Grow & Step & End & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+ exact(proj1(registered_packet_after_growth u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+ exact(catalog_warm_rows_after_growth u z h top dir parts records zones more rs zs msg Dir Step (proj1 Grow) Dom Byte Heat Keep).
Qed.
Theorem scan_keeps_registered_tables {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build Scan At Run Low Cat Rx Capture Retained.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
refine(account_vector_scan_tables start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build Here Run Low Cat _).
intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns (proj1 Cat) Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
Qed.



Theorem registered_scan_packet_view {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
runtime_tables_owning s bs tx msg fence first owns /\runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|apply registered_runtime_catalog_apart];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End Qz16af.

Module Qz16b0.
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
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Theorem registered_scan_scratch_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(p=buf /\len=64 \/p=block_key_address bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX) Choice Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_ [-> _]]];lia).
assert(WordFrame:forall b n a,segment_apart b n p len ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al (conj(N.le_refl _)Max) ltac:(now rewrite G) ltac:(now rewrite G) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:catalog_protected_region parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones p len C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia.
- right;pose proof(instance_span s hp index b k Ready S);lia. }
assert(HeatT:catalog_warm_rows t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live (N.le_refl _) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End Qz16b0.

Module Qz16b1.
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
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qz16b0 Qz16a Qz15b8 Qzdef Qzdf7 Qz6ad Qz15b7.
Definition transaction_row_observation {F}(s t:state 64 F)tx (row:record_table):=
gas_cell t tx(record_offset row)=gas_cell s tx(record_offset row) /\forall tab,gas_cell s tx(record_offset row)=Word tab ->
forall off,List.In off [0;8;32;40;48;80] ->gas_cell t tab off=gas_cell s tab off.

Lemma transaction_row_same_frame {F}(s t:state 64 F)tx spec:state_frame t=state_frame s ->transaction_row_observation s t tx spec.
Proof. intros E;split;[exact(f_equal(fun z=>gas_cell z tx(record_offset spec))E)|intros tab _ i _;exact(f_equal(fun z=>gas_cell z tab i)E)]. Qed.
Lemma transaction_row_trans {F}(s u t:state 64 F)tx spec:
transaction_row_observation s u tx spec ->transaction_row_observation u t tx spec ->transaction_row_observation s t tx spec.
Proof. intros (A & B)(C & D);split;[exact(eq_trans C A)|intros tab T i I;exact(eq_trans(D tab(eq_trans A T)i I)(B tab T i I))]. Qed.
Lemma tx_row_offset_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. unfold tx_rows;intros I;repeat destruct I as[<-|I];cbn;try lia;contradiction. Qed.
Lemma transaction_row_scratch_frame {F}(s t:state 64 F)bs tx msg fence first owns p len spec:
List.In spec tx_rows ->
runtime_tables_owning s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
transaction_row_observation s t tx spec.
Proof.
intros Ms;pose proof(tx_row_offset_fit spec Ms)as Fit;intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & _ & Rows & _ & Group & _) Own Size Low Write.
split;[unfold gas_cell;apply Write;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I.
destruct(row_binding_member s tx _ _ spec Rows Ms)as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold gas_cell;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End Qz16b1.

Module Qz16b2.
Import Base.
Import words.
Import panSem.
Import Qz6a5 Qzc08 Qzd60 Qz184 Qzd64 Qz670 Qzc06 Qz4a Qzd4 Qz159 Qz16b1 Qz8c5 Qz54 Qze1.
Open Scope N_scope.

Definition peer_header_view {F}(ref s:state 64 F) tx spec p:=
gas_cell s tx(record_offset spec)=Word p /\
forall a,contained_word p 88 a ->memory s a=memory ref a.

Lemma peer_header_view_frame {F}(ref s t:state 64 F)tx spec p:
state_frame t=state_frame s ->peer_header_view ref s tx spec p ->peer_header_view ref t tx spec p.
Proof.
intros Same;change(peer_header_view ref (state_frame s) tx spec p ->peer_header_view ref (state_frame t) tx spec p);now rewrite Same.
Qed.

Lemma peer_header_view_kept {F}(ref s t:state 64 F)tx spec p:
List.In spec tx_rows ->w2n tx+72<=dimword 64 ->
(forall a,contained_word tx 72 a \/contained_word p 88 a ->memory t a=memory s a) ->
peer_header_view ref s tx spec p ->peer_header_view ref t tx spec p.
Proof.
intros Mem Bound Keep (Slot & Seen);split.
- unfold gas_cell in *;rewrite Keep;[exact Slot|left;unfold contained_word].
pose proof(tx_row_offset_fit _ Mem);rewrite frame_slot_offset by lia;lia.
- intros a C;rewrite(Keep a (or_intror C));exact(Seen a C).
Qed.

Lemma active_peer_header_bounds {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp spec p:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word p ->
w2n tx+72<=w2n hp /\w2n p+88<=w2n hp.
Proof.
intros(h & os & fs & Ptr & _ & _ & _ & TxFit & _ & _ & Bl & Tr & _ & Gr & _) H Mem Slot.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split;[exact TxFit|].
destruct(row_binding_member s tx _ _ spec Tr Mem)as(xs & q & ys & Eq & (_ & Q) & _).
rewrite Slot in Q;injection Q as ->.
assert(Member:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Gr q Member))as(L & _ & Wide & Live).
exact(proj2(proj2(table_contents_segments s hp _ _ _ _ Live L Wide (table_address q)88 (or_introl(conj eq_refl eq_refl))))).
Qed.
End Qz16b2.

Module Qz16b3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz158 Qze48 Qzd52 Qzd4 Qz184 Qz6a5 Qz8c5 Qzd64 Qz16b2 Qz4a Qz159.
Import ListNotations.
Open Scope N_scope.

Definition empty_rollback_fields {F}(s:state 64 F)tx log address:=
w2n tx+72<=w2n address /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell s tx 32=Word address /\leaf_table_slot s address 24(n2w 0) /\
forall off,List.In off [16;24;48;64] ->exists p,gas_cell s tx off=Word p /\root_known_empty s p.

Theorem empty_rollback_fields_older_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp address:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
empty_rollback_fields s tx log address ->empty_rollback_fields t tx log address.
Proof.
intros Group Heap Dom Keep Keys (Addr & Before & Zero & Journal & Cap & Slot & Num & Owners).
set(outer:=Build_record_table 32 20 24 8).
assert(Outer:List.In outer tx_rows)by(apply(List.nth_error_In _ 3%nat);reflexivity).
destruct(active_peer_header_bounds s bs pl rows n bo arr tx log builder hp outer address Group Heap Outer Slot)as(Tx & Out).
assert(Cell:forall b off,w2n b+off+8<=w2n hp ->gas_cell t b off=gas_cell s b off).
{ intros b off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Addr(conj Before(conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
- rewrite Keys by(cbn;tauto);exact Zero.
- rewrite Keys by(cbn;tauto);exact Journal.
- rewrite Keys by(cbn;tauto);exact Cap.
- rewrite Cell by lia;exact Slot.
- split;[rewrite Dom;exact(proj1 Num)|rewrite Cell by lia;exact(proj2 Num)].
- intros off Member;destruct(Owners off Member)as(p & P & Root).
assert(Binding:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct Member as[<-|[<-|[<-|[<-|[]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 24 52 56 32)|
exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;cbn;tauto. }
destruct Binding as(spec & InR & E).
assert(Head:w2n p+88<=w2n hp).
{ apply(proj2(active_peer_header_bounds s bs pl rows n bo arr tx log builder hp spec p Group Heap InR ltac:(now rewrite E))). }
assert(Fit:off+8<=72)by(destruct Member as[<-|[<-|[<-|[<-|[]]]]];lia).
exists p;split;[rewrite Cell by lia;exact P|unfold root_known_empty in *;rewrite Cell by lia;exact Root].
Qed.
End Qz16b3.

Module Qz16b4.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167b Qz167d Qz1674 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd Qz1321 Qze99.
Local Opaque guest_table guestAst evaluate.
(* The memory footprint of rollback_live: four fixed regions and the segments of every ready table instance. *)
Definition live_footprint {F}(s:state 64 F)(bs tx msg log a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a \/
exists hp r b len,heap_ptr_at s hp /\reusable_instance_ready s hp r /\instance_segments r b len /\contained_word b len a.
Section Foot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,live_footprint s bs tx msg log a ->memory t a=memory s a.










(* rollback_live survives any step that keeps its footprint, the journal and table globals, and only grows the heap. *)


End Foot.
End Qz16b4.

Module Qz16b5.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz16b4 Qz167b Qz167d Qz1674 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd Qz1321 Qze99.
Local Opaque guest_table guestAst evaluate.
(* The rows rollback_live relies on: runtime group rows (with the inner rows), owner-slot tables, and directory rows. *)
Definition live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first kbuf:word 64)(r:table_instance):=
(exists hp old fresh warm L,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
inner_extended s bs pl rows n bo arr tx log builder msg fence first L /\List.In r(L++(old++fresh)++warm)) \/
(exists hp off,heap_ptr_at s hp /\List.In off[16;48;64] /\gas_cell s tx off=Word(table_address r) /\truncate_row s hp r) \/
(exists hp outer rws,transaction_storage_directory s tx hp log kbuf outer rws /\(r=outer \/List.In r rws)).
(* The witness footprint of rollback_live: four fixed regions and the segments of its rows. *)
Definition wit_footprint {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first kbuf a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a \/
exists r b len,live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r /\instance_segments r b len /\contained_word b len a.
Section WFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a.
Lemma row_keep r b len a:live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem wfootprint_tables L:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq & old & fresh & warm & Lay) Ext.
pose proof Lay as(Hq & _).
pose proof(heap_fold s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r & b & len & I & Sg & C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(row_keep r b len a);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(row_keep r b len x);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.






(* rollback_live survives any step that keeps its footprint, the journal and table globals, and only grows the heap. *)


End WFoot.
End Qz16b5.

Module Qz16b6.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz16b5 Qz16b4 Qz167b Qz167d Qz1674 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd Qz1321 Qze99.
Local Opaque guest_table guestAst evaluate.
(* Owner-slot and directory rows (the rows outside the runtime group that rollback_live relies on). *)
Definition other_row {F}(s:state 64 F)(tx log kbuf:word 64)(r:table_instance):=
(exists hp off,heap_ptr_at s hp /\List.In off[16;48;64] /\gas_cell s tx off=Word(table_address r) /\truncate_row s hp r) \/
(exists hp outer rws,transaction_storage_directory s tx hp log kbuf outer rws /\(r=outer \/List.In r rws)).
Section AFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a ->memory t a=memory s a.
Hypothesis KeepRow:forall r b len a,other_row s tx log kbuf r ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.








(* rollback_live survives any step that keeps its footprint, the journal and table globals, and only grows the heap. *)




End AFoot.
End Qz16b6.

Module Qz16b7.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz16b5 Qz16b4 Qz167b Qz167d Qz1674 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd Qz1321 Qze99.
Import Qz16b6.
Local Opaque guest_table guestAst evaluate.
(* rollback_live_assemble2 with the row frame narrowed to the owner-slot rows and the rows of a directory witness
   registry-equivalent to the given prior (instead of every other_row). *)
Section AFoot3.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,registered_storage_table rws ptr <->registered_storage_table prior ptr) ->
table_address outer=address ->transaction_storage_directory s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.






(* rollback_live survives any step that keeps its footprint, the journal and table globals, and only grows the heap. *)


End AFoot3.
End Qz16b7.

Module Qz16b8.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1671 Qz1672.
Import Qz1673 Qz1570 Qz1666 Qz66e.
Import Qz1674.
Local Opaque guest_table guestAst evaluate.
(* The relocation facts of an htab_set into a ready row r with a resident query: the row (or its relocated instance) at the
   new heap pointer keeps address, width and stride, and stays apart from every region below the old heap pointer that r was apart from. *)
Theorem owner_reloc {F}(s t:state 64 F) r hp key value ret:
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row t stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(resident_query_truncate_result s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))));
[exact(widen_truncate_row t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));
intros X AX BX;exact(apart_relocated t X r hp stop ns ord AX BX Grown).
Qed.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
(* jset with an arbitrary memory/globals-closed fact Q produced by its inner set step and carried to the jset exit. *)
Theorem jset_hist_gen {F}(Q:state 64 F->Prop)(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(exists top z fin,evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\
(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n nj)hp outer ->retained_journal_keys z log(w2n nj+1)top outer) /\
journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\
code z=guest_table /\has_word z(strlit "t")tab /\has_word z(strlit "key")key /\has_word z(strlit "value")value) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After(top & z & fin & Ev & Frame & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & Cz & Tz & Kz & Vz) QEq SetStep.
pose proof Rs as(hq & _ & _ & _ & Hq & Al & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ refine(runtime_tables_across_journal s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold publish_journal in Ev.
destruct(returning_sequence(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1 & A1 & Rest).
destruct(assign_jn z z1 nj Nz A1)as(Fz1 & Lz1 & Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m & Em & Er).
destruct(ordinary_call_exit _ _ z1 m None Em Logic.I)as(vs & p & ls & rt & v & u & Args & Lk & Run2 & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold has_word in Tz,Kz,Vz;rewrite Tz,Kz,Vz in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite Cz1,Cz,hset_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "t",One);(strlit "key",One);(strlit "value",One)],[ValWord tab;ValWord key;ValWord value]))(dec_clock z1))in *.
assert(FrEn:state_frame en=state_frame(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+journal_bytes<=w2n tx)by exact After.
assert(OHen:owner_hist en tx log).
{ refine(owner_hist_at_entry s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(state_frame en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:has_word en(strlit "t")tab)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:has_word en(strlit "key")key)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Vn:has_word en(strlit "value")value)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(set_keeps_jn en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:journal_older_frame s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,heap_ptr_at en top0 /\aligned 3 top0 /\w2n hp<=w2n top0<=w2n heap_limit).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(state_frame en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(SetStep en u v OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Vn Run2 Cu)as Qu.
destruct(ret_const _ _ _ _ Er)as(Mu & Gu & Du & Bu & _).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem jset_hist_actual_gen {F}(Q:state 64 F->Prop) root(start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:
mapped start ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->heap_ptr_at s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K V At Run Before After QEq SetStep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(jset_records_with_arguments root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as(top & z & fin & Site & Ev & Frame & _ & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & PA).
apply(jset_hist_gen Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret Rs OH Ms Hs Cn Fit Before After);[|exact QEq|exact SetStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold has_word in *;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)),(PA(strlit "value")ltac:(cbn;tauto)).
exact(conj T(conj K V)).
Qed.
End Qz16b8.

Module Qz16b9.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz166a Qz156b Qze97.
Local Opaque guest_table guestAst evaluate.
(* Replacing one group member keeps both the runtime tables and the inner extension. *)
Theorem rt_member_replace {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->table_address q<>table_address m) ->
List.In r items ->
heap_ptr_at fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,instance_segments r c k ->segment_apart b len c k) ->
contained_word b len x ->memory fin x=memory en x) ->
table_address r'=table_address r ->table_bytes r'=table_bytes r ->table_stride r'=table_stride r ->reusable_instance_ready fin stop r' ->
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Uq:forall q,List.In q items ->table_address q=table_address r ->q=r).
{ intros q I E;exact(reusable_address_unique en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(table_address q=table_address r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\table_address q<>table_address r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I & Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,instance_segments q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:reusable_instance_group fin stop owns others).
{ apply(runtime_group_data_frame en fin hp stop owns others(group_sub en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1 & L2 & L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:reusable_instance_group fin stop owns(r'::others)).
{ apply(group_cons fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(instance_segments q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len /\contained_word b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold contained_word in *;lia]. }
destruct Ow as(b & len & O & Cell);destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(represents_block_row fin bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(represents_block_row fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(represents_block_row fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=rep_inst r r').
assert(UqO:forall q,List.In q old ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q & <- & Iq).
unfold rp,rep_inst;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,rep_inst;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(layout_rebuild2 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(map_rep_rep fin bs r r' _ old Bo UqO Ea Eb Es)(map_rep_rep fin tx r r' _ fresh To UqF Ea Eb Es)(map_rep_rep fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>table_address(rp x))table_address(fun q=>rep_addr r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tl' & Wl' & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->reusable_instance_ready fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(rows_unique fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(rows_unique fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(rows_unique fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0 & <- & Im0).
unfold rp;rewrite(rep_addr r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
Import Qz167d Qz16b6 Qz16b5 Qz670 Qzc08 Qz159 Qz1321 Qze99 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.
(* rollback_live across a step that replaces one runtime group row r by r' (same address, width and stride), keeping every
   word below the heap pointer apart from r, given that the owner-slot and directory rows are apart from r. *)







(* Explicit-witness form: only the group rows of the given inner list L (and the owned regions) must be kept. *)



(* Variant keeping only the bs/tx/msg records among the owned regions (the journal may change). *)
Theorem rt_member_replace3 {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->table_address q<>table_address m) ->
List.In r items ->
heap_ptr_at fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\table_address q<>table_address r /\instance_segments q b len) ->
contained_word b len x ->memory fin x=memory en x) ->
table_address r'=table_address r ->table_bytes r'=table_bytes r ->table_stride r'=table_stride r ->reusable_instance_ready fin stop r' ->
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Uq:forall q,List.In q items ->table_address q=table_address r ->q=r).
{ intros q I E;exact(reusable_address_unique en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(table_address q=table_address r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\table_address q<>table_address r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I & Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,instance_segments q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:reusable_instance_group fin stop owns others).
{ apply(runtime_group_data_frame en fin hp stop owns others(group_sub en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I'(conj Nq Seg))))))Cell). }
assert(Gnew:reusable_instance_group fin stop owns(r'::others)).
{ apply(group_cons fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(instance_segments q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word in *;lia. }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(represents_block_row fin bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(represents_block_row fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(represents_block_row fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=rep_inst r r').
assert(UqO:forall q,List.In q old ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q & <- & Iq).
unfold rp,rep_inst;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,rep_inst;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(layout_rebuild2 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(map_rep_rep fin bs r r' _ old Bo UqO Ea Eb Es)(map_rep_rep fin tx r r' _ fresh To UqF Ea Eb Es)(map_rep_rep fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>table_address(rp x))table_address(fun q=>rep_addr r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tl' & Wl' & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->reusable_instance_ready fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(rows_unique fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(rows_unique fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(rows_unique fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0 & <- & Im0).
unfold rp;rewrite(rep_addr r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End Qz16b9.

Module Qz16ba.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Lemma all_known_targets_before_heap {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
forall tab key,known_journal_table s tx(table_address outer)rows tab key ->w2n tab+88<=w2n hp.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)
(_ & _ & _ & _ & H & _ & _ & _ & (R & _ & Inner & _) & _)tab key Cases;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Cases as[(off & I & Slot)|[->|(src & I & <- & _)]].
- assert(Entry:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;[cbn;tauto|reflexivity|cbn;tauto|reflexivity|cbn;tauto|reflexivity]. }
destruct Entry as(spec & Isp & <-);destruct(catalog_member_address s tx _ _ spec tab Tr Isp Slot)as(r & Ir & <-).
assert(Member:List.In r((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1(proj1 Group r Member))as(Base & Width & Wide & Contents).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide _ _ (or_introl(conj eq_refl eq_refl))))).
- exact(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
- exact(row_segments_below s hp src _ _ (proj1(Inner src I))(or_introl(conj eq_refl eq_refl))).
Qed.
End Qz16ba.

Module Qz16bb.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qzdca Qz1533 Qzdcb.
Import Qz1534 Qzc08 Qz1466 Qzc09 Qzc0c.

Import Qz31f Qz31e Qz327.

Import Qz1ba Qz626 ProtectedGlobal Qz17c Qz456 Qz32a Qz318.




Definition count_increment:prog 64:=Assign Global journal_key(Op asm.Add[Var Global journal_key;Const(n2w 1)]).
End Qz16bb.

Module Qz16bc.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qzdca Qz1533 Qzdcb.
Import Qz1534 Qzc08 Qz1466 Qzc09 Qzc0c.

Import Qz31f Qz31e Qz327.

Import Qz1ba Qz626 ProtectedGlobal Qz17c Qz456 Qz32a Qz318.

Import Qz625 Qz16bb.
Definition cap_key:=strlit "journal_cap".
End Qz16bc.

Module Qz16bd.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qzdca Qzdcb.
Import Qz1534 Qzc08 Qz1466 Qzc09 Qzc0c.

Import Qz31f Qz31e Qz327.

Import Qz1ba Qz626 ProtectedGlobal Qz17c Qz456 Qz32a Qz318.

Import Qz625 Qz16bb.
Import Qz16bc Qzdd2 Qz1547 Qz1533 Qzdcd Qzbfc Qz49 Qz4f5 Qz154d Qz1544 Qz55 Qz2ac.
Definition cap_value(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\(w=n2w 0 \/w=n2w journal_capacity).




Definition journal_append_ready {F}(s:state 64 F):=
FLOOKUP(globals s)cap_key=Some(ValWord(n2w journal_capacity)) /\exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<journal_capacity.
Lemma tested_append_ready {F}(s u:state 64 F)(deleting:bool):code s=guest_table ->cap_value(globals s) ->
evaluate((if deleting then delete_guard else Qzdcb.journal_guard),s)=(None,u) ->journal_append_ready s.
Proof.
intros C(cap & Cap & Values)Run;assert(Live:exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<w2n cap).
{ destruct deleting;[exact(proj2(deletion_guard_has_room s u cap C Cap Run))|exact(proj2(guard_has_room s u cap C Cap Run))]. }
destruct Live as(n & N & Lt);destruct Values as[->| ->];[change(w2n n<0)in Lt;lia|].
split;[exact Cap|exists n;exact(conj N Lt)].
Qed.
Lemma returning_set_append_ready {F}(s t:state 64 F)rv: mapped s ->cap_value(globals s) ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return rv),t) ->journal_append_ready s.
Proof.
intros M Cap Run;pose proof(reached_root (function_body guestFn_jset)s)as At;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence Qzdcb.journal_guard journal_after_guard b last rv eq_refl Body)as(u & Guard & Tail).

assert(G:globals b=globals s)by(exact Gl).
unfold journal_append_ready;rewrite <-G;exact(tested_append_ready b u false(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.

Lemma returning_delete_append_ready {F}(s t:state 64 F)rv: mapped s ->cap_value(globals s) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return rv),t) ->memory_globals t=memory_globals s \/journal_append_ready s.
Proof.
intros M Cap Run;pose proof(reached_root (function_body guestFn_jdel)s)as At;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).

destruct(early_delete_exit_state _ _ b last rv Next Body)as[Same|(Visit & Work)].
- left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Same;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity.
- right;destruct(returning_sequence delete_guard delete_after_guard b last rv eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold journal_append_ready;rewrite <-G;exact(tested_append_ready b u true(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
End Qz16bd.

Module Qz16be.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qz1468 Qz145e Qz6a3 Qz17c.
Lemma constructor_count_checked:
forallb(entry_ok (strlit "journal_n") field_constructors)(functions guestAst) &&
keeps_key (strlit "journal_n") field_constructors (named_inner_constructor(strlit "inner"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reached_named_jset_run {F}(s t:state 64 F)r value key target query val:
mapped s ->has_word s target(table_address r) ->has_word s query key ->has_word s val value ->
evaluate(named_jset target query val,s)=(None,t) ->
exists en fin rv,reached (named_jset target query val)s(function_body guestFn_jset)en /\state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word en(strlit "t")(table_address r) /\has_word en(strlit "key")key /\has_word en(strlit "value") value /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(returning_local_call s t None _ _ Run)as(body & ls & rt & rv & fin & Entry & Body & Frame & _).
pose proof Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;split;[eapply reached_child;[constructor|eapply called_run;exact Entry]|];exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End Qz16be.

Module Qz16bf.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Theorem publish_new_storage_row_keys {F}(s en fin:state 64 F)bs tx hp log buf outer rows msg fence first owns n fresh alloc next ret:
runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->table_address fresh=hp ->
(forall i,w2n i<w2n n ->forall off,off=0 \/off=8 \/off=24 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off) ->
mapped en ->heap_ptr_at en alloc ->w2n alloc<=w2n heap_limit ->w2n log+journal_bytes<=w2n alloc ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) ->has_word en(strlit "t")(table_address outer) ->
88<=w2n log ->ordered_journal_updates(function_body guestFn_jset)en log ->
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return ret),fin) ->
retained_journal_keys fin log(w2n n+1)next fresh.
Proof.
intros Group Dir Hist Id Keep M H Fit Bound J Cap Count T Low Updates Run.
set(A:=fun (tab key:word 64)=>tab<>hp).
assert(Good:A(table_address outer)alloc).
{ pose proof(all_known_targets_before_heap s bs tx hp log buf outer rows msg fence first owns Group Dir (table_address outer) alloc (or_intror(or_introl eq_refl))).
unfold A;intro E;rewrite E in *;lia. }
assert(Past:journal_targets en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key & Saved & Allowed).
exists a,k,v;split;[rewrite Keep by tauto;exact Tab|];split;[rewrite Keep by tauto;exact Key|];split;[rewrite Keep by tauto;exact Saved|].
pose proof(all_known_targets_before_heap s bs tx hp log buf outer rows msg fence first owns Group Dir a k Allowed).
unfold A;intro E;subst a;lia. }
destruct(returning_jset_journal_catalog en fin alloc log n (table_address outer) ret A M H Fit Bound J Cap Count T Good Past Low Updates Run)as(top & z & Site & Hp & Grow & Al & After).
intros i Lt E;destruct(After i Lt)as(a & k & v & Tab & _ & _ & Distinct);rewrite E in Tab;injection Tab as <-;exact(False_rect _ (Distinct Id)).
Qed.
End Qz16bf.

Module Qz16c0.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz51.
Import Qzdca Qzdcb.
Import Qz1534 Qzc08 Qz1466 Qzc09 Qzc0c.

Import Qz31f Qz31e Qz327.

Import Qz1ba Qz626 ProtectedGlobal Qz17c Qz456 Qz32a Qz318.

Import Qz625 Qz16bb.
Import Qz16bc Qzdd2 Qz1547 Qz1533 Qzdcd Qzbfc Qz49 Qz4f5 Qz154d Qz1544 Qz55 Qz2ac.

Import Qz159 Qz4f Qz16bd Qzc Qz10.




Definition append_tail(deleting:bool):prog 64:=match (if deleting then publish_delete else publish_journal) with Seq _ tail=>tail|_=>Skip end.
Lemma append_count_exact {F}(s t:state 64 F)(deleting:bool)rv n:
code s=guest_table ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate((if deleting then publish_delete else publish_journal),s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w).
Proof.
intros C N E.
assert(Shape:(if deleting then publish_delete else publish_journal)=Seq count_increment(append_tail deleting))by(destruct deleting;reflexivity).
rewrite Shape in E.
destruct(returning_sequence count_increment(append_tail deleting)s t rv eq_refl E)as(u & Inc & Tail).
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite evaluate_eqn in Inc;cbn[count_increment evaluate_body]in Inc;rewrite V in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-|discriminate Inc].
assert(Q:globals_check journal_key(routine_keeps_global journal_key 16)(append_tail deleting)=true)by(destruct deleting;vm_compute;reflexivity).
rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Q (set_global journal_key (ValWord(n+n2w 1)%w)s) t _ C Tail).
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz16c0.

Module Qz16c1.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Theorem storage_miss_journal_publication {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
exists en fin top rv,
mapped en /\reached storage_write_miss s(function_body guestFn_jset)en /\evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\
heap_ptr_at en top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\
has_word en(strlit "t")(table_address outer) /\has_word en(strlit "key")addr /\has_word en(strlit "value")hp /\
ordered_journal_updates(function_body guestFn_jset)en log /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x+8<=w2n hp ->memory en x=memory s x).
Proof.
intros M Dir Count Low T K (Sets & Dels) Run.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
exists en,fin,top,rv;refine(conj Me(conj At(conj Body(conj Exit(conj He(conj Align(conj Grow(conj _ (conj C(conj N(conj Room(conj Target(conj Key(conj Value(conj U _))))))))))))))).
- rewrite Ge,G by(cbn;tauto);exact J.
- change(memaddrs(state_frame en)=memaddrs s /\be(state_frame en)=be s /\forall x,w2n x+8<=w2n hp ->memory(state_frame en)x=memory s x);rewrite Entry;exact(conj Dom(conj Byte Old)).
Qed.
End Qz16c1.

Module Qz16c2.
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
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a.

Import Qzdd2 Qz154b.
Lemma typed_increment_frame {F} root(start s t:state 64 F)hp log n outer x y ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")(table_address outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start journal_after_guard s ->evaluate(journal_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=table_address outer) in *.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(journal_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite <-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma typed_jset_publication {F} root(start s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->reached root start (function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
set(tab:=table_address outer) in *.
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0 & _ & B0 & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem D0 B0 Row)).
destruct(typed_increment_frame root start b last hp log n outer (Word x)(Word y) ret Rb Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz16c2.

Module Qz16c3.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qz49 Qzdca.
Import Qzdcb Qz40.
Import Qzbfc Qz156 Qzfd Qzdd0 Qz159 Qz86 Qz16a Qz9d Qzdcc.

Import Qzdcd Qzdd1 Qzef.
Import Qzdd2 Qz890.
Import alignment.
Import Qzdd3 Qzebc Qz4f Qz16c2 Qz1466 Qzc08 Qz11ab.
Theorem typed_jset_writer_frame {F} root(start s t:state 64 F)hp log outer key val ret:
truncate_row s hp outer ->let tab:=table_address outer in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros Row tab M H Fit Bound J Cap T K V At Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_publication root start s t hp log outer ret Row M H Fit Bound J Cap T At Run)
as(z & last & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,n;fold next;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End Qz16c3.

Module Qz16c4.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a Qz154b.
Import Qz1553 Qz154e Qz1549.
Theorem jset_returns_typed_keys {F} root(start s t:state 64 F)hp log n ret outer:
let tab:=table_address outer in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes outer)))outer.
Proof.
intros tab M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width b hp outer bytes Rb Tb Read).
rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_journal log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qz16c4.

Module Qz16c5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz16c3 Qz16c4 Qz154e Qz1562 Qz154a Qz153e.
Theorem publish_registered_journal_keys {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
retained_journal_keys s log(w2n n)hp outer ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\retained_journal_keys t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_writer_frame _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
split;[change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)));rewrite Frame;exact Own|].
split;[change(indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact Index|].
pose proof(jset_returns_typed_keys _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:retained_inner_layout next outer top r).
{ destruct Form as[(-> & _)|(ns & ord & -> & _)].
- unfold retained_inner_layout;repeat split;intros;auto;lia.
- apply(relocated_inner_layout fin next outer top ns ord (raise_row_bound fin stop top _ Ready(proj1 Order)));lia. }
apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top outer r (N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(retained_inner_key next outer top r k Line)|exact Keys].
Qed.
End Qz16c5.

Module Qz16c6.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz16c5 Qz151f Qz11a9 Qz153e.
Theorem storage_miss_keeps_outer_keys {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(array_capacity(table_arrays_at outer))(table_stride outer)addr(table_bytes outer)) ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
retained_journal_keys s log(w2n n)hp outer ->
forall next row fresh,heap_ptr_at t next ->truncate_row t next row ->table_address row=table_address outer ->table_address fresh=hp ->table_bytes fresh=32 ->
retained_journal_keys t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(storage_miss_journal_publication s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Re:truncate_row en top outer)by(exact(raise_row_bound en hp top outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:retained_journal_keys en log(w2n n)top outer).
{ apply(retained_keys_transport s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(journal_key_region_grow hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)top(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(array_capacity(table_arrays_at outer))(table_stride outer)addr(table_bytes outer)).
{ destruct Query as[Z|Q];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite(Seg(table_address outer)88);[exact Z|left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated & Fit' & Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(publish_registered_journal_keys en fin top log outer fresh rows addr n rv Re H ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) J Cap
(journal_before_linked_row s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V) FW
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia) N Pre Updates Ev)
as(q & target & Ptr & _ & _ & Id2 & Shape & _ & _ & Keys).
assert(E:heap_ptr_at fin next)by(change(heap_ptr_at(state_frame fin)next);rewrite <-Exit;exact Nt).
unfold heap_ptr_at in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
assert(Ident:target=row)by(exact(ready_instance_unique t next next target row(proj1(truncate_row_frame fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(retained_journal_keys(state_frame t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qz16c6.

Module Qz16c7.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Theorem storage_miss_initializes_keys {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
forall fresh next,table_address fresh=hp ->retained_journal_keys t log(w2n n+1)next fresh.
Proof.
intros M Group Dir Hist Count Low T K (Sets & Dels) Run fresh next Id.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
change(retained_journal_keys(state_frame t) log(w2n n+1)next fresh);rewrite Exit.
apply(publish_new_storage_row_keys s en fin bs tx hp log buf outer rows msg fence first owns n fresh top next rv Group Dir Hist Id).
- intros i Lt off Off;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(destruct Off as[->|[->| ->]];pose proof(w2n_lt hp);lia);destruct Off as[->|[->| ->]];lia.
- exact Me.
- change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr.
- lia.
- lia.
- rewrite Ge,G by(cbn;tauto);exact J.
- exact C.
- exact N.
- exact Target.
- exact Low.
- exact U.
- exact Body.
Qed.
End Qz16c7.

Module Qz16c8.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c7.
Theorem storage_miss_extends_inner_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
inner_key_history s tx log(w2n n)hp rows ->forall fresh next,table_address fresh=hp ->w2n hp<=w2n next ->inner_key_history t tx log(w2n n+1)next(fresh::rows).
Proof.
intros M Group Dir Hist Count Low T K Updates Run Prev fresh next Id GrowTo r [<-|I].
- split.
+ destruct Group as(h & _ & _ & _ & P & _ & _ & _ & Tx & Fence & Msg & Bound & _);pose proof Dir as(_ & _ & _ & _ & Hp & _);unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-;rewrite Id;lia.
+ exact(storage_miss_initializes_keys s t bs tx hp log buf outer rows msg fence first owns n addr M Group Dir Hist Count Low T K Updates Run fresh next Id).
- destruct(Prev r I)as(Order & Keys);split;[exact Order|];destruct Updates as(Sets & Dels).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Inner & _) & _).
destruct(Inner r I)as(_ & _ & _ & Apart).
assert(Dist:table_address outer<>table_address r).
{ intro E;destruct(Apart _ _ _ _ (or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as[L|L];rewrite E in L;lia. }
set(A:=fun (tab k:word 64)=>tab=table_address r ->journal_key_region next r k).
assert(Past:journal_targets en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key' & Saved & Allowed).
assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _) by lia;refine(conj Tab(conj Key'(conj Saved _))).
intro E;rewrite E in Tab;destruct(Keys i Lt Tab)as(kk & Eq & Region);rewrite Key' in Eq;injection Eq as <-.
destruct Region as(z & B & C' & W & Z & Protect);exists z;refine(conj B(conj C'(conj W(conj _ Protect))));lia. }
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
destruct(returning_jset_journal_catalog en fin top log n(table_address outer)rv A Me He ltac:(lia)ltac:(lia)
ltac:(rewrite Ge,G by(cbn;tauto);exact J) C N Target ltac:(intro E;contradiction)Past Low U Body)as(_ & _ & _ & _ & _ & _ & After).
change(retained_journal_keys(state_frame t)log(w2n n+1)next r);rewrite Exit;intros i Lt Target'.
destruct(After i Lt)as(a & k & v & Tab & Key' & _ & Region).
change(gas_cell fin(journal_slot log i)0=Word(table_address r))in Target';rewrite Target' in Tab;injection Tab as <-;exists k;exact(conj Key'(Region eq_refl)).
Qed.
End Qz16c8.

Module Qz16c9.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Theorem storage_miss_catalog_and_count {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows).
Proof.
intros M Group Dir Hist Count Low T K (Sets & Dels) Run.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Ge,G by(cbn;tauto);exact J).
split.
- destruct(jset_before_publication_frame _ _ en fin top log (table_address outer) rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C Target (reached_root _ _) Body)
as(z & last & next & len & R & E & Fr & _ & _ & _ & _ & _ & Names & _).
change(FLOOKUP(globals(state_frame t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(state_frame fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(append_count_exact z last false rv n(path_code _ _ (proj1 Me) _ _ R));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|].
assert(Past:journal_targets en log(w2n n)(known_journal_table s tx(table_address outer)rows)).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key' & Saved & Allowed).
assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _) by lia;auto. }
destruct(returning_jset_journal_catalog en fin top log n(table_address outer)rv (known_journal_table s tx(table_address outer)rows) Me He ltac:(lia)ltac:(lia) Je C N Target (or_intror(or_introl eq_refl)) Past Low U Body)as(_ & _ & _ & _ & _ & _ & Out).
change(journal_targets(state_frame t)log(w2n n+1)(known_journal_table s tx(table_address outer)rows));rewrite Exit;exact Out.
Qed.
End Qz16c9.

Module Qz16ca.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Theorem storage_miss_keeps_rollback_pointers {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
retained_journal_pointers s log(w2n n)outer rows ->
forall row fresh,table_address row=table_address outer ->
retained_journal_pointers t log(w2n n+1)row(fresh::rows).
Proof.
intros M Dir Count Low T K U Run Past row fresh Id.
destruct(storage_miss_journal_publication s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Pre:retained_journal_pointers en log(w2n n)outer rows).
{ intros i Lt;assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite !(Keep _) by lia;exact(Past i Lt). }
pose proof(returning_jset_rollback_history en fin top log n(table_address outer)addr rv outer rows Me H ltac:(lia)ltac:(lia)J Cap N Tab Key
(raise_row_bound en hp top outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned) Pre Low Updates Ev)as Done.
change(retained_journal_pointers(state_frame t)log(w2n n+1)row(fresh::rows));rewrite Exit;apply(retained_journal_rebase fin log(w2n n+1)outer rows row(fresh::rows) Done Id).
intros ptr(r & I & E & W);exists r;split;[right;exact I|auto].
Qed.
End Qz16ca.

Module Qz16cb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1474 Qz1468.
Import Qz1475 Qz151f.
Import Qz1520 Qz153b.
Theorem registered_publication_frames_all {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(registered_publication_frames_peer s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top & row & P & A & Size & Id & R & O & I & Width & Src & Z & Out & Pair).
destruct(journal_linked_table_peers en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Shape & Peers).
assert(Frame:state_frame fin=state_frame t)by exact(eq_sym Exit).
assert(Top:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp).
unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as <-.
assert(Eq:target=row)by exact(ready_instance_unique t top top target row(proj1(truncate_row_frame fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(truncate_row_frame s en hp peer Entry Before)Away Disj)as(Done & Sep).
exact(conj(truncate_row_frame fin t top peer Exit Done)Sep).
Qed.
End Qz16cb.

Module Qz16cc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1474 Qz1468.
Import Qz145e.
Import Qz1471 Qz146b Qz1520 Qzd54 Qz17c Qz6ad.
Import Qz16cb.
Theorem register_storage_miss_peers {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,table_address src=hp /\table_bytes src=32 /\heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments row)src /\
has_word t(strlit "inner")(table_address src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row /\apart_from(instance_segments peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer b n Row Seg);unfold contained_word in Cell;lia. }
assert(Q:root_known_empty mid(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:apart_from(fun b n=>b=log /\n=journal_bytes)src).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid next src Ready Z)as(Src & Empty & _).
assert(Apart:apart_from(instance_segments src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(registered_publication_frames_all mid t next log outer src prior key
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(owned_terminal_segments s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair & Remain).
destruct(returning_local_call mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold has_word;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:truncate_row mid next peer).
{ apply(raise_row_bound mid hp next peer);[|lia];apply(truncate_row_segments s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp peer b n Before Seg);unfold contained_word in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End & SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(row_segments_below s hp peer b n Before Bs).
pose proof(instance_span mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qz16cc.

Module Qz16cd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1474 Qz1468.
Import Qz1475 Qz151f.
Import Qz1520 Qz153b.
Import Qz153c.
Theorem storage_pointer_keeps_older_region {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun c len=>c=log /\len=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")ptr ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_outer_publication,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(named_jset_run s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(journal_linked_table_frame en fin hp log outer key ptr rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(earlier_region_apart s hp outer b n Row Older)Cell).
- change(memory(state_frame en)x=memory s x);rewrite Entry;reflexivity.
Qed.
End Qz16cd.

Module Qz16ce.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1474 Qz1468.
Import Qz145e.
Import Qz1471 Qz146b Qz1520 Qzd54 Qz17c Qz6ad.
Import Qz16cd.
Theorem storage_miss_keeps_older_region {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_write_miss,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer base len Row Seg);unfold contained_word in Cell;lia. }
assert(Q:root_known_empty mid(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros base len c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(storage_pointer_keeps_older_region mid t next log outer hp key b n
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold contained_word in Cell;lia.
Qed.
End Qz16ce.

Module Qz16cf.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Theorem storage_miss_rollback_directory {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->storage_query_at s hp outer addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\has_word t(strlit "inner")hp /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & _);pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(journal_before_linked_row s hp log outer Row L)as Away;set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 Row)Away)|intros r q [<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(register_storage_miss_peers s t hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Owned Run)
as(top & row & src & Addr & Width & Pt & A & Grow & Id & R & O & I & W & Linked & Empty & Out & Inside & Sep & Name & Locals & Rest).
assert(Keep:forall x,contained_word tx 72 x ->memory t x=memory s x).
{ exact(storage_miss_keeps_older_region s t hp log outer addr P [] tx 72 Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold gas_cell;rewrite Keep;[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Jf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Cf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:transaction_storage_directory t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(storage_directory_miss s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(storage_miss_catalog_and_count s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt & Room & Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite <-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+ exact(storage_miss_keeps_rollback_pointers s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+ exact(storage_miss_keeps_outer_keys s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+ exact(storage_miss_extends_inner_history s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix & Sl)|[E|(r & Ir & Eq & Size)]].
+ left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+ right;left;exact E.
+ right;right;exists r;split;[right;exact Ir|auto].
Qed.
End Qz16cf.

Module Qz16d0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzc20 Qz8f9 Qz1468 Qz74 Qz51 Qz1c6 Qz67.
Import Qz1469 Qz16be.
Lemma reached_value_publication_prefix {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached value_publication_tail s value_publication en /\mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(value_publication,en)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros M H Fit Run;unfold value_publication_tail in Run.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & Continuation & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(heap_alloc_return entry z (n2w 32) val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(returning_sequence value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(returning_sequence value_publication _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(V:has_word b(strlit "v")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(mapped_preserved _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(store_above b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp (w2n hp)Mb V (N.le_refl _) Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
Theorem value_write_jset_frame {F}(s t:state 64 F)hp row key ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "inner")(table_address row) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin rv,reached value_publication_tail s(function_body guestFn_jset)en /\evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin /\mapped en /\has_word en(strlit "t")(table_address row) /\has_word en(strlit "key")key /\has_word en(strlit "value")hp /\
globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
memaddrs en=memaddrs s /\be en=be s /\forall x,w2n x<w2n hp ->memory en x=memory s x.
Proof.
intros M H Fit T K Run;destruct(reached_value_publication_prefix s t hp ret M H Fit Run)as(u & last & Site & Mu & Loc & G & Span & Dom & Byte & Old & Write & End).
destruct(reached_named_jset_run u last row hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Deep & Entry & Exit & Te & Ke & Ve & Body).
exists en,fin,rv;refine(conj(Qze3.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _ (conj _ _))))))))))).
- change(mapped(state_frame en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal (@globals 64 F)Entry)G).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
- intros x B;change(memory(state_frame en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End Qz16d0.

Module Qz16d1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1378 Qz16c3 Qz16c4 Qz154e Qz1562 Qz154a Qz153e.
Theorem journal_set_updates_key_regions {F}(s t:state 64 F)hp log outer key value n ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
retained_journal_keys s log(w2n n)hp outer ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n(heap_next hp(n2w(table_bytes outer)))<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\retained_journal_keys t log(w2n n+1)top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Al Low Space Count Past Updates Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_writer_frame _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,retained_inner_layout next outer top r /\truncate_row fin top r).
{ assert(Same:retained_inner_layout next outer top outer)by(unfold retained_inner_layout;repeat split;intros;auto;lia).
destruct Q as[Z|Res].
- exists outer;split;[exact Same|apply(raise_row_bound fin next top outer);[exact(proj2(empty_linked_set en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia]].
- destruct(resident_query_truncate_result en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Keep|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj Same(raise_row_bound fin next top outer Keep More)).
+ unfold heap_ptr_at in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);exact(conj(relocated_inner_layout fin next outer top ns ord Moved More)Moved). }
destruct After as(r & Line & Ready).
exists top,r;refine(conj _(conj Aq(conj _(conj(proj1 Line)(conj _ _)))));[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|fold next;lia|exact(truncate_row_frame fin t top r Frame Ready)|].
pose proof(jset_returns_typed_keys _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.

apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top outer r (N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(retained_inner_key next outer top r k Line)|exact Keys].
Qed.
End Qz16d1.

Module Qz16d2.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a Qz154b.
Import Qz1553 Qz154e Qz1549.
Theorem jset_returns_peer_keys {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=table_address target in
truncate_row s hp target ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes target)))outer.
Proof.
intros tab TargetRow M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(TargetB:truncate_row b hp target)by exact(truncate_row_data s b hp target Mem Dom Byte TargetRow).
assert(Bsize:w2n bytes=table_bytes target)by exact(journal_lookup_key_width b hp target bytes TargetB Tb Read).
rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_journal log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qz16d2.

Module Qz16d3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1378 Qz16c3 Qz16c4 Qz154e Qz1562 Qz154a Qz153e.
Import Qz16d1 Qz16d2 Qz1566 Qz1522 Qz151f.
Theorem inner_jset_updates_all_keys {F}(s t:state 64 F)hp log outer key value n ret tx rows:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
List.In outer rows ->(forall r,List.In r rows ->truncate_row s hp r) ->inner_key_history s tx log(w2n n)hp rows ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall top row,heap_ptr_at t top ->truncate_row t top row ->table_address row=table_address outer ->
inner_key_history t tx log(w2n n+1)top(row::keep_other_storage_rows row rows).
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count I Ready Hist Updates Run top row Pt Rt Id.
destruct(Hist outer I)as(Order & Keys).
destruct(journal_set_updates_key_regions s t hp log outer key value n ret Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count Keys Updates Run)
as(stop & target & P & A & Grow & Target & R & Done).
unfold heap_ptr_at in Pt,P;rewrite Pt in P;injection P as <-.
assert(Eq:target=row)by(exact(ready_instance_unique t top top target row(proj1 R)(proj1 Rt)ltac:(congruence)));subst target.
intros q [<-|Other];[split;[rewrite Id;exact Order|exact Done]|].
apply other_storage_rows in Other as(In & Diff);destruct(Hist q In)as(OldOrder & OldKeys);split;[exact OldOrder|].
pose proof(jset_returns_peer_keys _ s s t hp log n ret outer q Row M H Fit Space J Cap Count T (Ready q In) Al OldKeys Low Updates M(reached_root _ _)Run)as Peer.
apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)(heap_next hp(n2w(table_bytes outer)))top q q(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(journal_key_region_grow _ q k top Reg);lia|exact Peer].
Qed.
End Qz16d3.

Module Qz16d4.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz1469 Qz16d0 Qz16d3 Qz16d1 Qz16d2 Qz151f.
Theorem value_write_updates_rollback_keys {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->88<=w2n log ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
forall top row,heap_ptr_at t top ->truncate_row t top row ->table_address row=table_address src ->
retained_journal_keys t log(w2n n+1)top outer /\inner_key_history t tx log(w2n n+1)top(row::keep_other_storage_rows row rows).
Proof.
intros M Dir Ix Count Room Low T K Q (Sets & Dels) Run Outer Prior top row Pt Rt Id.
destruct Dir as(_ & _ & _ & _ & H & Fit & J & Cap & (R & L & Rows & _) & _).
destruct(value_write_jset_frame s t hp src addr ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *;pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Ready:forall r,truncate_row s hp r ->truncate_row en h r).
{ intros r Row;apply(raise_row_bound en hp h r);[apply(truncate_row_segments s en hp r Row Dom Byte)|lia].
intros b len x Seg Cell;apply Old;pose proof(row_segments_below s hp r b len Row Seg);unfold contained_word in Cell;lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall r,retained_journal_keys s log(w2n n)hp r ->retained_journal_keys en log(w2n n)h r).
{ intros r Past;apply(retained_keys_transport s en log(w2n n)(w2n n)hp h r r (N.le_refl _)eq_refl);[intros i off Lt Off;apply Record;[exact Lt|destruct Off;lia]|intros k Reg;apply(journal_key_region_grow hp r k h Reg);lia|exact Past]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(Rows src Ix)as(Src & _ & Log & _);assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(Qe:storage_query_at en h src addr).
{ destruct Q as[Z|(Alloc & F' & Sep)];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite Old;[exact Z|].
pose proof(row_segments_below s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Sep]]. }
assert(P:heap_ptr_at fin top)by(change(heap_ptr_at(state_frame fin)top);rewrite <-Exit;exact Pt).
assert(Rf:truncate_row fin top row)by(exact(truncate_row_frame t fin top row(eq_sym Exit)Rt)).
assert(A:aligned 3 h)by(unfold h,heap_next;apply aligned_align).
destruct(Prior src Ix)as(_ & OldSrc).
destruct(journal_set_updates_key_regions en fin h log src addr hp n rv(Ready src Src) He ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) Je C
(journal_before_linked_row s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia) N(Move src OldSrc)U Ev)as(stop & updated & Hs & _ & More & _).
unfold heap_ptr_at in Hs;rewrite P in Hs;injection Hs as <-.
change(retained_journal_keys(state_frame t)log(w2n n+1)top outer /\inner_key_history(state_frame t)tx log(w2n n+1)top(row::keep_other_storage_rows row rows));rewrite Exit;split.
- pose proof(jset_returns_peer_keys _ en en fin h log n rv src outer(Ready src Src)Me He ltac:(lia)ltac:(lia) Je C N Tab(Ready outer R) A(Move outer Outer)Low U Me(reached_root _ _)Ev)as Other.
apply(retained_keys_transport fin fin log(w2n n+1)(w2n n+1)(heap_next h(n2w(table_bytes src)))top outer outer (N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(journal_key_region_grow _ outer k top Reg);lia|exact Other].
- refine(inner_jset_updates_all_keys en fin h log src addr hp n rv tx rows(Ready src Src) He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C
(journal_before_linked_row s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia) N Ix _ _ U Ev top row P Rf Id).
Unshelve.
+ intros q I;exact(Ready q(proj1(Rows q I))).
+ intros q I;destruct(Prior q I)as(OldOrder & Keys);exact(conj OldOrder(Move q Keys)).
Qed.
End Qz16d4.

Module Qz16d5.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1469 Qz16d0 Qz1470.
Theorem value_write_journal_history {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->table_bytes src=32 ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers s log(w2n n)outer rows ->journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
retained_journal_pointers t log(w2n n+1)outer rows /\journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows).
Proof.
intros M Dir Ix Width Count Low T K (Sets & Dels) Run Past Hist.
destruct Dir as(_ & _ & _ & _ & H & Fit & J & Cap & (R & L & _) & Owned).
destruct(value_write_jset_frame s t hp src addr ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *;pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(U:ordered_journal_updates(function_body guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Ev)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(Keep:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- destruct(jset_before_publication_frame _ _ en fin h log (table_address src) rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C Tab (reached_root _ _) Ev)
as(z & last & next & len & Rz & E & Fr & _ & _ & _ & _ & _ & Names & _).
change(FLOOKUP(globals(state_frame t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(state_frame fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(append_count_exact z last false rv n(path_code _ _ (proj1 Me) _ _ Rz));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|];split.
+ assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Pre:retained_journal_pointers en log(w2n n)outer rows)by(intros i Lt;rewrite !(Keep _) by lia;exact(Past i Lt)).
change(retained_journal_pointers(state_frame t)log(w2n n+1)outer rows);rewrite Exit.
exact(returning_jset_rollback_history en fin h log n(table_address src)addr rv outer rows Me He ltac:(lia)ltac:(lia)Je C N Tab Key
(raise_row_bound en hp h outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned) Pre Low U Ev).
+ set(A:=known_journal_table s tx(table_address outer)rows).
assert(Pre:journal_targets en log(w2n n)A)by(intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab' & Key' & Saved & Allowed);exists a,k,v;rewrite !(Keep _) by lia;auto).
assert(Good:A(table_address src)h)by(right;right;exists src;auto).
destruct(returning_jset_journal_catalog en fin h log n (table_address src) rv A Me He ltac:(lia)ltac:(lia) Je C N Tab Good Pre Low U Ev)as(_ & _ & _ & _ & _ & _ & Done).
change(journal_targets(state_frame t)log(w2n n+1)A);rewrite Exit;exact Done.
Qed.
End Qz16d5.

Module Qz16d6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz153a.
Import Qz153b Qz151f.
Theorem value_write_updates_separated_registry {F}(s t:state 64 F)hp log outer inner pre post key ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->truncate_row s hp inner ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->apart_from(fun b n=>b=log /\n=journal_bytes)inner ->
apart_from(instance_segments outer)inner ->mapped s ->has_word s(strlit "inner")(table_address inner) ->has_word s(strlit "key")key ->
(root_known_empty s(table_address inner) \/resident_table_query(table_address inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)) ->
owned_terminal_table s(table_address outer)bits(registered_storage_table(List.app pre(inner::post))) ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists top updated,heap_ptr_at t top /\aligned 3 top /\w2n hp+32<=w2n top<=w2n heap_limit /\truncate_row t top outer /\
table_address updated=table_address inner /\table_bytes updated=table_bytes inner /\truncate_row t top updated /\
owned_terminal_table t(table_address outer)bits(registered_storage_table(List.app pre(updated::post))) /\indexed_inner_values t outer(List.app pre(updated::post)) /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)inner ->truncate_row t top peer /\apart_from(instance_segments peer)updated).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K Q Owned Run.
destruct(value_publication_prefix s t hp ret M H Fit Run)as(u & last & Mu & Loc & Gl & Span & Dom & Byte & Old & Write & End).
set(next:=heap_next hp(n2w 32))in *.
destruct(named_jset_run u last inner hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Words:forall r,reusable_instance_ready s hp r ->forall b len x,instance_segments r b len ->contained_word b len x ->memory en x=memory s x).
{ intros r(Base & W & Wide & Rep)b len x S Cell.
change(memory(state_frame en)x=memory s x);rewrite Entry;apply Old;pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S);unfold contained_word in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
assert(Names:globals en=globals s |+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal (@globals 64 F)Entry)Gl).
assert(Ri:truncate_row en next inner)by exact(raise_row_bound en hp next inner(truncate_row_segments s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:root_known_empty en(table_address inner) \/resident_table_query(table_address inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)).
{ destruct Q as[Z|Res].
- left;unfold root_known_empty,gas_cell in *;rewrite(Words inner(proj1 Inner)(table_address inner)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp inner (table_address inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc & Fit' & Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
pose proof(Words outer(proj1 Row))as Keep.
destruct(journal_updates_storage_registry en fin next log outer inner pre post key hp rv
(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row De Be Keep)ltac:(lia))Ri
ltac:(unfold heap_ptr_at;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Outside Inside Apart
ltac:(change(mapped(state_frame en));rewrite Entry;exact Mu) Te Ke Ve Qe(owned_terminal_segments s en hp outer _ _ Row De Keep Owned)Body)
as(top & updated & Pt & A & Grow & R & Id & Width & Done & O & I).
destruct(journal_linked_table_peers en fin next log inner key hp rv Ri
ltac:(unfold heap_ptr_at;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(state_frame en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Linked & Peers).
unfold heap_ptr_at in Hp,Pt;rewrite Pt in Hp;injection Hp as <-.
assert(Eq:target=updated)by exact(ready_instance_unique fin top top target updated(proj1 Linked)(proj1 Done)ltac:(congruence));subst target.
pose proof(eq_trans End Exit)as Frame.
exists top,updated;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|].
assert(Range:w2n hp+32<=w2n top<=w2n heap_limit)by lia;refine(conj A(conj Range(conj(truncate_row_frame fin t top outer Frame R)(conj Id(conj Width(conj(truncate_row_frame fin t top updated Frame Done)_)))))).
split;[change(owned_terminal_table(state_frame t)(table_address outer)bits(registered_storage_table(List.app pre(updated::post))));rewrite Frame;exact O|].
split;[change(indexed_inner_values(state_frame t)outer(List.app pre(updated::post)));rewrite Frame;exact I|].
intros peer Peer LogAway InnerAway.
destruct(Peers peer(raise_row_bound en hp next peer(truncate_row_segments s en hp peer Peer De Be(Words peer(proj1 Peer)))ltac:(lia))LogAway InnerAway)as(Preserved & ApartUpdated).
exact(conj(truncate_row_frame fin t top peer Frame Preserved)ApartUpdated).
Qed.
End Qz16d6.

Module Qz16d7.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz16d4 Qz16d5 Qz1469 Qz16d6.
Theorem storage_value_rollback_directory {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->segment_apart tx 72 log journal_bytes ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)rows(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & Rs & _);destruct(Rs src Ix)as(Src & (Width & _) & Log & Sep).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(row_segments_below s hp src _ _ Src(or_introl(conj eq_refl eq_refl)))as SH.
assert(Bd:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(journal_before_linked_row s hp log src Src Log)as Away.
destruct(value_write_journal_history s t tx hp log buf outer rows n src addr ret M Dir Ix Width Count Low T K Updates Run Ptr Targets)as(Nt & Room & Ptr' & Hist').
destruct(List.in_split _ _ Ix)as(pre & post & Split).
destruct(value_write_updates_separated_registry s t hp log outer src pre post addr ret Row Src H Fit Bd J Cap (journal_before_linked_row s hp log outer Row L)
Away Sep M T K Query ltac:(rewrite <-Split;exact Owned)Run)as(top & row & Pt & A & Grow & R & Id & W & Linked & Own & Index & Rest).
assert(Registry:=updated_inner_registry rows src row Ix Id ltac:(congruence)Width).
destruct(value_write_updates_rollback_keys s t tx hp log buf outer rows n src addr ret M Dir Ix Count Room Low T K Query Updates Run Keys Inner top row Pt Linked Id)as(EndOuter & EndInner).
pose proof(proj1(Inner src Ix))as Older.
pose proof(storage_value_keeps_older_region s t hp log src addr ret tx 72 Src H Fit Bd J Cap Away M T K Query Tlow ltac:(lia)Older Apart Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold gas_cell;rewrite Keep;[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Jf) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Cf) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)]. }
refine(conj Nt(conj Room(conj _ _))).
- exists top,outer,(row::keep_other_storage_rows row rows);refine(conj Registry(conj _(conj eq_refl(conj _(conj _(conj EndOuter EndInner))))));[lia| |].
+ refine(conj _(conj (Slots 32 _ ltac:(lia)Slot)(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
* rewrite Stable by(cbn;tauto);exact Ts.
* lia.
* lia.
* rewrite Stable by(cbn;tauto);exact J.
* rewrite Stable by(cbn;tauto);exact Cap.
* exact(storage_directory_hit s t hp top log buf outer rows src row SD Ix Id ltac:(congruence) R Linked Rest).
* rewrite Split;eapply owned_terminal_mono;[intros v Prev;exact(registered_storage_rebase pre src post row v ltac:(congruence)Prev)|exact Own].
+ eapply retained_journal_rebase;[exact Ptr'|reflexivity|intros v Prev;exact(proj2(Registry v)Prev)].
- intros i Lt;destruct(Hist' i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix' & Sl)|[E|Rest']];[left|right;left;exact E|right;right;exact Rest'].
exists off;split;[exact Ix'|apply(Slots off a);[destruct Ix' as[<-|[<-|[<-|[]]]];lia|exact Sl]].
Qed.
End Qz16d7.

Module Qz16d8.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz16cf Qz16d7 Qz146c Qz1469.
Theorem storage_selection_miss_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->storage_query_at s hp outer addr ->
has_word s(strlit "key")key ->eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
ordered_journal_updates storage_selection_and_write s log ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+2) /\
journal_targets t log(w2n n+2)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Rsel:reached storage_selection_and_write s storage_selection s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached storage_selection_and_write s value_publication_tail u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached storage_selection_and_write s storage_write_miss s).
{ pose proof(branch_run storage_selection_guard storage_write_miss (Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))) s (n2w 1) Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached storage_selection_and_write s q st ->ordered_journal_updates q st log).
{ destruct Updates as(Sets & Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(storage_miss_rollback_directory s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query (Sub _ _ Rmiss) Sel)
as(fresh & FId & Width & Name & Nu & Room & (mid & row & srcs & Reg & Grow & Id & Du & Pu & Ku & Iu) & Hu).
assert(Fresh:registered_storage_table srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src & Ix & Addr & Size).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log outer R L))|intros r q [<-|[]][<-|[]];congruence]. }
destruct(register_storage_miss_peers s u hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(_ & _ & created & Created & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _ & _ & _ & _ & Loc & _).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:journal_targets u log(w2n n+1)(known_journal_table u tx(table_address row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite <-Next in Actual,Pu,Ku,Iu.
destruct(storage_value_rollback_directory u t tx mid log buf row srcs (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold has_word;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)
as(Nt & Room2 & (stop & out & last & Reg' & More & Id' & D' & P' & K' & I') & Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj (eq_trans Id' Id)(conj D'(conj _ (conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite <-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.
End Qz16d8.

Module Qz16d9.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz16d4 Qz16d5 Qz1469 Qz16d6.
Import Qz64 Qz16d7 Qz146c.
Theorem storage_selection_hit_history {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->segment_apart tx 72 log journal_bytes ->
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address src)]) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates storage_selection_and_write s log ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)rows(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart Pair Key Q (Sets & Dels) Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(At:reached storage_selection_and_write s value_publication_tail u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(U:ordered_journal_updates value_publication_tail u log)by(split;intros x R;[apply Sets|apply Dels];eapply reached_trans;eassumption).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address src))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address src))s)in *.
assert(T:has_word u(strlit "inner")(table_address src))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word u(strlit "key")addr)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
exact(storage_value_rollback_directory u t tx hp log buf outer rows n src addr ret M (transaction_directory_same_frame s u _ _ _ _ _ _ eq_refl Dir) Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Q U Tail).
Qed.
End Qz16d9.

Module Qz16da.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz15b0 Qz16d8 Qz16d9 Qz146c Qz146d Qz146e Qz1521.
Lemma runtime_tables_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Frame Runtime;pose proof Runtime as(h & _ & _ & _ & H & A & Fit & _).
assert(G:globals t=globals s)by exact(f_equal (@globals 64 F)Frame).
apply(reserved_tables_across_older_frame s t bs tx msg fence first h h owns Runtime H);[unfold heap_ptr_at;rewrite G;exact H|exact A|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|intros x _;rewrite(f_equal (@memory 64 F)Frame:memory t=memory s);reflexivity].
Qed.
End Qz16da.

Module Qz16db.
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
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a.

Import Qzdd2 Qz154b.
Import Qz55 Qz1533 Qz1544 Qz1547 Qz16c0 Qz1ba.
Lemma typed_delete_increment_frame {F} root(start s t:state 64 F)hp log n outer x y ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")(table_address outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start delete_after_guard s ->evaluate(delete_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=table_address outer) in *.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(deleted_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite <-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma typed_jdel_publication {F} root(start s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->reached root start (function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists z fin n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(early_delete_exit_state root start b last ret Next Body)as[Early|(Visit & Work)].
{ left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
set(tab:=table_address outer) in *.
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0 & _ & B0 & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem D0 B0 Row)).
destruct(typed_delete_increment_frame root start b last hp log n outer (Word x)(Word y) ret Rb Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz16db.

Module Qz16dc.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a Qz154b.
Import Qz1553 Qz154e Qz1549.
Import Qz16db Qz1547 Qz1544 Qz1533 Qz16c0 Qz1ba Qz55.
Theorem jdel_returns_typed_keys {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=table_address target in
truncate_row s hp target ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes target)))outer).
Proof.
intros tab Target M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(early_delete_exit_state root start b last ret Next Body)as[Early|(Visit & Work)].
{ left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last true publish_delete hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(Rt:truncate_row b hp target)by exact(truncate_row_data s b hp target Mem Dom Byte Target).
assert(Bsize:w2n bytes=table_bytes target)by exact(journal_lookup_key_width b hp target bytes Rt Tb Read).
split.
- destruct(typed_delete_increment_frame root start b last hp log n target (Word x)(Word y)ret Rt Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count) Room ltac:(pose proof(w2n_lt hp);lia) Tb Old V Tail)
as(z' & fin' & Seen & Pub' & Last & Cl' & Az & Sp & Names & _).
rewrite(f_equal (@globals 64 F)(eq_trans End Last):globals t=globals fin').
apply(append_count_exact z' fin' true ret n(path_code _ _ (proj1 Mstart) _ _ Seen));[|exact Pub'].
unfold journal_key;rewrite Names,FLOOKUP_UPDATE,G;exact Count.
- split;[exact Room|]. rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_delete log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qz16dc.

Module Qz16dd.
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
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a.

Import Qzdd2 Qz154b.
Import Qz55 Qz1533 Qz1544 Qz1547 Qz16c0 Qz1ba.
Import Qz16db ProtectedGlobal.
Theorem jdel_heap_frontier {F}(s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/heap_ptr_at t(heap_next hp(n2w(table_bytes outer))).
Proof.
intros Row M H Fit Bound J Cap T Run.
destruct(typed_jdel_publication _ s s t hp log outer ret Row M H Fit Bound J Cap T (reached_root _ _)Run)
as[Same|(z & last & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L)];[left;exact Same|right].
set(k:=strlit "heap_ptr").
assert(Q:globals_check k(routine_keeps_global k 16)publish_delete=true)by(vm_compute;reflexivity).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 F)Frame:globals t=globals last).
change(FLOOKUP(globals last)k=Some(ValWord(heap_next hp(n2w(table_bytes outer))))).
rewrite(globals_check_sound k _ (@routine_keeps_global_sound F k 16) _ Q z last _ (path_code _ _ (proj1 M)_ _ Site) Pub),G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz16dd.

Module Qz16de.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6 Qzd4 Qz3 Qz1 Qz4a Qzd52 Qzdcd Qz1547 Qz1533 Qz18 Qz2ac Qzf19 Qz54 Qz55 Qze1 Qz81 Qzdd3 Qz679 Qz906 Qz1382 Qze97 Qz5 Qz159 Qz173 Qz4f.

Open Scope N_scope.

Local Definition delete_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_del")
[Var Local(strlit "t");Var Local(strlit "key")].
Local Example delete_publication_shape:
publish_delete=Seq journal_increment(Seq delete_call(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Example delete_decl:
exists proto,FLOOKUP guest_table(strlit "htab_del")=
Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,proto)).
Proof. eexists;vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma increment_journal_state {F}(s t:state 64 F):
evaluate(journal_increment,s)=(None,t) ->
exists v,t=set_global(strlit "journal_n")v s.
Proof.
unfold journal_increment;intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[x|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as <-;exists x;reflexivity.
Qed.

Import Qz107e.
Theorem runtime_jdel_prepares_table_delete_frame_named {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a) /\
exists hp next,heap_ptr_at s hp /\heap_ptr_at en next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(jdel_publication_layout root start s t hp log ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) Log Cap Visit Run)
as[Early|(z & finish & next & Here & Pub & Exit & Al & Span & Names & Domain & Byte & Frame & Locals)].
- left;exact Early.
- right;rewrite delete_publication_shape in Here,Pub.
destruct(returning_sequence journal_increment (Seq delete_call(panLang.Return(Const(n2w 0))))
z finish ret eq_refl Pub)as(u & Inc & Tail).
pose proof(reached_child _ _ _ _ _ _ Here(seq_right_run _ _ _ _ Inc))as AtSeq.
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_left_run _ _ _))as AtCall.
destruct(returning_sequence delete_call (panLang.Return(Const(n2w 0)))u finish ret eq_refl Tail)
as(after & Call & End).
destruct(increment_journal_state z u Inc)as(count & ->).
set(u:=set_global(strlit "journal_n")count z)in *.
assert(NamesU:globals u=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count)).
{ change(globals z |+(strlit "journal_n",count)=
(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count));now rewrite Names. }
assert(Stop:heap_ptr_at u next).
{ unfold heap_ptr_at;rewrite NamesU,!FLOOKUP_UPDATE;reflexivity. }
assert(In:R u).
{ refine(runtime_tables_across_journal s u bs pl rows n bo arr tx log builder msg fence first hp next
Tables Ptr Stop Al Span Before After _ _ Domain Byte _).
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
destruct(returning_local_call u after None(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]Call)
as(body & ls & rt & value & last & Entry & Body & Return & _).
pose proof Entry as(vs & Args & Look & Clock).
assert(ArgsExact:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(Locals _ (or_introl eq_refl)),(Locals _ (or_intror(or_introl eq_refl))),Tab,Key in Args.
now injection Args. }
subst vs;destruct delete_decl as(proto & Decl).
pose proof(path_code _ _ (proj1 Map) _ _ AtCall)as Code.
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code Decl Look)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(At:reached root start(function_body guestFn_htab_del)en)
by exact(reached_child _ _ _ _ _ _ AtCall(called_run _ _ _ _ _ _ _ Entry)).
assert(Inputs:has_word en(strlit "t")tab /\has_word en(strlit "key")key).
{ unfold lookup_code in Look;rewrite Code,Decl in Look.
lazymatch type of Look with context[if ?guard then _ else _]=>destruct guard in Look end;
[injection Look as <- <-;split;reflexivity|discriminate Look]. }
pose proof(runtime_msg_state_frame u en bs pl rows n bo arr tx log builder msg fence first eq_refl In)as Live.
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
exists en,last,value;split;[exact At|split;[exact Body|]].
split;[exact(eq_trans Exit(eq_trans(direct_return_frame _ _ _ _ End)Return))|].
split;[exact Live|split;[exact(proj1 Inputs)|split;[exact(proj2 Inputs)|split]]].
+ intros off Fit;unfold gas_cell;change(memory z(tx+n2w off)%w=memory s(tx+n2w off)%w).
apply Frame.
* left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ split.
* intros a High;change(memory z a=memory s a);apply Frame;[right|];lia.
* exists hp,next;split;[exact Ptr|split;[exact Stop|split;[exact Al|split;[exact Span|]]]].
split;[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false));now rewrite NamesU,!FLOOKUP_UPDATE|].
exact(conj Domain(conj Byte Frame)).
Qed.
Theorem runtime_jdel_prepares_table_delete_frame {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a) /\
exists hp next,heap_ptr_at s hp /\heap_ptr_at en next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame_named root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en & last & value & At & Body & End & Live & Table & Operand & Fields & Keep & hp & top & Ptr & Stop & Al & Span & Bs & Ts & _ & _ & Dom & Byte & Frame)].
- now left.
- right;exists en,last,value;split;[exact At|split;[exact Body|split;[exact End|split;[exact Live|split;[exact Table|split;[exact Operand|split;[exact Fields|split;[exact Keep|]]]]]]]].
exists hp,top;exact(conj Ptr(conj Stop(conj Al(conj Span(conj Bs(conj Ts(conj Dom(conj Byte Frame)))))))).
Qed.

Theorem runtime_jdel_prepares_table_delete {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log
builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en & last & value & At & Eval & End & Live & Table & Operand & Fields & Keep & _)].
- left;exact Early.
- right;exists en,last,value;repeat first[assumption|split].
Qed.
End Qz16de.

Module Qz16df.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz16de Qze9f Qz55.
Theorem journal_remove_registered_table {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer prior key ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->
(forall hp,heap_ptr_at s hp ->truncate_row s hp outer) ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\truncate_row t top outer /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior.
Proof.
intros bits Tables Lo Hi J Cap Away M T K Row Owned Run.
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ key ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Frame & _ & Te & Ke & _ & _ & hp & top & H & Ptr & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;destruct Tables as(hp & xs & ys & zs & H & A & Fit & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);specialize(Row hp H).
pose proof(truncate_row_data s t hp outer Same D B Row)as R.
pose proof(owned_terminal_segments s t hp outer bits _ Row D ltac:(intros;rewrite Same;reflexivity)Owned)as V.
exists hp;split;[unfold heap_ptr_at;rewrite Names;exact H|exact(conj A(conj Fit(conj R(conj V(indexed_values_of_terminals t hp outer prior R V))))) ].
- specialize(Row hp H).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(remove_registered_table en fin top outer prior rv (raise_row_bound en hp top outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
(owned_terminal_segments s en hp outer _ _ Row Dom Old Owned)(proj1 Me)Te Del)as(R & V & Index).
assert(P:heap_ptr_at fin top)by(unfold heap_ptr_at;rewrite(Qze9f.delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;tauto)(proj1 Me)Del);exact Ptr).
exists top;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact P|].
refine(conj A(conj(proj2 Grow)(conj(truncate_row_frame fin t top outer Frame R)_))).
change(owned_terminal_table(state_frame t)(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values(state_frame t)outer prior);rewrite Frame;exact(conj V Index).
Qed.
End Qz16df.

Module Qz16e0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz16de Qze9f Qz55.
Import Qz16df Qz1522 Qze9a.
Theorem journal_delete_storage_directory {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
heap_ptr_at s hp ->storage_directory s hp log key outer prior ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\storage_directory t top log key outer prior /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior.
Proof.
intros bits Tables Lo Hi J Cap M T K H Dir Owned Run;pose proof Dir as(R & JL & Old & Pair).
destruct(journal_remove_registered_table s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap
(journal_before_linked_row s hp log outer R JL) M T K ltac:(intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact R)Owned Run)
as(top & Pt & Al & Fit & Row & Own & Index).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:w2n hp<=w2n top ->
(forall r,List.In r prior ->truncate_row t top r) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\storage_directory t top log key outer prior /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior).
{ intros Grow Frame;exists top;refine(conj Pt(conj Al(conj(conj Grow Fit)(conj _(conj Own Index))))).
refine(conj Row(conj JL(conj _ Pair)));intros r In;exact(conj(Frame r In)(proj2(Old r In))). }
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;unfold heap_ptr_at in Pt,H;rewrite Names,H in Pt;injection Pt as <-.
apply Finish;[lia|intros r In;exact(truncate_row_data s t hp r Same D B(proj1(Old r In)))].
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Same:heap_ptr_at t next)by(change(heap_ptr_at(state_frame t)next);rewrite Exit;change(heap_ptr_at fin next);unfold heap_ptr_at;rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;tauto)(proj1 Me)Del);exact Pn).
unfold heap_ptr_at in Same,Pt;rewrite Pt in Same;injection Same as <-.
assert(Prefix:forall r,truncate_row s hp r ->w2n log+journal_bytes<=w2n(table_address r) ->truncate_row en top r).
{ intros r Before Low;apply(raise_row_bound en hp top r);[|lia];apply(truncate_row_segments s en hp r Before Dom Byte).
intros b len x Seg Cell;pose proof(row_segments_below s hp r b len Before Seg).
pose proof(journal_before_linked_row s hp log r Before Low log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer top rv(proj1(Prefix outer R JL))(proj1 Me)Te Del)as Writes.
destruct(evaluate_invariants _ _ _ _ Del)as(Df & _ & Bf & _).
apply Finish;[lia|intros r In];destruct(Old r In)as(Q & _ & L & Sep).
apply(truncate_row_frame fin t top r Exit);apply(truncate_row_segments en fin top r(Prefix r Q L)Df Bf).
intros b len x Seg Cell;apply Writes;intros(c & k & Cs & Start & End).
specialize(Sep c k b len Cs Seg);unfold contained_word in Cell;unfold segment_apart in Sep;lia.
Qed.
End Qz16e0.

Module Qz16e1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz16de Qze9f Qz55.
Import Qz16df Qz1522 Qze9a.
Import Qz153c Qz16e0 Qz1524 Qzad2 Qzd54 Qz17c.
Theorem journal_delete_transaction_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer prior ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
forall x,contained_word tx 72 x ->memory t x=memory s x.
Proof.
intros Tables Lo Hi Order M T K (Ts & (Valid & Slot) & Base & Align & H & Fit & J & Cap & Dir & Owned) Run.
intros x [Lower UpperWord].
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(row_segments_below s hp outer(table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:truncate_row en next outer).
{ apply(raise_row_bound en hp next outer);[|lia];apply(truncate_row_segments s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(row_segments_below s hp outer b len R Seg).
pose proof(journal_before_linked_row s hp log outer R JL log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(state_frame t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(earlier_region_apart s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold segment_apart in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia].
Qed.
End Qz16e1.

Module Qz16e2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz874 Qzd4 Qz3 Qz1 Qz318 Qz8c Qz31f Qz44a Qze78 Qzef Qze1 Qz31e Qz81 Qz54 Qz329 Qz5 Qz61b Qz173.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition clear_tail:=match clear_storage with Dec _ _ _ p=>p|_=>panLang.Skip end.
Local Example clear_outer_shape:
clear_storage=Dec(strlit "outer")One(gas_load(strlit "ts")32)clear_tail.
Proof. reflexivity. Qed.

Local Definition delete_entry(p:prog 64):bool:=
match p with DecCall k _ f [Var Local tab;Var Local key] (Seq (If (Cmp asm.Equal _ _) (panLang.Return _) panLang.Skip) (Seq (If (Cmp asm.NotLower _ _) _ _) _))=>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")&&
bool_decide(tab=strlit "t")&&bool_decide(key=strlit "key")
|_=>false end.
Local Definition is_delete f:=bool_decide(f=strlit "jdel").
Local Definition clear_del_args:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Local Definition clear_del_operands(xs:list(exp 64)):bool:=
match xs with [Var Local tab;Var Local key]=>
bool_decide(tab=strlit "outer")&&bool_decide(key=strlit "addr")
|_=>false end.
Definition delete_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>is_delete f|_=>false end.
Local Definition wrong_clear_delete(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_delete f&&negb(clear_del_operands xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Definition delete_parent(p:prog 64):bool:=
match p with Seq a b=>delete_site a&&negb(delete_site b)|_=>false end.

Local Example delete_parent_checked:
forallb(declaration_origin delete_site(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent delete_site delete_parent)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent delete_site delete_parent)(fun _=>true)clear_tail=true /\
delete_site clear_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma reached_clear_delete_parent {F}(en s:state 64 F)site:
code en=guest_table ->reached clear_tail en site s ->delete_site site=true ->
exists p,reached clear_tail en p s /\delete_parent p=true.
Proof.
intros Code Visit Mark.
destruct delete_parent_checked as(Decl & Parents & Root & Off).
destruct(reached_incoming delete_site delete_parent (fun _=>false) Decl Parents
clear_tail en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[delete_parent]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold delete_parent;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Local Example storage_clear_delete_checked:
forallb(declaration_origin delete_entry is_delete)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent delete_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent delete_entry(fun _=>false))(fun _=>true)clear_storage=true /\
delete_entry clear_storage=false /\delete_entry journal_del=true /\
forallb(excluded_entry wrong_clear_delete clear_callee)(functions guestAst)=true /\
excludes_site wrong_clear_delete clear_callee clear_storage=true /\
forallb(excluded_entry delete_parent clear_callee)(functions guestAst)=true /\
scoped_slot(strlit "outer")delete_parent clear_callee clear_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_del_decl:
FLOOKUP guest_table(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma clear_del_operands_checked xs:clear_del_operands xs=true ->xs=clear_del_args.
Proof.
unfold clear_del_operands;intro Good;solve_mark_match Good;apply andb_true_iff in Good as[Tab Key].
apply bool_decide_spec in Tab,Key;subst;reflexivity.
Qed.

Theorem clear_storage_delete_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached clear_storage en journal_del s ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs en(tx+n2w 32)%w /\gas_cell en tx 32=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key.
Proof.
intros Code Visit Tx.
destruct storage_clear_delete_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe & NoOther & Pres).
destruct(reached_incoming delete_entry (fun _=>false) is_delete Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_clear_delete clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=clear_del_args).
{ apply clear_del_operands_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];change(negb(clear_del_operands args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args.
assert(Site:delete_site site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
pose proof(path_code _ _ Code _ _ Path)as Cs.
rewrite clear_outer_shape in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Within)];[rewrite <-Bad in Site;discriminate Site|].
inversion Edge;subst.
match goal with Read:eval en(gas_load(strlit "ts")32)=Some ?v|-_ =>
destruct(table_field_loaded en(strlit "ts")32 v Read)as(holder & tab & G & Access & Cell & ->)
end.
rewrite Tx in G;injection G as <-.
destruct(reached_clear_delete_parent (set_var(strlit "outer")(ValWord tab)en)caller site Code Within Site)
as(parent_site & ReachedParent & Parent).
pose proof(scoped_slot_sound (strlit "outer")delete_parent clear_callee NoOther clear_tail Pres
(set_var(strlit "outer")(ValWord tab)en)caller parent_site Code ReachedParent Parent)as Stable.
assert(Outer:has_word caller(strlit "outer")tab).
{ unfold has_word;rewrite Stable;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Outer in Args.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[key|]in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Lookup;rewrite Cs,journal_del_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst;inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.

Theorem clear_storage_delete_reached_caller {F}(en s:state 64 F):
code en=guest_table ->reached clear_storage en journal_del s ->
exists site caller,reached clear_storage en site caller /\delete_site site=true /\
state_frame s=state_frame caller.
Proof.
intros Code Visit.
destruct storage_clear_delete_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming delete_entry (fun _=>false) is_delete Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exists site,caller;split;[exact Path|split].
- destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];reflexivity.
- rewrite Eq;reflexivity.
Qed.
End Qz16e2.

Module Qz16e3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz16de Qze9f Qz55.
Import Qz16df Qz1522 Qze9a.
Import Qz153c Qz16e0 Qz1524 Qzad2 Qzd54 Qz17c.
Theorem journal_delete_transaction_directory {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer prior ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,w2n hp<=w2n top /\transaction_storage_directory t tx top log key outer prior /\indexed_inner_values t outer prior.
Proof.
intros Tables Lo Hi Order M T K (Ts & (Valid & Slot) & Base & Align & H & Fit & J & Cap & Dir & Owned) Run.
destruct(journal_delete_storage_directory s t bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret
Tables Lo Hi J Cap M T K H Dir Owned Run)as(top & Pt & Al & Size & Done & Own & Index).
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(row_segments_below s hp outer(table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite frame_slot_offset by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:truncate_row en next outer).
{ apply(raise_row_bound en hp next outer);[|lia];apply(truncate_row_segments s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(row_segments_below s hp outer b len R Seg).
pose proof(journal_before_linked_row s hp log outer R JL log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(state_frame t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(earlier_region_apart s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold segment_apart in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(SlotT:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Valid|unfold gas_cell in *;change(memory t x=panSem.Word(table_address outer));rewrite Word;exact Slot]. }
destruct journal_globals_fixed as(Jf & Cf).
exists top;refine(conj(proj1 Size)(conj _ Index)).
refine(conj _(conj SlotT(conj _(conj Al(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done Own))))))))).
- rewrite(run_keeps_key _ _ (proj1 message_transaction_pointer)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
- lia.
- rewrite(run_keeps_key _ _ (proj2 Jf)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact J.
- rewrite(run_keeps_key _ _ (proj2 Cf)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Cap.
Qed.
Import Qz16e2.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
End Qz16e3.

Module Qz16e4.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz15b0 Qz16d8 Qz16d9 Qz146c Qz146d Qz146e.
Import Qz3ab Qz138f Qz138d Qz16da Qz1521 Qzc54 Qz1e.
Theorem framed_storage_journal_history {F}(s t:state 64 F)tx hp top log outer rows count:
w2n tx+72<=dimword 64 ->w2n log+journal_bytes<=dimword 64 ->count<=journal_capacity ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->preserves_rollback_records s t tx log ->
journal_targets s log count(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log count outer rows ->retained_journal_keys s log count hp outer ->inner_key_history s tx log count hp rows ->
journal_targets t log count(known_journal_table t tx(table_address outer)rows) /\
retained_journal_pointers t log count outer rows /\retained_journal_keys t log count top outer /\inner_key_history t tx log count top rows.
Proof.
intros Room Fit Cap Grow Domain Frame Hist Ptr Keys Inner.
assert(Word:forall i off,w2n i<count ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
unfold gas_cell;apply Frame;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Move:forall r,retained_inner_layout hp r top r)by(intro r;split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]).
split.
- intros i Lt;destruct(Hist i Lt)as(tab & key & old & T & K & V & Cases).
exists tab,key,old;rewrite !(Word _) by lia;refine(conj T(conj K(conj V _))).
destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|].
exact(restored_tx_slot s t tx log off tab Room ltac:(destruct Ix as[<-|[<-|[<-|[]]]];lia) Domain Frame Slot).
- split;[intros i Lt;rewrite !(Word _) by lia;exact(Ptr i Lt)|split].
+ apply(retained_keys_transport s t log count count hp top outer outer(N.le_refl _)eq_refl);[|intro key;exact(retained_inner_key hp outer top outer key (Move outer))|exact Keys].
intros i off Lt [->| ->];apply Word;lia.
+ refine(surviving_inner_key_history s t tx log count count hp top rows rows(N.le_refl _)Cap Fit Frame Inner _).
intros r I;exists r;auto.
Qed.
End Qz16e4.

Module Qz16e5.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz15b0 Qz16d8 Qz16d9 Qz146c Qz146d Qz146e.
Import Qz3ab Qz138f Qz138d Qz16da Qz1521 Qzc54 Qz1e.
Import Qz16dc Qz16dd Qz16e1 Qz16e3 Qz1555 Qz55 Qz16e4.
Theorem journal_delete_rollback_directory {F}(s t:state 64 F)bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret count:
runtime_message_tables s bs pl blockrows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer rows ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->w2n count<=journal_capacity ->
journal_targets s log(w2n count)(known_journal_table s tx(table_address outer)rows) ->retained_journal_pointers s log(w2n count)outer rows ->
retained_journal_keys s log(w2n count)hp outer ->inner_key_history s tx log(w2n count)hp rows ->
88<=w2n log ->ordered_journal_updates(function_body guestFn_jdel)s log ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,heap_ptr_at t top /\w2n hp<=w2n top /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=journal_capacity /\
((c=count /\top=hp) \/(w2n c=w2n count+1 /\top=heap_next hp(n2w(table_bytes outer)))) /\
transaction_storage_directory t tx top log key outer rows /\journal_targets t log(w2n c)(known_journal_table t tx(table_address outer)rows) /\
retained_journal_pointers t log(w2n c)outer rows /\retained_journal_keys t log(w2n c)top outer /\inner_key_history t tx log(w2n c)top rows.
Proof.
intros Active Lo Hi Offset M T K D C Cap Hist Ptr Keys Inner Low Updates Run.
destruct(journal_delete_transaction_directory s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run)as(top & Grow & Dt & Index).
pose proof D as(_ & _ & _ & Al & H & Fit & Log & Limit & (Row & Jbefore & Members & Pair) & Owned).
pose proof Dt as(_ & _ & _ & _ & Ht & _).
pose proof(row_segments_below s hp outer(table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct(classic(memory_globals t=memory_globals s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold heap_ptr_at in H,Ht;rewrite G,H in Ht;now injection Ht);subst top.
exists hp,count;refine(conj Ht(conj Grow(conj _(conj Cap(conj(or_introl(conj eq_refl eq_refl))(conj Dt _)))))).
+ rewrite G;exact C.
+ refine(framed_storage_journal_history s t tx hp hp log outer rows(w2n count) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Cap Grow Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(Final:top=heap_next hp(n2w(table_bytes outer))).
{ destruct(jdel_heap_frontier s t hp log outer ret Row M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T Run)as[Bad|Heap];[contradiction|].
unfold heap_ptr_at in Ht,Heap;rewrite Ht in Heap;now injection Heap. }
subst top. set(top:=heap_next hp(n2w(table_bytes outer)))in *.
assert(Save:forall r,truncate_row s hp r ->retained_journal_keys s log(w2n count)hp r ->
FLOOKUP(globals t)journal_key=Some(ValWord(count+n2w 1)%w) /\w2n count<journal_capacity /\retained_journal_keys t log(w2n count+1)top r).
{ intros r R Past;destruct(jdel_returns_typed_keys _ s s t hp log count ret outer r Row M H Fit ltac:(lia) Log Limit C T R Al Past Low Updates M(reached_root _ _)Run);tauto. }
destruct(Save outer Row Keys)as(End & Room & Ks).
set(c:=(count+n2w 1)%w).
assert(Number:w2n c=w2n count+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
assert(BoundC:w2n c<=journal_capacity)by lia.
exists top,c;refine(conj Ht(conj Grow(conj End(conj BoundC(conj(or_intror(conj Number eq_refl))(conj Dt _)))))).
rewrite Number;split.
+ destruct(returning_jdel_journal_catalog s t hp log count(table_address outer)ret (known_journal_table s tx(table_address outer)rows) M H Fit ltac:(lia) Log Limit C T (or_intror(or_introl eq_refl)) Hist Low Updates Run)
as[Bad|(_ & _ & _ & _ & _ & _ & Done)];[contradiction|].
intros i I;destruct(Done i I)as(tab & copied & old & W1 & W2 & W3 & Cases).
exists tab,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid & Word);split;[rewrite Dom;exact Valid|].
unfold gas_cell;rewrite(journal_delete_transaction_words s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run);[exact Word|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+ split.
* destruct(returning_jdel_rollback_history s t hp log count(table_address outer)addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low Updates Run);tauto.
* split;[exact Ks|]. intros r I;destruct(Inner r I)as(B & Past);split;[exact B|exact(proj2(proj2(Save r(proj1(Members r I))Past)))].
Qed.
End Qz16e5.

Module Qz16e6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Import Qz1532 Qz16a Qz1530.
Lemma storage_segment_above_header {F}(s:state 64 F)hp r b n:
truncate_row s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _) Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qz16e6.

Module Qz16e7.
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
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a.

Import Qzdd2 Qz154b.
Import Qz55 Qz1533 Qz1544 Qz1547 Qz16c0 Qz1ba.
Import Qz16db ProtectedGlobal.
Import Qzdd3 Qz16bd.
Lemma returning_jset_count {F}(s t:state 64 F)hp log n tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity.
Proof.
intros M H Fit Bound J Cap Count T Run.
destruct(jset_before_publication_frame _ s s t hp log tab ret M H Fit Bound J Cap T (reached_root _ _)Run)
as(z & fin & top & m & Site & Ev & Exit & Cl & A & Range & Nm & Room & G & _).
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as <-.
split;[|exact Room]. rewrite(f_equal (@globals 64 F)Exit:globals t=globals fin).
apply(append_count_exact z fin false ret n(path_code _ _ (proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
Lemma returning_jdel_count {F}(s t:state 64 F)hp log n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity).
Proof.
intros M H Fit Bound J Cap Count Run.
destruct(returning_delete_append_ready s t ret M ltac:(exists(n2w journal_capacity);split;[exact Cap|right;reflexivity])Run)
as[Same|(_ & m & Nm & Room)];[left;exact Same|].
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as <-.
destruct(jdel_publication_layout _ s s t hp log ret M H Fit Bound J Cap (reached_root _ _)Run)
as[Same|(z & fin & top & Site & Ev & Exit & A & Range & G & _)];[left;exact Same|right].
split;[|exact Room]. rewrite(f_equal (@globals 64 F)Exit:globals t=globals fin).
apply(append_count_exact z fin true ret n(path_code _ _ (proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
End Qz16e7.

Module Qz16e8.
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

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation setter := (function_body guestFn_htab_set).

Local Definition set_entry(p:prog 64):bool:=
match p with Dec a _ _ (Dec b _ _ (DecCall c _ f _ (Dec _ _ _ _)))=>
bool_decide(a=strlit "klen")&&bool_decide(b=strlit "stride")&&
bool_decide(c=strlit "leaf")&&bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Local Definition is_set f:=bool_decide(f=strlit "htab_set").
Local Definition clear_set_args:=[gas_load(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)].
Local Definition clear_set_operands(xs:list(exp 64)):bool:=
match xs with [panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v]=>
bool_decide(g=strlit "ts")&&bool_decide(off=n2w 24)&&
bool_decide(k=strlit "k")&&bool_decide(v=n2w 1)
|_=>false end.
Local Definition wrong_clear_set(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_set f&&negb(clear_set_operands xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Example storage_clear_set_checked:
forallb(declaration_origin set_entry is_set)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent set_entry(fun _=>false))(fun _=>true)clear_storage=true /\
set_entry clear_storage=false /\set_entry setter=true /\
forallb(excluded_entry wrong_clear_set clear_callee)(functions guestAst)=true /\
excludes_site wrong_clear_set clear_callee clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example table_set_decl:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma clear_set_operands_checked xs:clear_set_operands xs=true ->xs=clear_set_args.
Proof.
unfold clear_set_operands;intro Good;solve_mark_match Good;rewrite !andb_true_iff in Good.
destruct Good as(((G & Off) & Name) & Value).
apply bool_decide_spec in G,Off,Name,Value;subst;reflexivity.
Qed.

Theorem clear_storage_set_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached clear_storage en setter s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs s(tx+n2w 24)%w /\gas_cell s tx 24=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key /\has_word s(strlit "value")(n2w 1).
Proof.
intros Code Visit Tx.
destruct storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe).
destruct(reached_incoming set_entry (fun _=>false) is_set Decl Parents
clear_storage en s setter Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_clear_set clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=clear_set_args).
{ apply clear_set_operands_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];change(negb(clear_set_operands args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[gas_load(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(gas_load(strlit "ts")24))as[ptr|]eqn:E;[|discriminate Args].
destruct(table_field_loaded caller(strlit "ts")24 ptr E)as(holder & tab & T & Access & Cell & ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as <-.
destruct(eval caller(Var Local(strlit "k")))as[key|]in Args;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ Path),table_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
End Qz16e8.

Module Qz16e9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54.
Import Qz1532 Qz16a Qz1530.
Import Qz16e6 Qz16e3 Qz16e8 Qz1557 Qz4f5 Qz64f Qz55 Qzf0d Qz6ad Qz6ac Qz17c.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
End Qz16e9.

Module Qz16ea.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz15b0 Qz16d8 Qz16d9 Qz146c Qz146d Qz146e.
Import Qz3ab Qz138f Qz138d Qz16da Qz1521 Qzc54 Qz1e.
Import Qzed2 Qz1532 Qz6a5 Qz16e8 Qz10bf Qz16e9 Qz16e4 Qz1542 Qz17c.
Definition rollback_history_at {F}(s:state 64 F)tx hp log outer rows n:=
FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<=journal_capacity /\
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) /\retained_journal_pointers s log(w2n n)outer rows /\
retained_journal_keys s log(w2n n)hp outer /\inner_key_history s tx log(w2n n)hp rows.
Theorem runtime_tx_row_owned {F}(s:state 64 F)bs tx msg fence first owns hp spec r:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->List.In spec tx_rows ->
leaf_table_slot s tx(record_offset spec)(table_address r) ->reusable_instance_ready s hp r ->apart_from owns r.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) H I Sl Ready.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(catalog_member_address s tx _ _ spec _ Tr I Sl)as(q & Q & Id).
assert(InQ:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1 Group q InQ)as(ReadyQ & Apart).
assert(q=r)by exact(reusable_address_unique s hp hp q r ReadyQ Ready Id);now subst q.
Qed.
End Qz16ea.

Module Qz16eb.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz1546 Qz1548 Qz1549 Qz2ac Qze3 Qz55 Qz1533.

Import Qz154c Qz154d Qz154e Qz154f Qz154a Qz153e Qzdca Qz4a Qz378.
Import Qz1553 Qzc54 Qz3ab Qz1562.
Lemma journal_keys_at_returned_frontier {F}(deleting:bool)(s z fin t:state 64 F)root log n before after row ret:
let p:=if deleting then publish_delete else publish_journal in
mapped s ->88<=w2n log ->w2n log+journal_bytes<=dimword 64 ->n<=journal_capacity ->ordered_journal_updates root s log ->
reached root s p z ->evaluate(p,z)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->
heap_ptr_at z before ->w2n before<=w2n heap_limit ->heap_ptr_at t after ->
retained_journal_keys z log n before row ->retained_journal_keys t log n after row.
Proof.
intros p M Low Fit Cap U Site Run End H Lim Final Keys.
assert(Check:journal_control p=true)by(destruct deleting;[exact(proj1(proj2 journal_control_checked))|exact(proj1 journal_control_checked)]).
pose proof(published_keys_at_return root s z fin t p log n before row ret M Low Fit Cap U Check Site Run End Keys)as Keep.
assert(Floor:allocated_through(w2n before)(globals z))by(exists before;auto using N.le_refl).
destruct(returning_marked_heap_floor p z fin(w2n before)ret (path_code _ _ (proj1 M)_ _ Site)
ltac:(destruct deleting;reflexivity) ltac:(destruct deleting;reflexivity) ltac:(destruct deleting;reflexivity) Floor Run)as(top & Ptr & Grow & _).
unfold heap_ptr_at in Final;rewrite(f_equal (@globals 64 F)End:globals t=globals fin),Ptr in Final;injection Final as <-.
intros i I Target;destruct(Keep i I Target)as(key & K & stop & A & B & L & R & Apart);exists key;split;[exact K|exists stop;repeat split;try assumption;lia].
Qed.
Theorem journal_set_keys_at_exit {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->truncate_row s hp row ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp row ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->retained_journal_keys t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(jset_records_copied_keys _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as(base & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys).
exact(journal_keys_at_returned_frontier false s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia) U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
Theorem journal_delete_keys_at_exit {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->truncate_row s hp row ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp row ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jdel)s log ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s \/retained_journal_keys t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(jdel_records_copied_keys _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as[Same|(base & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys)];[left;exact Same|right].
exact(journal_keys_at_returned_frontier true s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia) U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
End Qz16eb.

Module Qz16ec.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2 Qzdd3.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz15b0 Qz16d8 Qz16d9 Qz146c Qz146d Qz146e.
Import Qz3ab Qz138f Qz138d Qz16da Qz1521 Qzc54 Qz1e.
Import Qz16ea Qz16eb Qz16e7 Qz16e4 Qz55.
Theorem external_journal_history {F}(deleting:bool)(s t:state 64 F)tx hp top log buf outer rows n tab addr ret:
let body:=if deleting then function_body guestFn_jdel else function_body guestFn_jset in
mapped s ->w2n tx+72<=w2n hp ->88<=w2n log ->transaction_storage_directory s tx hp log buf outer rows ->
rollback_history_at s tx hp log outer rows n ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
known_journal_table s tx(table_address outer)rows tab hp ->
ordered_journal_updates body s log ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t top ->(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
exists c,(c=n \/w2n c=w2n n+1) /\rollback_history_at t tx top log outer rows c.
Proof.
intros body M Tx Low Dir(C & Cap & Hist & Ptr & Keys & Inner)T K Good U Run Final Words.
destruct Dir as(_ & _ & _ & Al & H & Fit & Log & Limit & (Row & Jbefore & Members & Pair) & Owned).
pose proof(row_segments_below s hp outer(table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct(classic(memory_globals t=memory_globals s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold heap_ptr_at in H,Final;rewrite G,H in Final;now injection Final);subst top.
exists n;split;[left;reflexivity|split;[rewrite G;exact C|split;[exact Cap|]]].
refine(framed_storage_journal_history s t tx hp hp log outer rows(w2n n) ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia) Cap(N.le_refl _) Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(End:FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity).
{ destruct deleting;[destruct(returning_jdel_count s t hp log n ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit C Run);tauto|exact(returning_jset_count s t hp log n tab ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C T Run)]. }
destruct End as(Count & Room);set(c:=(n+n2w 1)%w).
assert(Number:w2n c=w2n n+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
exists c;split;[right;exact Number|split;[exact Count|split;[lia|]]];rewrite Number.
assert(Tables:journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows)).
{ destruct deleting.
- destruct(returning_jdel_journal_catalog s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as[Bad|(p & z & _ & _ & _ & _ & Done)];tauto.
- destruct(returning_jset_journal_catalog s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as(p & z & _ & _ & _ & _ & Done);exact Done. }
assert(Save:forall r,truncate_row s hp r ->retained_journal_keys s log(w2n n)hp r ->retained_journal_keys t log(w2n n+1)top r).
{ intros r R Past;destruct deleting.
- destruct(journal_delete_keys_at_exit s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run);tauto.
- exact(journal_set_keys_at_exit s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run). }
split.
+ intros i I;destruct(Tables i I)as(q & copied & old & W1 & W2 & W3 & Cases).
exists q,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid & Word);split;[rewrite Dom;exact Valid|].
unfold gas_cell;rewrite Words;[exact Word|]. unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+ split.
* destruct deleting.
-- destruct(returning_jdel_rollback_history s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run);tauto.
-- exact(returning_jset_rollback_history s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run).
* split;[exact(Save outer Row Keys)|]. intros r I;destruct(Inner r I)as(B & Past);split;[exact B|exact(Save r(proj1(Members r I))Past)].
Qed.
End Qz16ec.

Module Qz16ed.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz15b0 Qz16d8 Qz16d9 Qz146c Qz146d Qz146e.
Import Qz3ab Qz138f Qz138d Qz16da Qz1521 Qzc54 Qz1e.
Import Qzdcd Qz1532 Qz16e6 Qzdd3 Qz1540.
Theorem journal_prefix_directory {F}(s t:state 64 F)tx hp next log buf outer rows n:
transaction_storage_directory s tx hp log buf outer rows ->w2n tx+72<=w2n hp ->w2n log+journal_bytes<=w2n tx ->
aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord n) ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp next log ->
transaction_storage_directory t tx next log buf outer rows /\forall a,contained_word tx 72 a ->memory t a=memory s a.
Proof.
intros D TxEnd Lo Al Size G Dom Byte Mem.
pose proof D as(_ & _ & _ & _ & _ & _ & _ & _ & (R & Ord & Rs & _) & _).
assert(Tx:forall a,contained_word tx 72 a ->memory t a=memory s a)by(intros a [L U];apply Mem;[left;lia|lia]).
split;[|exact Tx]. refine(transaction_storage_directory_frame s t tx hp next log buf outer rows D TxEnd ltac:(unfold heap_ptr_at;rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity) Al Size ltac:(intros k [<-|[<-|[<-|[]]]];rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity) Dom Byte _).
intros b len a [(-> & ->)|[Seg|(r & I & Seg)]] Cell;[exact(Tx a Cell)| |].
+ pose proof(row_segments_below s hp outer b len R Seg);pose proof(storage_segment_above_header s hp outer b len R Seg);unfold contained_word in Cell;apply Mem;[left;lia|lia].
+ destruct(Rs r I)as(Rr & _ & Or & _);pose proof(row_segments_below s hp r b len Rr Seg);pose proof(storage_segment_above_header s hp r b len Rr Seg);unfold contained_word in Cell;apply Mem;[left;lia|lia].
Qed.
End Qz16ed.

Module Qz16ee.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz15b0 Qz16d8 Qz16d9 Qz146c Qz146d Qz146e.
Import Qz3ab Qz138f Qz138d Qz16da Qz1521 Qzc54 Qz1e.
Import Qzdcd Qz1532 Qz16e6 Qzdd3 Qz1540.
Lemma journal_prefix_reusable_row {F}(s t:state 64 F)hp next log r:
reusable_instance_ready s hp r ->apart_from(fun b n=>b=log /\n=journal_bytes)r ->
w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp next log ->
reusable_instance_ready t next r.
Proof.
intros(Base & W & Wide & Live) Apart Grow Dom Byte Frame;refine(conj Base(conj W(conj Wide _))).
apply(reusable_contents_frame s t hp next _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a Seg Cell;pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End).
pose proof(Apart log journal_bytes b n(conj eq_refl eq_refl)Seg)as Gap.
apply Frame;unfold contained_word in Cell;unfold segment_apart in Gap;[left;lia|lia].
Qed.
End Qz16ee.

Module Qz16ef.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d.

Import Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Qz1566 Qz1556 Qz1542 Qzf0d Qz8c5 Qzc06.
Import Qz16ba Qz1555 Qz154e Qz16bd.
Import Parameters.
Import Qz16be Qz145e Qz1468 Qz1465 Qz1524 Qz1522 Qz16bf Qze97 Qz679 Qz6a3 Qz17c.
Import Qz16c0 Qzdd2.
Import Qz16c1.
Import Qz1470 Qz16c6 Qz16c8 Qz16c9 Qz16ca Qz16cc Qz1523 Qz16ce.
Import Qzad2 Qzd54.
Import Qz15b0 Qz16d8 Qz16d9 Qz146c Qz146d Qz146e.
Import Qz3ab Qz138f Qz138d Qz16da Qz1521 Qzc54 Qz1e.
Import Qzdcd Qz1532 Qz16e6 Qzdd3 Qz1540.
Import Qz16e7 Qz16ea Qz16ec Qz16ed Qz16ee Qz10bf.
Theorem external_jset_directory {F}(s t:state 64 F)tx hp log buf outer rows n tab addr val ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_storage_directory s tx hp log buf outer rows ->rollback_history_at s tx hp log outer rows n ->
has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->has_word s(strlit "value")val ->
known_journal_table s tx(table_address outer)rows tab hp ->external_rollback_target s tx hp log outer rows ->
ordered_journal_updates(function_body guestFn_jset)s log ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top /\w2n c=w2n n+1 /\transaction_storage_directory t tx top log buf outer rows /\rollback_history_at t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K V Good(r & Target & Ready & Apart)U Run.
unfold has_word in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_ & _ & _ & _ & H & Fit & Log & Limit & _).
destruct(returning_jset_writer_frame _ s s t hp log (table_address r) addr val ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T K V (reached_root _ _)Run)
as(en & fin & rv & next & old & At & Ev & Exit & Cl & Te & Ke & Ve & Al & Size & Room & G & Dom & Byte & Mem).
destruct(journal_prefix_directory s en tx hp next log buf outer rows (old+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir & Words).
assert(Re:reusable_instance_ready en next r).
{ refine(journal_prefix_reusable_row s en hp next log r Ready _ (proj1 Size) Dom Byte Mem).
intros b len c k Own Seg;exact(Apart b len c k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Sep:apart_from(storage_directory_regions tx outer rows)r)by(intros b len c k Own Seg;exact(Apart b len c k(or_introl Own)Seg)).
destruct(setter_frames_storage_directory en fin tx next log buf outer rows r addr val rv Dir Tx ltac:(lia) Re Sep Me Te Ke Ve Ev)as(top & Grow & Done).
pose proof(transaction_directory_same_frame fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & Ht & _).
assert(Word:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal (@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(separated_row_set_word en fin next r addr val rv a Re (proj1(proj2(proj2(proj2(proj2 Dir))))) (proj2 Size) Me Te Ke Ve Ev).
exists tx,72;split;[exact Tx|split;[lia|split;[lia|split;[|exact Cell]]]].
exact(proj1(apart_as_segments _ _)Sep tx 72(or_introl(conj eq_refl eq_refl))). }
destruct(external_journal_history false s t tx hp top log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Ht Word)as(c & Choice & Last).
destruct(returning_jset_count s t hp log n(table_address r)ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit(proj1 Hist)T Run)as(N & Bound).
pose proof(proj1 Last)as C;rewrite N in C;injection C as <-.
assert(Both:w2n hp<=w2n top)by lia.
exists top,(n+n2w 1)%w;refine(conj Both(conj _(conj Dt Last))).
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qz16ef.

Module Qz16f0.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.

Import Qz145e Qz679 Qz6a3.
Import Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b9 Qz167d Qz156a Qzc08 Qz670 Qz1321 Qze99 Qzdd3 Qzdcd Qzefe Qz1e Qz1ba Qzd52 Qz1386 Qze97 Qz18.
Local Opaque guest_table guestAst evaluate.
(* The write frame of a returning jset into a runtime group row r: the bs/tx/msg records and every other group row are kept. *)
Theorem jset_group_frame {F} root(start s t:state 64 F)(r:table_instance) key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(L++(old++fresh)++warm) /\table_address q<>table_address r /\instance_segments q b len) ->
contained_word b len x ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(returning_jset_writer_frame root start s t hp log(table_address r)key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
set(G:=L++(old++fresh)++warm)in *.
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,instance_segments q c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->instance_segments q c k ->contained_word c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1 & L2 & L3).
pose proof(proj2(proj1 Gr q I)log journal_bytes c k Ol Sg)as Sp.
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Gen:reusable_instance_group en next owns G).
{ apply(runtime_group_data_frame s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Bds:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]];
[apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity|apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity|apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity|exact(Rq q I b len Sg)]. }
assert(ApX:apart_from(fun c k=>c=b /\k=len)r).
{ intros c k c0 k0[-> ->]Sr.
destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sg)]]].
- exact(proj2(proj1 Gr r Ir)bs 80 c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)tx 72 c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)fence(w2n first-w2n fence)c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity)Sr).
- exact(proj2 Gr r q Ir I(fun E=>Nq(eq_sym E))b len c0 k0 Sg Sr). }
pose proof(proj1(apart_as_segments _ _)ApX b len(conj eq_refl eq_refl))as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1 & L2 & L3).
exact(reusable_set_segment en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]];[apply Jf;unfold contained_word in Cell;lia..|exact(SegKeep q b len x I Sg Cell)]. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
Import Qz16ef Qz1540 Qz16ea Qz154e Qz1566 Qz1551 Qz1556 Qz1524 Qz1466.
Lemma jt_registry {F}(s:state 64 F)tx log address xs ys count:
(forall ptr,registered_storage_table xs ptr ->registered_storage_table ys ptr) ->
journal_targets s log count(known_journal_table s tx address xs) ->journal_targets s log count(known_journal_table s tx address ys).
Proof.
intros Registry H i I;destruct(H i I)as(tab & k & v & W & K & V & Cases).
exists tab,k,v;refine(conj W(conj K(conj V _)));destruct Cases as[Slot|[E|Row]];[left;exact Slot|right;left;exact E|right;right;now apply Registry].
Qed.
(* rollback_live across a jset into the code owner table (tx slot 48): runtime tables and inner rows by rt_member_replace3 with the
   jset frame and the relocated owner row; directory and journal history by external_jset_directory; owner history by jset_hist_actual. *)
End Qz16f0.

Module Qz16f1.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz1679 Qz167d Qz167f Qz1680 Qz8f.
Local Opaque guest_table guestAst evaluate.
Lemma restore_lookup {F}(u:state 64 F) args b ls rt:code u=guest_table ->Qz81.entry_call u(strlit "state_restore")args b ls rt ->
b=function_body guestFn_state_restore.
Proof.
intros C(vs & _ & Lk & _).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c end;[injection Lk as <- _ _;reflexivity|discriminate Lk].
Qed.
(* Any state_restore call made at a rollback_live state meets the builder caller obligation (sites a, b and c alike). *)


(* A returning state_restore call keeps rollback_live, whatever its snapshot argument. *)


Import Qzddd.
(* Steps that keep memory and the table and journal globals keep rollback_live (e.g. assignments to ev or cur_cont). *)
Theorem rollback_live_keys {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(rn0 & pr0 & L0 & N0 & C0 & D0 & T0 & R & O0).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
apply(rollback_live_heap x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
End Qz16f1.

Module Qz16f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz81 Qze1 Qz54 Qz3 Qz5 Qzdf Qz8f Qz173 Qz36d Qz8aa Qz1c6 Qzf0 Qz1 Qz18 Qz51 Qz50 Qz4a Qze3 Qz8b1 Qz8b0 Qzdc2 Qz8b2 Qz8af Qz899.
Open Scope N_scope.
Import Parameters.
Import Qz54 Qz55 Qz81 Qz479 Qz60c Qz477 Qz473.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
(* A call with an exception handler preserves P when the callee does and the handler phrase does. *)
Lemma preserves_handled_call f args tag key h:tag=strlit "EvmErr" ->
preserves_invocation root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
preserves_phrase root start P h ->preserves_phrase root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(same u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(same u z eq_refl Before) end.
Qed.
End Handled.
End Qz16f2.

Module Qz16f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze7a Qz8c Qz2ac Qz31e Qz5 Qz3 Qze68 Qzea0 Qz16f2 Qz46c Qz479 Qz60c Qz4f5 Qz55 Qz54 Qz473 Qz477 Qze3 Qz1e Qz18 Qz81.
Open Scope N_scope.
Definition finish_names:=List.map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt";
"rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"stack_push";"incorporate_child_on_success";
"memcpy";"scratch_release";"frame_mem_release";"pc_add";"frame_exception"].
Definition finish_allow f:=List.existsb(fun g=>bool_decide(f=g))finish_names.
Definition base_leaf:=arithmetic_read_only(arithmetic_reader 5).
Definition ev_store(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "ev")|_=>false end.
Definition handler_leaf p:=base_leaf p ||ev_store p.
Definition finish_test(handler:prog 64->bool)(p:prog 64):bool:=match p with
|Assign Global k _=>bool_decide(k=strlit "ev") ||bool_decide(k=strlit "cur_cont")
|panLang.Return _=>true
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
invariant_check handler(writes_or_reads finish_allow)h
|_=>base_leaf p end.


Definition return_value(dv:exp 64)(offset:N):bool:=match dv with
|Var Global key=>(offset=?120) &&bool_decide(key=strlit "evm_empty")
|Const w=>(offset=?128) &&(w2n w=?0)
|_=>false end.
Definition return_store(p:prog 64):bool:=match p with
|panLang.Store de dv=>match ev_offset de with Some k=>return_value dv(w2n k)|None=>false end
|_=>false end.
Definition return_handler p:=base_leaf p ||return_store p.
Example return_finish_checked:invariant_check(finish_test return_handler)(writes_or_reads finish_allow)(function_body guestFn_finish_child)=true.
Proof. vm_compute;reflexivity. Qed.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Lemma finish_test_cases handler p:finish_test handler p=true ->base_leaf p=true \/
(exists k e,p=Assign Global k e /\(k=strlit "ev" \/k=strlit "cur_cont")) \/(exists e,p=panLang.Return e) \/
exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args /\tag=strlit "EvmErr" /\f=strlit "create_finish" /\
invariant_check handler(writes_or_reads finish_allow)h=true.
Proof.
intros L;destruct p;cbn[finish_test]in L;try(left;exact L).
- destruct v;[left;exact L|right;left;lazymatch goal with |-context[Assign Global ?k ?e]=>exists k,e end;split;[reflexivity|]].
apply orb_true_iff in L as[L|L];apply bool_decide_spec in L;[left|right];exact L.
- destruct o as[[[dst|] [[tag [key h]]|]]|];try(left;exact L).
apply andb_true_iff in L as(L & C);apply andb_true_iff in L as(T & Fc);apply bool_decide_spec in T,Fc.
right;right;right;exists tag,key,h,m,l;auto.
Qed.




Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis mapped_start:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->preserves_phrase root start P(Assign Global k e).
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->preserves_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.

Local Lemma reader_sound p:base_leaf p=true ->preserves_phrase root start P p.
Proof.
intros Read x r z At L E _.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ mapped_start At))E).
Qed.

Local Lemma handle_sound p:return_handler p=true ->preserves_phrase root start P p.
Proof.
intros H;apply orb_true_iff in H as[H|H];[exact(reader_sound p H)|].
destruct p;cbn[return_store]in H;try discriminate H;now apply store.
Qed.

Theorem finish_child_effects:preserves_phrase root start P(function_body guestFn_finish_child).
Proof.
refine(checked_leaf_effects root start P transfer (finish_test return_handler) _ finish_allow calls mapped_start _ return_finish_checked).
intros p Test;destruct(finish_test_cases return_handler p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(reader_sound p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L) end.
- subst tag;apply(preserves_handled_call root start P framed);[reflexivity| |].
+ apply calls;[reflexivity|cbn;split;reflexivity].
+ exact(checked_leaf_effects root start P transfer return_handler handle_sound finish_allow calls mapped_start h H).
Qed.
End Effects.
End Qz16f3.

Module Qz16f4.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz16f2 Qz60c Qz4f5 Qze68 Qzea0 Qz46c Qz5f3 Qz365 Qz478 Qz477 Qz473 Qz479 Qz55 Qz1262 Qz17a Qzddd Qz159.
(* Reflected decomposition of finish_child: residual callees and leaves. *)

Definition finish_names := Qz16f3.finish_names.
Definition finish_allow := Qz16f3.finish_allow.
Definition base_leaf := Qz16f3.base_leaf.
Definition ev_store := Qz16f3.ev_store.
Definition handler_leaf := Qz16f3.handler_leaf.








Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section FinishChild.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Lemma live_transfer(x y:state 64 F):memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros E D B L;apply(rollback_live_keys x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Hypothesis mapped_start:mapped start.
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
(* Explicit ev placement at the two EvmErr-handler stores: they miss every word below heap_limit. *)
Hypothesis placed:forall de dv(s:state 64 F) dst v,ev_store(panLang.Store de dv)=true ->reached root start(panLang.Store de dv)s ->P s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall y,w2n y+8<=w2n heap_limit ->misses_words y dst(flatten v).






(* finish_child and its catch keep rollback_live, given the residual callees and the ev placement of the handler stores. *)


End FinishChild.
End Qz16f4.

Module Qz16f5.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4 Qze89 Qz479 Qz473.
Local Opaque guest_table guestAst evaluate.
Example restore_quiet:evm_quiet_fn(strlit "state_restore")=true.
Proof. vm_compute;reflexivity. Qed.
(* The finish_child callee state_restore preserves rollback_live at every reached call site. *)


Import Qz150a Qz60c Qz4f5 Qze68 Qzea0 Qz477 Qz55 Qz17a Qz18.


Definition no_calls(_:funname):=false.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
(* A callee made only of reads, ev-field stores and scratch/frame-memory pointer assignments keeps rollback_live,
   given that its ev stores miss every word below heap_limit (explicit frame placement). *)


Import Qz1262 Qzddd Qz159.
(* A store whose every target misses the words below heap_limit keeps rollback_live. *)












(* frame_exception keeps rollback_live, given placement for every frame-field store it (or its callees) reaches. *)


Import Qze67 Qze6d Qze6e Qz4c4 Qz4c0 Qze66 ProtectedGlobal Qz4a Qzd4.
Definition live_keys:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"].
(* Steps that keep the live keys and every word below scratchStart keep rollback_live. *)




(* stack_push keeps rollback_live under the operand-stack placement facts used for the message tables. *)






Import Qz100c Qze1.


(* memcpy keeps rollback_live when its destination lies at or above scratchStart (explicit destination provenance). *)








(* Callees made of reads, frame-field stores, Raise and Return keep rollback_live, given placement of their frame stores. *)






(* incorporate_child_on_success reduces to its log_append and htab_union_into invocations, given frame-store placement. *)
End Qz16f5.

Module Qz16f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz101f Qz101b Qz100f Qz100d Qz101e Qzfbb Qz1c6 Qz97d Qz2b5.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A word store to ev+k (k+8<=232) misses every word below scratchStart. *)


(* set_retdata keeps every word below the entry heap pointer that the current return-data buffer [rd,rd+cp) misses:
   its stores hit ev+144/152/216, a fresh alloc block lies at or above the heap pointer, and the buffer is the explicit premise. *)




Definition heap_grown {F}(s:state 64 F)(hp:word 64):=exists stop,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord stop) /\
aligned 3 stop /\w2n hp<=w2n stop /\w2n stop<=w2n heap_limit.
(* set_retdata only grows the heap pointer (by its alloc), keeping it aligned and below heap_limit. *)


Import Qz670 Qz1386 Qzd52 Qz1ba Qze97 Qz167d Qz16b4 Qz16f5 Qz1321 Qze99 Qz159.
(* Every footprint word lies below the heap pointer. *)






(* set_retdata keeps rollback_live, given that the current return-data buffer [rd,rd+cp) misses the rollback footprint. *)
End Qz16f6.

Module Qz16f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz101f Qz16f6 Qz16f5 Qz16f4 Qz167d Qz16b4 Qz16b5 Qze89 Qz150a Qz60c Qz4f5 Qze68 Qzea0 Qz479 Qz473 Qz18 Qz17a Qz1ba Qzd52 Qzddd Qz4f Qz100c Qze1 ProtectedGlobal Qz1386.
Local Opaque guest_table guestAst evaluate.
Section Create.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Ms:mapped start.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Example create_facts:evm_quiet_fn(strlit "alloc")=true /\evm_quiet_fn(strlit "memcpy")=true /\
FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
(* alloc only moves the heap pointer forward. *)


(* memcpy into a block that is explicitly apart from the witness footprint (e.g. a fresh alloc block). *)


End Create.






Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
(* create_finish reduces to its set_code invocation, given the gas-charge frame placement and the copy-target separation. *)


Import Qz1262.
(* A store whose target misses the witness footprint keeps rollback_live. *)










(* set_code reduces to its writer invocations (keccak256, get_account, acct_copy, jset, modify_state_commit), given that its
   stores through local pointers (into fresh blocks) miss the witness footprint. *)


(* Generic reduction: a callee whose body passes the reflected check with read/Return/Raise leaves keeps rollback_live,
   given the invocations of its allowed callees inside its activation. *)






(* acct_copy: a fresh 56-byte block filled by memcpy, given the copy target misses the witness footprint. *)
End Qz16f7.

Module Qz16f8.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac.
Import Qz1382 Qz54.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.

Import Qz145e Qz679 Qz6a3.
Import Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.

Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qz11b8.
Import Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b8 Qzebc Qzeed Qz12cb Qz11ab Qz1665 Qz1675 Qzdcd Qz1388 Qz16f0 Qz16f7 Qz167d Qz16b9 Qz156a Qzc08 Qz670 Qz1321 Qz16ef Qz1540 Qz16ea Qz154e Qz1566 Qz1551 Qz1556 Qz1524 Qz1466 Qzdd3 Qze97 Qze89 Qz150a Qz60c Qz4f5 Qze68 Qz479 Qz473 Qz18 Qz1ba Qzd52 Qz1386 Qz184.
Local Opaque guest_table guestAst evaluate.
(* jset into any owner slot table (tx+16 account, tx+48 code, tx+64). *)


(* jset into an owner slot with the relocation derived from the inner set (owner_reloc), so no Reloc premise. *)


Section Commit.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Entry facts for an owner-slot jset at its call: the slot, and the premises of jset_slot_live. *)














(* modify_state_commit: set_account (an owner-slot jset at tx+16) and, for an empty account, destroy_account (explicit). *)


End Commit.
End Qz16f8.

Module Qz16f9.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.

Import Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1671 Qz1672.
Import Qz1673 Qz1570 Qz1666 Qz66e.
Import Qz1674.
Import Qz16b8 Qz1675 Qz1677 Qz1533 Qz1531 Qz1663 Qz1382.
Local Opaque guest_table guestAst evaluate.
(* jdel_hist / jdel_hist_actual carrying an arbitrary state property Q through the published htab_del. *)




Import Qz16b9 Qz16b6 Qz16b5 Qzc08 Qzebc.
(* The runtime group with no member replaced: kept segments and a raised heap keep the layout and inner_extended. *)


Import Qz16e5 Qze9a Qz1522 Qzeed Qz138b Qz167d Qz16f8 Qz16f0 Qz154e Qz11ab Qz12cb.
Example jdel_bs_keeps:forallb(Qz17c.entry_ok(strlit "bs")jn_family)(functions guestAst) && Qz17c.keeps_key(strlit "bs")jn_family(function_body guestFn_jdel)=true.
Proof. vm_compute;reflexivity. Qed.
(* A journaled delete on the storage directory keeps rollback_live, given the directory's placement against the runtime group
   and fixed records, the ordered journal updates, and the owner history across the published htab_del. *)
End Qz16f9.

Module Qz16fa.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz54.
Import Qz1321 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.

Import Qz8c5 Qzc0c Qz184 Qzef0 Qzdcb.
Import Qz156b Qz1569 Qz156c Qz378.
Import Qz156e Qz1378 Qz153e Qzed5 Qz11b8.

Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1671 Qz1672.
Import Qz1673 Qz1570 Qz1666 Qz66e.
Import Qz1674.
Import Qz16b8 Qz1675 Qz1677 Qz1533 Qz1531 Qz1663 Qz1382.
Import Qz16b9 Qz16b6 Qz16b5 Qzc08 Qzebc.
Import Qz16e5 Qze9a Qz1522 Qzeed Qz138b Qz167d Qz16f8 Qz16f0 Qz154e Qz11ab Qz12cb.
Import Qz16f9 Qz1665 Qz1678 Qzeb3 Qze9f.
Local Opaque guest_table guestAst evaluate.
(* The transaction record's tables at offsets 16, 24, 32, 48, 64 are fresh rows with pairwise distinct addresses. *)
Lemma tx_dir_rows {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f16 f24 f32 f48 f64,List.In f16 fresh /\List.In f24 fresh /\List.In f32 fresh /\List.In f48 fresh /\List.In f64 fresh /\
gas_cell s tx 16=Word(table_address f16) /\gas_cell s tx 24=Word(table_address f24) /\gas_cell s tx 32=Word(table_address f32) /\
gas_cell s tx 48=Word(table_address f48) /\gas_cell s tx 64=Word(table_address f64) /\
List.NoDup[table_address f16;table_address f24;table_address f32;table_address f48;table_address f64].
Proof.
intros Lay;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tl & _ & _ & ND & _).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(nodup_app_inv _ _ ND)as(ND1 & _);destruct(nodup_app_inv _ _ ND1)as(_ & Nf).
cbn[List.map]in Nf.
exists y1,y2,y3,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R2))|split;[exact(proj2(proj1 R3))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]]]].
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst;
inversion Nf6 as[|a6 l6 N6 Nf7];subst.
repeat constructor;cbn;intro H;repeat destruct H as[H|H];try contradiction;
first[solve[apply N1;rewrite<-H;cbn;tauto]|solve[apply N2;rewrite<-H;cbn;tauto]|solve[apply N3;rewrite<-H;cbn;tauto]|solve[apply N5;rewrite<-H;cbn;tauto]].
Qed.
(* A tx-record table at a slot (16..64) that is ready is the corresponding fresh row. *)
Lemma tx_slot_in_items {F}(w:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
runtime_lookup_layout w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In off[16;24;32;48;64] ->gas_cell w tx off=Word(table_address r0) ->reusable_instance_ready w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
destruct(tx_dir_rows w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & _).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];
[rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S24 in S;pose proof(Fi f24 I24)as If|rewrite S32 in S;pose proof(Fi f32 I32)as If
|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];
injection S as E;rewrite(reusable_address_unique w hp hp r0 _ Rd(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
(* jdel_hist_gen / jdel_hist_actual_gen with the journal-not-full fact passed to the delete step. *)
Theorem jdel_hist_gen2 {F}(Q:state 64 F->Prop)(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n nj<journal_capacity ->
(exists top z fin,evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\
(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n nj)hp outer ->retained_journal_keys z log(w2n nj+1)top outer) /\
journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\
code z=guest_table /\has_word z(strlit "t")tab /\has_word z(strlit "key")key) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,w2n nj<journal_capacity ->journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After Ncap(top & z & fin & Ev & Frame & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & Cz & Tz & Kz) QEq DelStep.
pose proof Rs as(hq & _ & _ & _ & Hq & Al & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ refine(runtime_tables_across_journal s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold publish_delete in Ev.
destruct(returning_sequence(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1 & A1 & Rest).
destruct(assign_jn z z1 nj Nz A1)as(Fz1 & Lz1 & Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m & Em & Er).
destruct(ordinary_call_exit _ _ z1 m None Em Logic.I)as(vs & p & ls & rt & v & u & Args & Lk & Run2 & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold has_word in Tz,Kz;rewrite Tz,Kz in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite Cz1,Cz,hdel_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "t",One);(strlit "key",One)],[ValWord tab;ValWord key]))(dec_clock z1))in *.
assert(FrEn:state_frame en=state_frame(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+journal_bytes<=w2n tx)by exact After.
assert(OHen:owner_hist en tx log).
{ refine(owner_hist_at_entry s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(state_frame en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:has_word en(strlit "t")tab)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:has_word en(strlit "key")key)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(del_keeps_jn en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:journal_older_frame s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,heap_ptr_at en top0 /\aligned 3 top0 /\w2n hp<=w2n top0<=w2n heap_limit).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(state_frame en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(DelStep en u v Ncap OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Run2 Cu)as Qu.
destruct(ret_const _ _ _ _ Er)as(Mu & Gu & Du & Bu & _).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem jdel_hist_actual_gen2 {F}(Q:state 64 F->Prop) root(start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
mapped start ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->heap_ptr_at s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->Q s ->
(forall(en u:state 64 F)v,w2n nj<journal_capacity ->journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K At Run Before After QEq Qs DelStep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(jdel_records_with_arguments root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as[Same|(top & z & fin & Site & Ev & Frame & Ncap & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & PA)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exact(QEq s t(f_equal fst Same)(f_equal snd Same)Dt Bt Qs).
- apply(jdel_hist_gen2 Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret Rs OH Ms Hs Cn Fit Before After Ncap);[|exact QEq|exact DelStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold has_word in *;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)).
exact(conj T K).
Qed.
Import Qz16e5 Qze9a Qz1522 Qzeed Qz138b Qz167d Qz16f8 Qz16f0 Qz154e Qz11ab Qz12cb Qz16b9 Qz16b6 Qzebc.
Lemma w2n_add_small(a:word 64) k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intros B;rewrite<-(n2w_w2n a)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;exact B. Qed.
(* A journaled delete on the storage directory (the transaction table at tx+32, itself a runtime row) keeps rollback_live.
   Only the directory's tx+72 bound and the ordered journal updates remain; the owner history across the delete is derived. *)
End Qz16fa.

Module Qz16fb.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2.

Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b9 Qz16b6 Qz156a Qz670 Qz1321 Qze99 Qzebc Qz11ab Qz1386 Qze97 Qz1ba Qzd52 Qz18 Qzf79.
Import Qz16b7.
Import Qz16fa Qz167a Qz16b8 Qz16b5 Qz167d Qzc08 Qz12cb Qzeed Qzefe.
Local Opaque guest_table guestAst evaluate.
(* The unjournaled storage-destruction marks table at tx+24 keeps its linked shape (a truncate row at the current heap). *)
Definition marks_row {F}(s:state 64 F)(tx:word 64):=forall hp,heap_ptr_at s hp ->exists r,gas_cell s tx 24=Word(table_address r) /\truncate_row s hp r.






(* Frame: the marks row survives when the tx record and the marks row's segments are kept and the heap only grows. *)


(* Every writer that keeps the witness footprint keeps the marks row. *)


(* The marks setter itself: htab_set on the marks table keeps the marks row (owner_reloc gives the relocated truncate row). *)


(* Writers that change one group row r0 other than the marks table keep the marks row through their group frame
   (the frame shape of rt_member_replace3 for the layout at hand). *)
End Qz16fb.

Module Qz16fc.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2.

Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b9 Qz16b6 Qz156a Qz670 Qz1321 Qze99 Qzebc Qz11ab Qz1386 Qze97 Qz1ba Qzd52 Qz18 Qzf79.
Import Qz16b7.
Import Qz16fa Qz167a Qz16b8 Qz16b5 Qz167d Qzc08 Qz12cb Qzeed Qzefe.
Import Qz16fb.
Local Opaque guest_table guestAst evaluate.
(* Selected unjournaled setter targets keep their linked shape: bs+72 (account index / pre-state reads), tx+24 (marks),
   msg+152 and msg+160 (warm access tables). *)
Definition linked_slot {F}(s:state 64 F)(base:word 64)(off:N):=forall hp,heap_ptr_at s hp ->exists r,gas_cell s base off=Word(table_address r) /\truncate_row s hp r.
Definition linked_rows {F}(s:state 64 F)(bs tx msg:word 64):=linked_slot s bs 72 /\linked_slot s tx 24 /\linked_slot s msg 152 /\linked_slot s msg 160.


Lemma bs72_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
gas_cell s bs 72=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Gr & _).
unfold block_rows in Bl.
inversion Bl as[|a0 y0 l0 m0 R0 B1];subst;inversion B1 as[|a1 y1 l1 m1 R1 B2];subst;inversion B2 as[|a2 y2 l2 m2 R2 B3];subst;
inversion B3 as[|a3 y3 l3 m3 R3 B4];subst;inversion B4 as[|a4 y4 l4 m4 R4 B5];subst;inversion B5 as[|a5 y5 l5 m5 R5 B6];subst;
inversion B6 as[|a6 y6 l6 m6 R6 B7];subst;inversion B7;subst.
assert(I6:List.In y6((y0::y1::y2::y3::y4::y5::[y6]++fresh)++warm))by(cbn;tauto).
pose proof(proj2(proj1 R6))as S6;change(gas_cell s bs 72=Word(table_address y6))in S6;rewrite S6 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y6 Rd(proj1(proj1 Gr y6 I6))(eq_sym E0));exact I6.
Qed.
Lemma msg_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[152;160] ->
gas_cell s msg off=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay Io S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & Gr & _).
unfold message_access_rows in Wl.
inversion Wl as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
assert(I0:List.In y0((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
assert(I1:List.In y1((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
cbn[List.In]in Io;destruct Io as[<-|[<-|[]]].
- pose proof(proj2(proj1 R0))as S0;change(gas_cell s msg 152=Word(table_address y0))in S0;rewrite S0 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y0 Rd(proj1(proj1 Gr y0 I0))(eq_sym E0));exact I0.
- pose proof(proj2(proj1 R1))as S1;change(gas_cell s msg 160=Word(table_address y1))in S1;rewrite S1 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y1 Rd(proj1(proj1 Gr y1 I1))(eq_sym E0));exact I1.
Qed.
(* The four slots: their tables are runtime items. *)
Definition linked_slots(bs tx msg:word 64):list(word 64*N*N):=[(bs,72,80);(tx,24,72);(msg,152,176);(msg,160,176)].
Lemma linked_slot_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm base off len r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In(base,off,len)(linked_slots bs tx msg) ->
gas_cell s base off=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;cbn[linked_slots List.In]in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <- <-.
- exact(bs72_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0 Lay S Rd).
- exact(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 24 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(msg_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 152 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(msg_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 160 r0 Lay ltac:(cbn;tauto)S Rd).
Qed.


(* Frame for one slot: its record cell and its row's segments kept, heap grown. *)
Theorem linked_slot_keep {F}(s t:state 64 F) base off len hp stop:linked_slot s base off ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->off+8<=len ->w2n base+len<dimword 64 ->
(forall a,contained_word base len a ->memory t a=memory s a) ->
(forall r b l a,gas_cell s base off=Word(table_address r) ->truncate_row s hp r ->instance_segments r b l ->contained_word b l a ->memory t a=memory s a) ->
linked_slot t base off.
Proof.
intros Ls H Pt Le D B Lo Fit Kb Kr hq Hq.
pose proof(heap_fold t stop hq Pt Hq)as Eq;subst hq.
destruct(Ls hp H)as(r & S & Tr);exists r;split.
- unfold gas_cell in *;rewrite Kb;[exact S|].
unfold contained_word;rewrite(w2n_add_small base off ltac:(lia));lia.
- apply(truncate_row_raise_bound t hp stop r);[|exact Le].
apply(truncate_row_segments s t hp r Tr D B);intros b l cell Sg C;exact(Kr r b l cell S Tr Sg C).
Qed.
(* Every writer that keeps the witness footprint keeps all linked slots. *)


(* htab_set on any runtime row r keeps every linked slot: r's own slot through owner_reloc, the others through the set frame. *)
End Qz16fc.

Module Qz16fd.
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
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz16b5 Qz16b4 Qz167b Qz167d Qz1674 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd Qz1321 Qze99.
Import Qz16b6 Qz16b7 Qz16f9 Qz16fa Qz16fc Qzc0d.
Local Opaque guest_table guestAst evaluate.
(* rollback_live with its witnesses explicit: the same rn, prior, L and runtime layout can be shared with further facts. *)
Definition rollback_live_w {F}(s:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm:=
FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory s tx floor log kbuf address prior(w2n rn) /\
journal_targets s log(w2n rn)(known_journal_table s tx address prior) /\
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\owner_hist s tx log /\
inner_extended s bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p).




(* The witness regions: fixed records and the segments of the witness's runtime group. *)
Definition witness_regions(bs tx log fence first:word 64)(G:list table_instance)(b:word 64)(len:N):=
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/(b=log /\len=journal_bytes) \/exists q,List.In q G /\instance_segments q b len.
(* rollback_live together with the witness storage cache, separated from the regions of the SAME witness. *)




(* rt_group_keep with the rebuilt layout explicit. *)
Theorem rt_group_keep_w {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->table_address q<>table_address m) ->
heap_ptr_at fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\instance_segments q b len) ->contained_word b len x ->memory fin x=memory en x) ->
runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm /\
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Pst Alt Span Gbs Gts Dfin Bfin Keep.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Gall:reusable_instance_group fin stop owns(inners++items)).
{ apply(runtime_group_data_frame en fin hp stop owns(inners++items)Gen(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I Seg)))))Cell). }
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word in *;lia. }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(represents_block_row fin bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(represents_block_row fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(represents_block_row fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(layout_rebuild2 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts Bo To Wo).
- apply(group_sub fin stop owns(inners++items));[|exact Gall].
intros x I;apply in_or_app;right;exact I.
- exact ND. }
split;[exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready fin stop x).
{ intros x I;exact(proj1(proj1 Gall x(in_or_app _ _ _(or_intror I)))). }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique fin bs _ stop stop o2 _ Bo2 Bo);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique fin tx _ stop stop f2 _ To2 To);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique fin msg _ stop stop w2 _ Wo2 Wo);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gall|exact Ne].
Qed.
Section AFootW.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,registered_storage_table rws ptr <->registered_storage_table prior ptr) ->
table_address outer=address ->transaction_storage_directory s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Lemma jcell_afootW(i:word 64) off:w2n i<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off.
Proof.
intros I Fit O;destruct(journal_slot_range log i I Fit)as(Ps & Es);unfold gas_cell;apply Keep;right;right;right.
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma txcell_afootW off:w2n tx+72<dimword 64 ->off+8<=72 ->gas_cell t tx off=gas_cell s tx off.
Proof. intros Fit O;unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. Qed.
Lemma rjk_afootW c r:retained_journal_keys s log c hp r ->c<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
retained_journal_keys t log c stop r.
Proof.
intros K Cap Fit i I C0;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0.
destruct(K i I C0)as(key & K8 & st & A1 & A2 & B1 & B2 & Sep).
exists key;split;[rewrite(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia));exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
(* rollback_live survives any step that keeps its footprint, the journal and table globals, and only grows the heap. *)
Theorem rollback_live_assemble_w rn o2 f2 w2:
FLOOKUP(globals s)journal_key=Some(ValWord rn) ->w2n rn<=journal_capacity ->
full_journal_directory s tx floor log kbuf address prior(w2n rn) ->
journal_targets s log(w2n rn)(known_journal_table s tx address prior) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop o2 f2 w2 ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live_w t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop o2 f2 w2.
Proof.
intros N Cap D T R O Cv Ry Ey Kj Kl Kc Gbs Gts Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxFit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Ny:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
assert(Oy:owner_hist t tx log).
{ apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)O Pt(proj1 Span)Ny Dom Byt).
- intros off r0 Io Gc T0 b len x Seg Cell;exact(KeepO off r0 b len x Io Gc T0 Seg Cell).
- intros o0 Oo;exact(txcell_afootW o0 TxFit Oo).
- intros i o0 I Oo;apply jcell_afootW;[lia|exact Fit|destruct Oo as[-> | ->];lia]. }
refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold s hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(transaction_storage_directory_frame s t tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Gts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- apply Keep;right;left;exact Cw.
-- exact(KeepD outer rws outer b n0 a Reg Id Dir(or_introl eq_refl)Seg Cw).
-- exact(KeepD outer rws r b n0 a Reg Id Dir(or_intror Ir)Seg Cw).
+ intros i I C0 C16.
rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0;rewrite(jcell_afootW i 16 ltac:(lia)Fit ltac:(lia))in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia));exact P24.
+ exact(rjk_afootW _ outer Keys Cap Fit).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(rjk_afootW _ r Rk Cap Fit)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia)).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
rewrite(txcell_afootW off TxFit ltac:(lia));exact Gc.
Qed.
End AFootW.
End Qz16fd.

Module Qz16fe.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz16fd Qz167a Qz156b Qz1566 Qz1321 Qze97 Qzd57 Qzd5d Qzd5e Qzd62 Qzd65 Qzc08 Qz1ba Qzd52 Qz1551 Qze48 Qz158 Qzd4 Qz8c.
Import ListNotations.
Open Scope N_scope.

Theorem rollback_empty_directory_entry {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
full_journal_directory s tx floor log kbuf address [] 0 ->
(forall off,List.In off[16;48;64] ->exists tab,gas_cell s tx off=Word tab /\root_known_empty s tab) ->
rollback_live_w s bs pl rows count bo arr tx floor log kbuf address builder msg fence first (n2w 0) [] [] hp old fresh warm.
Proof.
intros Lay Count Directory Empty.
assert(Own:message_table_regions bs pl rows count bo arr tx log builder fence first log journal_bytes).
{ unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity. }
assert(History:=owner_hist_init s bs pl rows count bo arr tx log builder msg fence first (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))) Own Count Empty).
unfold rollback_live_w;change(w2n(n2w 0:word 64))with 0.
refine(conj Count(conj (N.le_0_l _)(conj Directory(conj (journal_targets_empty _ _ _)(conj Lay(conj History _)))))).
split.
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _);exact Group.
- intros p(q & Bad & _);contradiction.
Qed.
End Qz16fe.

Module Qz16ff.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz16fd Qz167a Qz156b Qz1566 Qz1321 Qze97 Qzd57 Qzd5d Qzd5e Qzd62 Qzd65 Qzc08 Qz1ba Qzd52 Qz1551 Qze48 Qz158 Qzd4 Qz8c.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import Qz16fe Qz1471 Qz6a5 Qzd60 Qz8c5 Qz6aa Qz184 Qzc06 Qz378 Qzebc Qzc0c Qz154a Qz1466 Qz1524 Qz1522 Qz4f.

Theorem rollback_empty_message_entry {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
active_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n log+journal_bytes<=w2n address ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 32=Word address ->leaf_table_slot s address 24(n2w 0) ->
(forall off,List.In off[16;48;64] ->exists tab,gas_cell s tx off=Word tab /\root_known_empty s tab) ->
exists hp old fresh warm,rollback_live_w s bs pl rows count bo arr tx floor log kbuf address builder msg fence first (n2w 0) [] [] hp old fresh warm.
Proof.
intros Active Base Floor Address Count Journal Cap Addr Zero Owners.
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(leaf_table_slot s tx 32(table_address outer))in Slot.
assert(address=table_address outer)by(rewrite (proj2 Slot)in Addr;now injection Addr);subst address.
destruct(empty_storage_registry s hp outer (proj1(proj1 Group outer I)) Zero)as(Row & Empty & Terminal).
assert(Dir:transaction_storage_directory s tx hp log kbuf outer []).
{ refine(conj Ts(conj Slot(conj _ (conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r []|intros r q []]. }
exists hp,old,fresh,warm;refine(rollback_empty_directory_entry s bs pl rows count bo arr tx floor log kbuf (table_address outer) builder msg fence first hp old fresh warm _ Count _ Owners).
- exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(seed_runtime_group s hp _ _ Group)(conj ND Bounds))))))))))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _ (conj eq_refl(conj Dir(conj _ (conj _ _))))));[lia|intros i Lt;lia|apply retained_keys_empty|intros r []].
Qed.
End Qz16ff.
