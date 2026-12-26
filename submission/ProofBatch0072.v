From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0012 ProofBatch0004 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0005 ProofBatch0066 ProofBatch0011 ProofBatch0001 ProofBatch0009 ProofBatch0021 ProofBatch0029 ProofBatch0018 ProofBatch0013 ProofBatch0030 ProofBatch0043 ProofBatch0060 ProofBatch0067 ProofBatch0068 ProofBatch0070 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0037 ProofBatch0059 ProofBatch0038 ProofBatch0042 ProofBatch0069 ProofBatch0008 ProofBatch0058 ProofBatch0028 ProofBatch0033 ProofBatch0003 ProofBatch0007 ProofBatch0054 ProofBatch0051 ProofBatch0024 ProofBatch0023 ProofBatch0016 ProofBatch0015 ProofBatch0045 ProofBatch0026 ProofBatch0046 ProofBatch0036 ProofBatch0052 ProofBatch0053 ProofBatch0063 ProofBatch0034 ProofBatch0010 ProofBatch0031 ProofBatch0025 ProofBatch0032 ProofBatch0035 ProofBatch0039 ProofBatch0049 ProofBatch0050 ProofBatch0040 ProofBatch0027 ProofBatch0041 ProofBatch0065 ProofBatch0056 ProofBatch0048 ProofBatch0019 ProofBatch0061 ProofBatch0064.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
From Galette.cakeml.semantics Require ast.

Module Qz1680.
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
Import Parameters SourceSemantics.

Import Parameters.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

(* The cells the bal_idx_stor setter must keep: the protected storage regions and the accounts table. *)
Definition index_owns rows(R X:word 64->N->Prop)acc ks ns ord half(b:word 64)n:=
prot_regions rows R X b n \/table_segment acc ks ns ord(2*half)24 b n.




(* The joint layout at an idx_start_storage entry gives the index setter's ownership facts. *)



(* After the index step, the joint layout holds again with the relocated index instance. *)



(* idx_start_storage keeps the joint layout at a system-reached entry. Its premises are the joint
   witnesses at the entry, and the read-row and witness-cache premises of storage_index_cached_live
   for the index ownership index_owns. *)



(* Seeding the joint layout: the storage frame witnesses and a live index instance apart from the
   protected cells (index_owns) and the key buffer. *)
End Qz1680.

Module Qz1681.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import Qzd76 Qzd77.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition empty_rows:word 64->table_instance->Prop:=fun _ _=>False.
Definition out_region(out b:word 64)(n:N):=b=out /\n=96.

Lemma layout_segment_span {F}(s:state 64 F)tab ks ns ord pos size stride cap c k:
insertion_table_layout s tab ks ns ord pos size stride cap ->table_segment tab ks ns ord cap stride c k ->
w2n tab<=w2n c /\w2n c+k<=w2n ord+(cap+1)*8.
Proof.
intros((TR & NR & OR) & K & KR & _)Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

(* The empty storage group at the bal_init exit: no storage tables, the 96-byte output region as
   the only storage region, X older than bal_init and apart from it. *)
Lemma empty_xgroup_inv {F} X(t:state 64 F)stop out:
heap_ptr_at t stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->88<=w2n out ->w2n out+96<=w2n stop ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n stop /\segment_apart b n out 96) ->
xgroup_inv X t t stop empty_rows(out_region out)out.
Proof.
intros H Al Lim Lo Hi XB.
split;[split;[split;[intros rec r[]|intros rec r rec' r' []]|split]|].
- intros b n Xb;destruct(XB b n Xb)as(B1 & B2 & B3 & B4);split;[exact B1|split;[exact B2|split;[exact B3|split]]].
+ intros b' n'(-> & ->);exact B4.
+ intros rec r[].
- intros b n a _ _;reflexivity.
- split;[intros b n(-> & ->);lia|split;[intros l d u c(_ & Bad);discriminate Bad|split;[|split;[intros l(_ & Bad);discriminate Bad|]]]].
+ intros b n b' n'(-> & ->)(-> & ->);left;split;reflexivity.
+ split;[split;reflexivity|split;[exact H|split;[exact Al|exact Lim]]].
Qed.

(* The joint storage/index layout with an empty storage group at any state where the bal_init
   tables are still as installed (initialized_builder_tables from lo, key buffer buf below the heap):
   the accounts table, the storage index and the key buffer are laid out in that order above lo,
   apart from the output region and X, which are older. *)



(* bal_init gives that layout at its exit. *)



(* The same layout at a state with the lead's prepared block tables (e.g. the first system
   transaction's entry), for an output region and X older than the block arena bound. *)
End Qz1681.

Module Qz1682.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import Qzd76 Qzd77 Qz1681.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition no_regions(b:word 64)(n:N):Prop:=False.

(* The joint layout before the system output packet exists: no storage tables and no storage
   regions; the accounts table, bal_idx_stor and X all end at or below the floor, the index is
   apart from the protected cells and the key buffer. *)



(* Seeding at a state where the bal_init tables are intact, with X older than them. *)



(* The packet-free layout survives any step that keeps the bal globals, the memory domain and
   byte order, the cells of the accounts and index tables, and an aligned heap no lower. *)



(* Once the packet is allocated at or above the floor and below the heap, the full joint layout
   holds with the packet as the only storage region. *)
End Qz1682.

Module Qz1683.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import Qzd76 Qzd77 Qz1681.
Import Qz1682 Qz482 Qz1567 Qz206 Qz200 Qz203 Qz207.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* pre_joint with the table segments also bounded below by lo: then only the slab [lo,floor)
   needs to be kept between the seed and the system packet. *)
Definition slab_joint {F}(X:word 64->N->Prop)(buf lo floor:word 64)(st:state 64 F):=
exists heap acc ks ns ord half ix,heap_ptr_at st heap /\aligned 3 heap /\w2n floor<=w2n heap /\w2n heap<=w2n heap_limit /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n floor) /\
FLOOKUP(globals st)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc /\
accounts_at st heap acc(prot_regions empty_rows no_regions X)(acc_vals empty_rows)ks ns ord half /\
(forall c k,table_segment acc ks ns ord(2*half)24 c k ->w2n lo<=w2n c /\w2n c+k<=w2n floor) /\
FLOOKUP(globals st)(builder_index_name true)=Some(ValWord(table_address ix)) /\table_bytes ix=60 /\
instance_ready st heap ix /\(forall c k,instance_segments ix c k ->w2n lo<=w2n c /\w2n c+k<=w2n floor) /\
apart_from(with_builder_buffer(index_owns empty_rows no_regions X acc ks ns ord half)buf)ix.




Theorem slab_joint_at {F}(t:state 64 F)lo buf stop X:
initialized_builder_tables t lo buf builder_rows ->sourceBase<=w2n lo ->
heap_ptr_at t stop ->aligned 3 stop ->w2n buf+64<=w2n stop ->w2n stop<=w2n heap_limit ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n lo) ->
slab_joint X buf lo buf t.
Proof.
intros Init Low Ptr At BH Top XB.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1 & GA & R1 & E1 & stop2 & _ & R2 & _ & stop3 & GI & R3 & E3 & Last).
destruct E1 as(ks & ns & ord & half & Lay & Hd & Em & Mn & Ak & An & Ao & End & _).
assert(Older:forall b n,prot_regions empty_rows no_regions X b n ->w2n b+n<=w2n lo).
{ intros b n[[]|[Xb|(rec & r & [] & _)]];destruct(XB b n Xb)as(_ & _ & B3);exact B3. }
assert(AT:accounts_at t stop lo(prot_regions empty_rows no_regions X)(acc_vals empty_rows)ks ns ord half).
{ left;split;[exact Lay|split;[exact Hd|split;[exact Em|split;[exact Mn|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
apply separated_from_parts;intros b n O c k A.
destruct(layout_segment_span t lo ks ns ord _ 20 24 _ c k Lay A)as(A1 & A2).
pose proof(Older b n O);unfold segment_apart;lia. }
destruct E3 as(ks' & ns' & ord' & half' & Lay' & Hd' & Em' & Mn' & Ak' & An' & Ao' & End' & _).
set(ix:=Build_table_instance stop2 60 8(Build_table_arrays ks' ns' ord' half')).
assert(Ready:instance_ready t stop ix).
{ split;[cbn;unfold sourceBase in *;lia|split;[left;right;right;right;reflexivity|split;[cbn;lia|]]].
refine(conj Mn'(conj Ak'(conj An'(conj Ao'(conj _(or_introl(conj Lay'(conj Hd' Em')))))))).
change(w2n ord'+(2*half'+1)*8<=w2n stop);lia. }
assert(IxSpan:forall c k,instance_segments ix c k ->w2n stop2<=w2n c /\w2n c+k<=w2n stop3).
{ intros c k S;destruct(layout_segment_span t stop2 ks' ns' ord'(n2w 0)60 64(2*half')c k Lay' S)as(S1 & S2);split;[exact S1|lia]. }
exists stop,lo,ks,ns,ord,half,ix.
split;[exact Ptr|split;[exact At|split;[lia|split;[exact Top|split]]]].
{ intros b n Xb;destruct(XB b n Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]]. }
split;[exact GA|split;[exact Low|split;[exact AT|split]]].
{ intros c k A;destruct(layout_segment_span t lo ks ns ord _ 20 24 _ c k Lay A)as(A1 & A2);split;lia. }
split;[exact GI|split;[reflexivity|split;[exact Ready|split]]].
{ intros c k S;destruct(IxSpan c k S)as(S1 & S2);split;lia. }
intros b n c k[[P|A]|(-> & ->)]S;destruct(IxSpan c k S)as(S1 & S2);unfold segment_apart.
- pose proof(Older b n P);lia.
- destruct(layout_segment_span t lo ks ns ord _ 20 24 _ b n Lay A)as(A1 & A2);lia.
- lia.
Qed.

(* Only the slab [lo,floor) has to be kept. *)
Theorem slab_joint_frame {F} X buf lo floor(s t:state 64 F):
slab_joint X buf lo floor s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall hp,heap_ptr_at s hp ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) ->
(forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
slab_joint X buf lo floor t.
Proof.
intros(heap & acc & ks & ns & ord & half & ix & H & Al & FH & Lim & XB & GA & Base & AT & ASpan & GI & W & Ready & ISpan & Sep)
Dom Be KA KI Heap Keep.
destruct(Heap heap H)as(stop & Ht & At & (Grow & Top)).
exists stop,acc,ks,ns,ord,half,ix;split;[exact Ht|split;[exact At|split;[lia|split;[exact Top|split;[exact XB|]]]]].
split;[rewrite KA;exact GA|split;[exact Base|split;[|split;[exact ASpan|split;[rewrite KI;exact GI|split;[exact W|split;[|split;[exact ISpan|exact Sep]]]]]]]].
- apply(accounts_at_frame s t heap stop acc _ _ _ _ ks ns ord half AT Grow Dom Be);[| |intros v V;exact V].
+ intros c k a A Cell;destruct(ASpan c k A)as(A1 & A2);apply Keep;unfold contained_word in Cell;lia.
+ destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sp)|(pos & next & Sp & _)];exact Sp.
- apply(joint_ready_frame s t heap stop ix Ready Grow Dom Be).
intros c k a S Cell;destruct(ISpan c k S)as(S1 & S2);apply Keep;unfold contained_word in Cell;lia.
Qed.

(* The driver keeps the slab when each finish and dispatch step does. *)
End Qz1683.

Module Qz1684.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import Qzd76 Qzd77 Qz1681.
Import Qz1682 Qz482 Qz1567 Qz206 Qz200 Qz203 Qz207.
Import Qz1683 Qz9ab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Slab equality between two states. *)
Definition slab_kept {F}(lo floor:word 64)(s t:state 64 F):=
forall a:word 64,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a.

Lemma slab_kept_trans {F} lo floor(s u t:state 64 F):slab_kept lo floor s u ->slab_kept lo floor u t ->slab_kept lo floor s t.
Proof. intros A B a L R;rewrite(B a L R);exact(A a L R). Qed.



(* The three frame shapes of the catalog chain each keep the slab. *)







(* bal_idx_stor and bal_accounts are assigned only by bal_init; the system transaction keeps them. *)
Example system_keeps_builder_globals:
forallb(Qz257.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name true)after_builder_name(function_body guestFn_process_unchecked_system_transaction)=true /\
keeps_key(strlit "bal_accounts")after_builder_name(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma system_reached_builder_globals {F}(first u:state 64 F)p:
code first=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)first p u ->
FLOOKUP(globals u)(builder_index_name true)=FLOOKUP(globals first)(builder_index_name true) /\
FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals first)(strlit "bal_accounts").
Proof.
intros C At;destruct system_keeps_builder_globals as(E & KI & KA);destruct accounts_key_preserved as(EA & _).
split;[exact(proj2(reached_keeps_key _ _ E _ _ _ _ C KI At))|exact(proj2(reached_keeps_key _ _ EA _ _ _ _ C KA At))].
Qed.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import Qzd76 Qzd77 Qz1681.
Import Qz1682 Qz482 Qz1567 Qz206 Qz200 Qz203 Qz207.
Import Qz1683 Qz9ab.

Import option.

Import Qz1684 Qz1df Qz16 Qz73 Qz71 Qz77 Qz74 Qz8d Qz17 Qz12 Qz14 Qz13.
Import Qz75 Qz8f Qz90 Qzb3 Qz92 Qzbb Qzbe Qz91 Qz97 Qz9e Qz312 Qz33e.
Import Qz33f Qz340 Qz341 Qz2e4 Qz34f Qz352 Qz355 Qz4b0 Qz2e2 Qz4b1 Qz1d9 Qz354.
Import Qzafd Qz5dc Qzb00 Qzb01 Qz26f Qz270 Qz3b8 Qz3b9 Qz3b7 Qz101 Qz1cc.
Import Qz1cb Qz3bb Qz3be Qz3c0 Qz3bc Qz3c1 Qz3c2 Qz3c3 Qz3c4 Qz3c5 Qz3c7 Qz3c9.
Import Qz3c8 Qz1ce Qz5c8 Qz844 Qz5ce Qz5cf Qz5cc Qz5ef Qz5f0 Qz633 Qz404.
Import Qz7af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A store at a fixed offset from a local base keeps every word below the base, the locals and
   the globals. *)
Lemma store_below {F}(s t:state 64 F)e v key off base r:
mapped s ->fixed_offset key e=Some off ->has_word s key base ->w2n base+off<dimword 64 ->
evaluate(Store e v,s)=(r,t) ->
locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
intros M Addr K Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(fixed_address _ _ _ _ _ Addr K)in E.
destruct(eval s v);[|injection E as _ <-;auto 8].
cbn[ValWord]in E;rewrite(proj2 M)in E;destruct(mem_stores _ _ _ _)as[m|]eqn:W;[|injection E as _ <-;auto 8].
injection E as _ <-;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]]].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W).
Qed.

Definition setup_from_te:=match function_body guestFn_process_unchecked_system_transaction with
|Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.



Definition floor_checks p:=check_marks [] p=true /\writes_other_heap p=true /\excludes_site mem_init_mark after_memory_init p=true.
Example te_new_floor:floor_checks(function_body guestFn_te_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example msg_new_floor:floor_checks(function_body guestFn_msg_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example htab_new_floor:floor_checks(function_body guestFn_htab_new).
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Walk.
Context {F:Type}(x:state 64 F)(lo floor:word 64).
Hypothesis Lo88:88<=w2n lo.

Definition setup_inv(st:state 64 F):=mapped st /\be st=be x /\slab_kept lo floor x st /\allocated_through(w2n floor)(globals st).

Lemma inv_store st u e v key off base r:
setup_inv st ->fixed_offset key e=Some off ->has_word st key base ->w2n floor<=w2n base ->w2n base+off<dimword 64 ->
evaluate(Store e v,st)=(r,u) ->setup_inv u /\locals u=locals st.
Proof.
intros(M & B & Sl & H)Addr K Fl Room Run.
destruct(store_below st u e v key off base r M Addr K Room Run)as(L & G & D & Be & C & Keep).
split;[|exact L].
split;[split;[rewrite C;exact(proj1 M)|rewrite D;exact(proj2 M)]|split;[rewrite Be;exact B|split;[|rewrite G;exact H]]].
intros a A1 A2;rewrite Keep by lia;exact(Sl a A1 A2).
Qed.

(* A te_new / msg_new / htab_new call keeps the invariant; its result lies at or above the floor. *)
Lemma inv_alloc st body ls mid ret:
setup_inv st ->List.In body[function_body guestFn_te_new;function_body guestFn_msg_new;function_body guestFn_htab_new] ->
evaluate(body,set_locals ls(dec_clock st))=(Some(panSem.Return ret),mid) ->
setup_inv mid /\(List.In body[function_body guestFn_te_new;function_body guestFn_msg_new] ->exists m,ret=ValWord m /\w2n floor<=w2n m /\w2n m<=w2n heap_limit).
Proof.
intros(M & B & Sl & (h & Hh & Lo & Hi))In Run.
set(en:=set_locals ls(dec_clock st))in *.
assert(Ce:code en=guest_table)by exact(proj1 M).
assert(Floor:allocated_through(w2n floor)(globals mid)).
{ assert(Chk:floor_checks body)by(destruct In as[<-|[<-|[<-|[]]]];[exact te_new_floor|exact msg_new_floor|exact htab_new_floor]).
destruct Chk as(A1 & A2 & A3).
exact(returning_marked_heap_floor _ en mid _ ret Ce A1 A2 A3(ex_intro _ h(conj Hh(conj Lo Hi)))Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Cm:code mid=guest_table)by exact(proj1(mapped_preserved _ _ _ _ Run M)).
assert(Below:forall a,w2n a+8<=w2n h ->memory mid a=memory en a).
{ pose proof(w2n_lt heap_limit)as HL;change(w2n heap_limit)with 2952790016 in Hi.
destruct In as[<-|[<-|[<-|[]]]].
- destruct(new_environment_heap_prefix en mid ret Ce Run)as(m & Hm & _ & K).
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- destruct(new_message_heap_prefix en mid ret Ce Run)as(m & Hm & _ & K).
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- exact(constructor_heap_prefix en mid h ret M Hh ltac:(change(w2n heap_limit)with 2952790016;lia) Run). }
split.
- split;[exact(mapped_preserved _ _ _ _ Run M)|split;[rewrite Be;exact B|split;[|exact Floor]]].
intros a A1 A2;rewrite(Below a ltac:(lia));exact(Sl a A1 A2).
- intros Two;clear In.
destruct Two as[<-|[<-|[]]].
+ destruct(new_environment_heap_prefix en mid ret Ce Run)as(m & Hm & -> & _);exists m;split;[reflexivity|].
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-;exact(conj Lo Hi).
+ destruct(new_message_heap_prefix en mid ret Ce Run)as(m & Hm & -> & _);exists m;split;[reflexivity|].
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-;exact(conj Lo Hi).
Qed.
End Walk.

Ltac carry_store st u Lu:=
repeat match goal with H:has_word st ?k ?b |- _ =>
let H':=fresh "W" in assert(H':has_word u k b)by(unfold has_word in *;rewrite Lu;exact H);clear H end.
Ltac carry_bind st pre key:=
repeat match goal with H:has_word st ?k ?b |- _ =>
let H':=fresh "W" in
assert(H':has_word pre k b)by(unfold pre,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[Bad|_];[discriminate Bad|exact H]);clear H end.

Ltac setup_step x lo floor Lo88:=
lazymatch goal with
| Run:evaluate(Seq(Store(Op asm.Add[Var Local ?k;panLang.Const ?w])?v)?q,?st)=_,At:reached _ _ _ ?st,I:setup_inv x lo floor ?st |- _=>
let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in let Iu:=fresh "I" in let Lu:=fresh "Lu" in
destruct(returning_sequence(Store(Op asm.Add[Var Local k;panLang.Const w])v)q st _ _ eq_refl Run)as(u & S & T);
lazymatch goal with K:has_word st k ?base,B:w2n floor<=w2n ?base /\w2n ?base<=w2n heap_limit |- _=>
destruct(inv_store x lo floor Lo88 st u(Op asm.Add[Var Local k;panLang.Const w])v k(w2n w)base None I eq_refl K(proj1 B)
ltac:(pose proof(proj2 B);change(w2n heap_limit)with 2952790016 in *;rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia)S)as(Iu & Lu) end;
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';
carry_store st u Lu;clear I At Run S;rename Iu into I;rename At' into At;rename T into Run
| Run:evaluate(Seq panLang.Skip ?q,?st)=_,At:reached _ _ _ ?st |- _=>
let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in
destruct(returning_sequence panLang.Skip q st _ _ eq_refl Run)as(u & S & T);
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';
rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as <-;
clear At Run;rename At' into At;rename T into Run
| Run:evaluate(DecCall ?k _ ?f _ ?q,?st)=_,At:reached _ _ _ ?st,I:setup_inv x lo floor ?st,Fy:state_frame _=state_frame _ |- _=>
lazymatch f with strlit "process_message_call"=>fail | _=>idtac end;
let vs:=fresh "vs" in let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in
let mid:=fresh "mid" in let last:=fresh "last" in
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl);
rewrite(proj1(proj1 I))in Look;
first[lookup_merge_table_body Look(function_body guestFn_te_new)|lookup_merge_table_body Look(function_body guestFn_msg_new)|
lookup_merge_table_body Look(function_body guestFn_htab_new)];
let bd:=lazymatch type of Get with evaluate(?bd,_)=_=>bd end in
assert(InB:List.In bd[function_body guestFn_te_new;function_body guestFn_msg_new;function_body guestFn_htab_new])by(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]);
destruct(inv_alloc x lo floor Lo88 st bd ls mid v I InB Get)as(Imid & Res);clear InB;
let pre:=fresh "pre" in
lazymatch type of Tail with evaluate(_,?pre0)=_=>set(pre:=pre0)in * end;
assert(Ipre:setup_inv x lo floor pre)by exact Imid;
carry_bind st pre k;
first[let mm:=fresh "mm" in destruct(Res ltac:(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]))as(mm & -> & Fl & Hl);
let Kn:=fresh "W" in assert(Kn:has_word pre k mm)by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity]);
let Bn:=fresh "B" in assert(Bn:w2n floor<=w2n mm /\w2n mm<=w2n heap_limit)by exact(conj Fl Hl);clear Fl Hl|idtac];
pose proof(eq_trans Fy Exit)as Fy';
clear I Imid Res At Run Fy Exit Get Enter Look Args Cl;repeat match goal with H:FLOOKUP guest_table _=Some _ |- _=>clear H end;repeat match goal with p:list(decname*shape) |- _=>clear p end;repeat match goal with h:shape |- _=>clear h end;rename Ipre into I;rename Post into At;rename Tail into Run;rename Fy' into Fy
end.
(* From the te_new binding to the out:=process_message_call binding, the slab is kept and the
   heap stays above the floor. *)
Theorem setup_slab {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->setup_inv x lo floor x ->
evaluate(setup_from_te,x)=(Some(panSem.Return rv),y) ->
exists c q z,q=system_out_bind /\reached setup_from_te x q c /\setup_inv x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z.
Proof.
intros Lo88 I Run.
pose proof(reached_root setup_from_te x)as At.
assert(Fy:state_frame y=state_frame y)by reflexivity.
unfold setup_from_te in At,Run;cbn[function_body guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:setup_inv x lo floor ?c,Fy:state_frame y=state_frame ?zz |- _=>
exists c,q,zz;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|exact Fy]]]] end.
Qed.
End Qz1685.

Module Qz1686.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz2ef Qz89f Qz848 Qz89e Qz849 Qz84b Qzc7.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f []=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(excluded_entry fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(excluded_entry fresh_tx_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached Qz15.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach fresh_tx_site init_only fresh_tx_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Theorem fresh_tx_publishes_heap_base {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,heap_ptr_at s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[exact Ptr|split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.
End Qz1686.

Module Qz1687.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import Qzd76 Qzd77 Qz1681.
Import Qz1682 Qz482 Qz1567 Qz206 Qz200 Qz203 Qz207.
Import Qz1683 Qz9ab.

Import option.

Import Qz1684 Qz1df Qz16 Qz73 Qz71 Qz77 Qz74 Qz8d Qz17 Qz12 Qz14 Qz13.
Import Qz75 Qz8f Qz90 Qzb3 Qz92 Qzbb Qzbe Qz91 Qz97 Qz9e Qz312 Qz33e.
Import Qz33f Qz340 Qz341 Qz2e4 Qz34f Qz352 Qz355 Qz4b0 Qz2e2 Qz4b1 Qz1d9 Qz354.
Import Qzafd Qz5dc Qzb00 Qzb01 Qz26f Qz270 Qz3b8 Qz3b9 Qz3b7 Qz101 Qz1cc.
Import Qz1cb Qz3bb Qz3be Qz3c0 Qz3bc Qz3c1 Qz3c2 Qz3c3 Qz3c4 Qz3c5 Qz3c7 Qz3c9.
Import Qz3c8 Qz1ce Qz5c8 Qz844 Qz5ce Qz5cf Qz5cc Qz5ef Qz5f0 Qz633 Qz404.
Import Qz7af.
Import Qz1685 Qz89f Qz1686.
Import Qz9ad Qz9ae Qzaf9 Qzafa Qzafb Qzd0d Qzd11 Qzd14.
Import Qzd7e Qzd12 Qz505 Qza27 Qzd13 Qzd1f Qzd19 Qze82 Qzb1b.
Import Qze83 Qze0e Qze84 Qze85 Qz1150.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* After state_fresh_tx, the block/transaction tables are separated from the whole builder arena
   [builder,tx), where builder is the base of the bal_init tables (from prepared_block_tables). *)
Theorem fresh_arena_tables {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start Qz9ab.fresh_tx_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock s ->
evaluate(Qz9ab.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables s bs pl rows n bo arr ->
exists builder buf tx log,initialized_builder_tables s builder buf builder_rows /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\w2n arr+128<=w2n builder /\w2n buf+64<=w2n tx /\
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderArena builder).
Proof.
intros M Base At Prior Saved Cut Run B0 Bs (hp & log & builder & buf & old & H & J & Buf & Builders & ArrBuilder & Space & Bind & Group & Unique & Bounds).
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists builder,buf,hp,log;split;[exact Builders|split;[exact Buf|split;[exact ArrBuilder|split;[exact Space|]]]].
exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[rewrite Bg;exact Bs|split;[exact T|]]]]]]].
split;[apply(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bind)|split;[exact Slots|]].
split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Group Unique ltac:(lia) Layout)|].
split.
- apply(extend_by_transaction s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
- intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.

(* get_code keeps the slab: the builder arena region of the active tables contains it, and it lies
   above the storage-key buffer. *)
Theorem get_code_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(lo floor:word 64):
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderArena builder) ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
w2n key+64<=w2n builder ->w2n builder<=w2n lo ->w2n floor<=w2n tx ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->slab_kept lo floor s t.
Proof.
intros key M G K KLo KHi KB BL FT Run a A1 A2;subst key.
apply(active_code_region_operand s t bs pl rows n bo arr tx log(BuilderArena builder)ret a M G K KLo KHi Run builder(w2n tx-w2n builder)).
- unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity.
- unfold contained_word;lia.
- right;lia.
Qed.
End Qz1687.

Module Qz1688.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import Qzd76 Qzd77 Qz1681.
Import Qz1682 Qz482 Qz1567 Qz206 Qz200 Qz203 Qz207.
Import Qz1683 Qz9ab.

Import option.

Import Qz1684 Qz1df Qz16 Qz73 Qz71 Qz77 Qz74 Qz8d Qz17 Qz12 Qz14 Qz13.
Import Qz75 Qz8f Qz90 Qzb3 Qz92 Qzbb Qzbe Qz91 Qz97 Qz9e Qz312 Qz33e.
Import Qz33f Qz340 Qz341 Qz2e4 Qz34f Qz352 Qz355 Qz4b0 Qz2e2 Qz4b1 Qz1d9 Qz354.
Import Qzafd Qz5dc Qzb00 Qzb01 Qz26f Qz270 Qz3b8 Qz3b9 Qz3b7 Qz101 Qz1cc.
Import Qz1cb Qz3bb Qz3be Qz3c0 Qz3bc Qz3c1 Qz3c2 Qz3c3 Qz3c4 Qz3c5 Qz3c7 Qz3c9.
Import Qz3c8 Qz1ce Qz5c8 Qz844 Qz5ce Qz5cf Qz5cc Qz5ef Qz5f0 Qz633 Qz404.
Import Qz7af.
Import Qz1685 Qz89f Qz1686.
Import Qz9ad Qz9ae Qzaf9 Qzafa Qzafb Qzd0d Qzd11 Qzd14.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* The three named fragment obligations of the first-beacon slab path. *)
Definition slab_step_ok {F}(root:prog 64)(start base:state 64 F)lo floor(p:prog 64):=
forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->setup_inv base lo floor s ->setup_inv base lo floor t.
Definition slab_callee_ok {F}(root:prog 64)(start base:state 64 F)lo floor f:=
forall(vs:list(panSem.v 64))b ls rt e z v,lookup_code guest_table f vs=Some(b,(ls,rt)) ->reached root start b e ->
evaluate(b,e)=(Some(panSem.Return v),z) ->setup_inv base lo floor e ->setup_inv base lo floor z.

Lemma setup_inv_frame {F}(base s t:state 64 F)lo floor:state_frame t=state_frame s ->setup_inv base lo floor s ->setup_inv base lo floor t.
Proof.
intros Fr(M & B & Sl & H);split;[|split;[|split]].
- split;[change(code(state_frame t)=guest_table);rewrite Fr;exact(proj1 M)|change(memaddrs(state_frame t)=ordinaryDomain);rewrite Fr;exact(proj2 M)].
- change(be(state_frame t)=be base);rewrite Fr;exact B.
- intros a A1 A2;change(memory(state_frame t)a=memory base a);rewrite Fr;exact(Sl a A1 A2).
- change(allocated_through(w2n floor)(globals(state_frame t)));rewrite Fr;exact H.
Qed.
Lemma setup_inv_rebase {F}(base mid s:state 64 F)lo floor:setup_inv base lo floor mid ->setup_inv mid lo floor s ->setup_inv base lo floor s.
Proof.
intros(_ & B1 & S1 & _)(M & B2 & S2 & H);split;[exact M|split;[congruence|split;[|exact H]]].
intros a A1 A2;rewrite(S2 a A1 A2);exact(S1 a A1 A2).
Qed.
Lemma setup_inv_base {F}(s:state 64 F)lo floor base:setup_inv base lo floor s ->setup_inv s lo floor s.
Proof. intros(M & _ & _ & H);split;[exact M|split;[reflexivity|split;[intros a _ _;reflexivity|exact H]]]. Qed.

(* From the system transaction entry to system_incorporate_then_mark, the slab is kept, given
   the state_fresh_tx step, the ext_code_of callee and the process_message_call callee. *)



Example fresh_tx_floor:floor_checks(function_body guestFn_state_fresh_tx).
Proof. vm_compute;repeat split;reflexivity. Qed.

(* (O1a) discharged: state_fresh_tx keeps the slab (older words below its entry heap) and the
   heap floor. *)
Theorem fresh_tx_slab_ok {F}(start first:state 64 F)lower lo floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start sys_body first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall s,reached sys_body first fresh_tx_call s ->lower<=clock s) ->88<=w2n lo ->
slab_step_ok sys_body first first lo floor fresh_tx_call.
Proof.
intros M Base Root U P Time Lo88 s t At Run I.
pose proof I as(Ms & B & Sl & (h & Hh & FlH & HiH)).
destruct(fresh_call_block_frame start s t lower M Base(reached_trans _ _ _ _ _ _ Root At)U P(Time s At)Run)
as(base & Hb & _ & (_ & Dom & Be & Older)).
unfold heap_ptr_at in Hb;rewrite Hh in Hb;injection Hb as <-.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & ret & u & Entry & Body & Fr & _).
pose proof Entry as(vs & _ & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct fresh_tx_floor as(C1 & C2 & C3).
change(evaluate(function_body guestFn_state_fresh_tx,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u))in Body.
pose proof(returning_marked_heap_floor(function_body guestFn_state_fresh_tx)(set_locals ls(dec_clock s))u _ ret(proj1 Ms)C1 C2 C3(ex_intro _ h(conj Hh(conj FlH HiH)))Body)as Hu.
split;[|split;[rewrite Be;exact B|split]].
- split;[change(code(state_frame t)=guest_table);rewrite Fr;exact(proj1(mapped_preserved _ _ _ _ Body Ms))|rewrite Dom;exact(proj2 Ms)].
- intros a A1 A2;rewrite(Older a ltac:(lia)ltac:(lia));exact(Sl a A1 A2).
- change(allocated_through(w2n floor)(globals(state_frame t)));rewrite Fr;exact Hu.
Qed.
End Qz1688.

Module Qz1689.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157e Qz1150 Qz1537 Qz1509 Qz14eb Qzd02 Qz9af Qz9b0 Qz84f Qz257 Qzd04 Qz1493 Qzd6b Qz157f Qz342 Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Import Qzd7b Qzd79 Qzd78 Qz819.
Import Qzd97 Qz89e Qz84d Qz848 Qzc45.
Import Qzdfe Qzebc Qzf46 Qz1684 Qz1687.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qz1576 Qzc7 Qz12c Qza12 Qz1bd Qz80b Qz11 Qz15b1 Qza2a Qzb48 Qz96 Qzb49.
Import Qzb33 Qz1d1 Qz7b4 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qz432.
Import Qz5d4 Qz5d6 ProtectedGlobal Qz7b1 Qz248 Qz9b1 Qz34e Qz7ad Qz9c8 Qz1e2 Qza1 Qzc4.
Import Qz50f Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f.
Import Qz306 Qz462 Qz9e1 Qz847 Qz849 Qz7f3 Qz459 Qz988 Qz9ca Qz9d8 Qz81f.
Import Qz9d9 Qzb0 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c.
Import Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qz30c Qzc82 Qzc8b.
Import Qzc8c Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7.
Import Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzcef Qzd74 Qzd69 Qzd6c Qzc42.
Import Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz30a Qz309.
Import Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb.
Import Qzb1 Qz15b2 Qz1580 Qz15b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

(* Builder-generic twins of the catalog account frames: the same read-mark, block lookup and
   empty-account steps, carrying only the active block/transaction tables so that the system
   entry (arena builder, no catalog yet) can use them. *)
Section ArenaAccount.
Context (bs pl rows count bo arr tx log:word64)(builder:builder_region).
Local Definition act {F}(s:state 64 F):=active_block_transaction_tables s bs pl rows count bo arr tx log builder.
Local Abbreviation owns:=(plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).

Lemma act_frame {F}(s t:state 64 F):state_frame t=state_frame s ->act s ->act t.
Proof.
intros Fr G;change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Fr;exact G.
Qed.

Theorem arena_read_mark {F}(s t:state 64 F)(block:bool) addr:
mapped s ->act s ->96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
act t /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M Group Lo Near Addr Run.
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
assert(Ge:active_block_transaction_tables en bs pl rows count bo arr tx log builder)by(exact Group).
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows count log bo arr builder tx addr 20 ltac:(lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set en last bs pl rows count bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|exact Keep].
Qed.

Theorem arena_optional_regions {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall b len a,owns b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->act s ->observe s ->96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->act en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->act t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->act x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->act y /\observe y).
{ intros x y block Map Tables SeenX Addr Mark.
destruct(arena_read_mark x y block addr Map Tables Lo Hi Addr Mark)as(New & Keep).
exact(conj New(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(act_frame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (act_frame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(act_frame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (act_frame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (act_frame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(act_frame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem arena_account_regions {F}(start s t:state 64 F) addr rv (observe:state 64 F->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_get_account)s ->
act s ->w2n sponge_frontier<=w2n bs ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall x y,(forall b len a,owns b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(function_body guestFn_get_account)s after_block_read en ->act en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last /\observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->act t /\observe t.
Proof.
intros M Base Site W Front Lo Hi A Preserve Seen Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:clock t<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ Ms Here)).
assert(Wit:forall u last r,reached opt en after_block_read u ->act u ->observe u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),last) ->clock z<=clock last ->act last /\observe last).
{ intros u last r At Au Ou Ev Tm;apply(Witness u last r(reached_trans _ _ _ _ _ _ Here At)Au Ou Ev);lia. }
destruct(arena_optional_regions en z addr v observe Preserve Me(act_frame s en eq_refl W)(Frames s en eq_refl Seen)Lo Hi eq_refl Wit Get)as(Z & SeenZ).
pose proof(act_frame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(act_frame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Qz15.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof B as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _ & _ & _ & _ & _ & _ & Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base E Ptr Align High ltac:(lia) Call)as(top & Fr & _).
split.
- apply(act_frame mid t Result);exact(frame_block_tables b mid bs pl rows count bo arr tx log builder hp top B Fr).
- apply(Frames mid t Result).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R [Low HighWord];destruct(Range _ _ R)as(Bottom & _ & Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ArenaAccount.

Import Qzc8c Qz1685 Qz1688 Qzd2d.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(function_body guestFn_ext_code_of).

Example ext_code_floor:floor_checks ext_body.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* ext_code_of at the system entry keeps the slab [lo,floor) above the arena builder base:
   the account reads and get_code write only table records below it or the key buffer, and the
   witness lookup writes only above the entry heap. *)
Theorem arena_ext_code_slab input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sys_body first ->reached sys_body first ext_body e ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena bld) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n bld ->
w2n bld<=w2n lo ->w2n floor<=w2n tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word e(strlit "addr")addr ->
evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->slab_kept lo floor e z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
assert(Preserve:forall x y:state 64 HostMemory.HostMemory,
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderArena bld)tx)tx b len ->contained_word b len a ->memory y a=memory x a) ->
slab_kept lo floor e x ->slab_kept lo floor e y).
{ intros x y Keep Sx a A1 A2;rewrite(Keep bld(w2n tx-w2n bld)a);[exact(Sx a A1 A2)| |].
- left;unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity.
- unfold contained_word;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ e) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval e)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
assert(Wit:forall en fin v,reached(function_body guestFn_get_account)account_entry after_block_read en ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderArena bld) ->slab_kept lo floor e en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),fin) ->clock mid<=clock fin ->
active_block_transaction_tables fin bs pl rows n bo arr tx log(BuilderArena bld) /\slab_kept lo floor e fin).
{ intros en fin v At Ge Se Ev Tm.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Account At))as Sys.
destruct(initialized_system_nibble_order input ctxt s0 k first after_block_read en D Root Sys)as(owner & nib & Bq & NibEn & NibFit).
pose proof Ge as(_ & _ & _ & _ & _ & _ & _ & _ & BsG & _);rewrite BsG in Bq;injection Bq as <-.
assert(Startup:FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib)).
{ pose proof(initialized_system_nibble_origin input ctxt s0 k first after_block_read en D Root Sys)as O;rewrite NibEn in O;exact(eq_sym O). }
assert(Low:lower<=clock fin)by lia.
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en fin lower bs pl rows n bo arr tx log(BuilderArena bld)nib v D
(reached_trans _ _ _ _ _ _ Root Sys)NibEn NibFit U P Ge Front Ev Low).
- pose proof Ge as(hp & _ & _ & Ptr & _ & Limit & _ & TxEnd & _).
intros w A1 A2;rewrite<-(Se w A1 A2).
assert(Old:older_witness_word start floor w).
{ split;[lia|split;[lia|exists nib;split;[exact Startup|lia]]]. }
assert(Ceil:w2n floor<=w2n hp)by lia.
exact(returning_witness_keeps_older_word input ctxt s0 k first en fin lower hp floor w v D Root Sys U P Ptr Limit Ceil Old Ev Low). }
destruct(arena_account_regions bs pl rows n bo arr tx log(BuilderArena bld)start account_entry mid addr a(fun x=>slab_kept lo floor e x)
M Base(reached_trans _ _ _ _ _ _ Full Account)G Front Lo Near eq_refl Preserve(fun w _ _=>eq_refl)Wit Get)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
assert(Mc:mapped code_entry)by(exact(path_mapped _ _ _ _ Ms CodeSite)).
assert(Gc:active_block_transaction_tables code_entry bs pl rows n bo arr tx log(BuilderArena bld))
by(exact(act_frame bs pl rows n bo arr tx log(BuilderArena bld)mid code_entry eq_refl Mid)).
destruct(initialized_system_key_address input ctxt s0 k first _ code_entry D Root(reached_trans _ _ _ _ _ _ Site CodeSite))as(bs' & Bs' & Sk).
pose proof Gc as(_ & _ & _ & _ & _ & _ & _ & _ & Bc & _).
rewrite Bc in Bs';injection Bs' as <-.
pose proof(get_code_slab code_entry post bs pl rows n bo arr tx log bld v lo floor Mc Gc Sk KLo KHi KB BL FT CodeRun)as SlabCode.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
intros w A1 A2.
change(memory(state_frame z)w=memory e w);rewrite Final.
change(memory post w=memory e w);rewrite(SlabCode w A1 A2).
exact(SeenMid w A1 A2).
Qed.

(* The same, as a setup invariant step (heap floor through floor_checks). *)
Theorem arena_ext_code_setup input ctxt s0 k first base e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sys_body first ->reached sys_body first ext_body e ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena bld) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n bld ->
w2n bld<=w2n lo ->w2n floor<=w2n tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word e(strlit "addr")addr ->
evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->
setup_inv base lo floor e ->setup_inv base lo floor z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time(Me & Be & Sl & Al).
pose proof(arena_ext_code_slab input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv lo floor
D Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time)as Keep.
destruct ext_code_floor as(C1 & C2 & C3).
split;[exact(mapped_preserved _ _ _ _ Run Me)|split;[rewrite(evaluated_byte_order _ _ _ _ Run);exact Be|split]].
- exact(slab_kept_trans lo floor base e z Sl Keep).
- exact(returning_marked_heap_floor ext_body e z _ rv(proj1 Me)C1 C2 C3 Al Run).
Qed.
End Qz1689.

Module Qz168a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1689 Qz1687 Qz1684 Qz1685 Qz1688 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qzc7 Qz822 Qza0 Qz1e3 Qz15 Qz1e Qzc41 Qz157f Qz7ca Qza14 Qza27 Qz1a0.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9af Qz9b0 Qz84f Qz257 Qzd04.
Import Qz1493 Qzd6b Qz342 Qz157d Qz156d Qzafe Qz1487 Qz45f Qz157c Qz1564 Qz1559 Qz155b.
Import Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz2be Qz26.
Import Qz45e Qz9f8 Qz155a Qze78 Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz2ef Qzd7b.
Import Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzdfe Qzebc Qzf46 Qz1576 Qz12c Qza12.
Import Qz1bd Qz80b Qz11 Qz15b1 Qza2a Qzb48 Qz96 Qzb49 Qzb33 Qz1d1 Qz7b4 Qz5d5.
Import Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz7b1.
Import Qz248 Qz9b1 Qz34e Qz7ad Qz9c8 Qz1e2 Qza1 Qzc4 Qz50f Qz9c9 Qz9d4 Qz9dd.
Import Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz9b Qz30f Qz306 Qz462 Qz9e1 Qz847.
Import Qz849 Qz7f3 Qz459 Qz988 Qz9ca Qz9d8 Qz81f Qz9d9 Qzb0 Qz9fb Qz9fa Qza02.
Import Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29.
Import Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5.
Import Qzba4 Qz6a7 Qzbe6 Qzbe9 Qz30c Qzc82 Qzc8b Qzc8c Qzaf Qzc8d Qzcb7 Qzcb8.
Import Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98.
Import Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a.
Import Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa.
Import Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a.
Import Qzd8a Qz84b Qzdfb Qz465 Qz30a Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba.
Import Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(function_body guestFn_ext_code_of).

Lemma builder_tables_base {F}(s:state 64 F)a b x y:
initialized_builder_tables s a x builder_rows ->initialized_builder_tables s b y builder_rows ->a=b.
Proof.
cbn[builder_rows initialized_builder_tables].
intros(s1 & G1 & _)(s2 & G2 & _);rewrite G1 in G2;injection G2 as E;exact E.
Qed.

(* (O1b) at its call site: the ext_code_of callee entered right after state_fresh_tx. *)
Definition ext_entry_ok {F}(first:state 64 F)lower lo floor:=
forall m1 vs b ls rt z v,evaluate(fresh_tx_call,first)=(None,m1) ->
extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs ->
lookup_code guest_table(strlit "ext_code_of")vs=Some(b,(ls,rt)) ->reached sys_body first b(set_locals ls(dec_clock m1)) ->
evaluate(b,set_locals ls(dec_clock m1))=(Some(panSem.Return v),z) ->lower<=clock z ->
setup_inv first lo floor(set_locals ls(dec_clock m1)) ->setup_inv first lo floor z.

Theorem arena_ext_entry_ok input ctxt s0 k first lower bs pl rows n bo arr target(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sys_body first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock first ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
has_word first(strlit "target")target ->96<=w2n target ->w2n target+20<=w2n bs ->
ext_entry_ok first lower lo floor.
Proof.
intros D start Root U P Time Low Bs Init Front KeyEarly Builder BufG Tg TLo THi m1 vs b ls rt z v Fresh Args Look Enter Run Tz I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(AtF:reached sys_body first fresh_tx_call first)by(exact(reached_child _ _ _ _ _ _(reached_root sys_body first)(seq_left_run _ _ _))).
destruct(fresh_arena_tables start first m1 lower bs pl rows n bo arr M Base(reached_trans _ _ _ _ _ _ Root AtF)U P Time Fresh Low Bs Init)
as(bld & buf & tx & log & Ib & Kb & ArrB & BufTx & G).
pose proof(builder_tables_base first bld lo buf floor Ib Builder)as ->.
rewrite BufG in Kb;injection Kb as <-.
pose proof I as(Me & _).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs0 & pc0 & ls0 & sh0 & v0 & u0 & _ & _ & _ & _ & Em).
assert(Tm:has_word m1(strlit "target")target)by(unfold has_word;rewrite Em;exact Tg).
change(extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Tm;rewrite Tm in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(e:=st)in * end.
assert(Ge:active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena lo))
by(exact(act_frame bs pl rows n bo arr tx log(BuilderArena lo)m1 e eq_refl G)).
pose proof G as(hp & _ & _ & _ & _ & Limit & BsTx & TxHp & _ & _ & _ & _ & _ & _ & Range).
destruct(Range lo(w2n tx-w2n lo))as(_ & Len & _).
{ left;unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity. }
assert(KLo:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
exact(arena_ext_code_setup input ctxt s0 k first first e z lower bs pl rows n bo arr tx log lo target v lo floor
D Root Enter U P Ge Front KLo ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) TLo THi eq_refl Run Tz I).
Qed.

(* system_slab_before with (O1b) taken at its call site. *)
Theorem system_slab_before_entry {F}(first fin:state 64 F)lower lo floor rv:
88<=w2n lo ->setup_inv first lo floor first ->lower<=clock fin ->
slab_step_ok sys_body first first lo floor fresh_tx_call ->
ext_entry_ok first lower lo floor ->
slab_callee_ok sys_body first first lo floor(strlit "process_message_call") ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]setup_from_te),first)
=(Some(panSem.Return rv),fin))in Run.
destruct(returning_sequence fresh_tx_call _ first fin rv eq_refl Run)as(m1 & F1 & T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(setup_inv_frame first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ipre:setup_inv first lo floor pre)by exact(setup_inv_frame first mid pre lo floor eq_refl I2).
destruct(setup_slab pre last lo floor rv Lo88(setup_inv_base pre lo floor first Ipre)Tail)as(c & q & z & -> & AtQ & Ic & RunQ & Fz).
pose proof(setup_inv_rebase first pre c lo floor Ipre Ic)as Ic'.
pose proof(reached_trans _ _ _ _ _ _ Post AtQ)as AtC.
destruct system_binding_shape as(args & Eb);rewrite Eb in AtC,RunQ.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2 & b2 & ls2 & rt2 & v2 & mid2 & last2 & Args2 & Look2 & Enter2 & Get2 & Post2 & Tail2 & Exit2 & Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk vs2 b2 ls2 rt2 _ mid2 v2 Look2 Enter2 Get2(setup_inv_frame first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Ipre2:setup_inv first lo floor pre2)by exact(setup_inv_frame first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(returning_sequence panLang.Skip system_incorporate_then_mark pre2 last2 rv eq_refl Tail2)as(u & Sk & T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.

Import Qze76.

(* (O1a) and (O1b) discharged from the prepared block tables at the system entry; only the
   process_message_call obligation (O2) remains. *)
Theorem system_slab_arena input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sys_body first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
88<=w2n lo ->setup_inv first lo floor first ->
slab_callee_ok sys_body first first lo floor(strlit "process_message_call") ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 MsgOk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Tf:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower<=clock s).
{ intros s At;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(returning_system_first_group input ctxt s0 k first fin lower bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)
as(_ & _ & _ & target & _ & _ & _ & _ & Tg & _ & _ & _ & _ & _ & _ & TLo & THi & _).
exact(system_slab_before_entry first fin lower lo floor rv Lo88 I0 Cut
(fresh_tx_slab_ok start first lower lo floor M Base Root U P Time Lo88)
(arena_ext_entry_ok input ctxt s0 k first lower bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG
Tg ltac:(lia) ltac:(lia))
MsgOk Run).
Qed.
End Qz168a.

Module Qz168b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qzc4 Qz9c Qz9d Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6 Qzb4 Qz12c.

Import Qzb0 Qzc7 Qz1db Qz1d5.
Import Qz345 Qz25e.
Import Qz137 Qz346 Qz344 Qz8e.
Import Qz347 Qz1e2 Qza1 Qza2.
Import Qz348 Qz349 Qz311 Qz1e3 Qz1d1 Qz1e Qz2c4 Qz1d0 Qz112.
Import Qz34a Qz2d0 Qz171.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c Qz9b.
Import Qz86e Qz3c6 Qz7d6 Qz15 Qz5ed Qz377 Qz26 Qz7da Qz7d9.
Import SourceSemantics Parameters.
Import alignment.
Import Qz34d Qza0 Qz1dd Qz1a0 Qz5ec Qz45f Qz3c6.
Import ffi.
Import Qz353 Qz351 Qz350 Qz9e8 Qzd9c Qz4b2 Qz4b1 Qz4b6.
Import Qzd9d Qz33b Qz1008 Qz30f.
Open Scope N_scope.
Import Qz101b.
Definition selects_deployable(p:prog 64):bool:=match p with
|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "account_deployable")|_=>false end.
Example deployable_paths:mark_paths selects_deployable message_wrapper=[out_path++[seq_first;conditional_yes]].
Proof. vm_compute;reflexivity. Qed.
Theorem wrapper_deployable_unreached {F}(en st:state 64 F) msg ptr p args:
code en=guest_table ->has_word en(strlit "msg")msg ->allocated_region en msg ->
gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "account_deployable")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:selects_deployable p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [selects_deployable];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite deployable_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_yes])route_body en p st)in Fo.
destruct(follows_app _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
destruct(output_prefix_target en u b msg ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & _).
rewrite(proj2 wrapper_route)in D1,C1;cbn [descend] in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn [descend] in D2;injection D2 as <-.
destruct(if_child _ _ _ _ _ _ C2)as(w & G & Br & _).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell u _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as <-;rewrite Cu in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End Qz168b.

Module Qz168c.
Import Qz1022.
Import Qz168b.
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
Import Qz852 Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qz5d7 Qz257 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz248 Qz45e Qz96 Qz256 Qz342 Qz26 Qz30a Qz5d6 Qz5d4 Qz5d5 Qz30c Qz3c6 Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz11 Qz422 Qz424 Qz428 Qz1e Qz7f3 Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd5 Qzd28 Qz348 Qz7b4 Qz5d8 Qzff9 Qz2ef Qz7ca Qz5d1 Qz795 Qz1dd Qz7d9 Qz30f Qz7ce Qz1d0 Qz9c8 Qz7d0 Qza0 Qza1 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qz1e3 Qzd81 Qz7d6 Qz969 Qz15 Qz850 Qz7ae Qz7d2 Qz7b0 Qz7f0 Qz1a0 Qz1009 Qz1008 Qz100a Qz1e2 Qz1de Qz255 Qz5cb Qz9b Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz1d7. Import Qz98 Qz8e. Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1. Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5. Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8 Qz1019 Qz1008 Qz348.
Import Qz101a.
Import Parameters.
Import Qz101b Qz4b2 Qz101c.
Open Scope N_scope.
Import Qz1020 Qz45f Qz30c.
Local Opaque guestAst guest_table.


Theorem initialized_entry_message_fields input ctxt s0 k p en m:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) p en ->entry_message_fields en m.
Proof.
intros D R.
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "ev") D R ltac:(cbn;tauto))as(ev & Ev).
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "cur_cont") D R ltac:(cbn;tauto))as(cont & C).
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D R ltac:(cbn;tauto))as(empty & E).
destruct(gas_cell en m 120)as[len]eqn:L;destruct(gas_cell en m 40)as[gas]eqn:G;destruct(gas_cell en m 48)as[bank]eqn:B.
exists len,gas,bank,ev,cont;split;[exact Ev|split;[exact C|split;[exists empty;exact E|auto]]].
Qed.


Import Qz350 Qz4b5 Qzd9b Qza0 Qz4b1.
End Qz168c.

Module Qz168d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qzc4 Qz9c Qz9d Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6 Qzb4 Qz12c.

Import Qzb0 Qzc7 Qz1db Qz1d5.
Import Qz345 Qz25e.
Import Qz137 Qz346 Qz344 Qz8e.
Import Qz347 Qz1e2 Qza1 Qza2.
Import Qz348 Qz349 Qz311 Qz1e3 Qz1d1 Qz1e Qz2c4 Qz1d0 Qz112.
Import Qz34a Qz2d0 Qz171.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c Qz9b.
Import Qz86e Qz3c6 Qz7d6 Qz15 Qz5ed Qz377 Qz26 Qz7da Qz7d9.
Import SourceSemantics Parameters.
Import alignment.
Import Qz34d Qza0 Qz1dd Qz1a0 Qz5ec Qz45f Qz3c6.
Import ffi.
Import Qz353 Qz351 Qz350 Qz9e8 Qzd9c Qz4b2 Qz4b1 Qz4b6.
Import Qzd9d Qz33b Qz1008 Qz30f.
Open Scope N_scope.
Import Qz101b.
Import Qz168b Qz1009 Qz1007.
Lemma system_wrapper_process_word {F}(en ret:state 64 F)out cell msg ptr:
mapped en ->has_word en(strlit "msg")msg ->allocated_region en msg ->gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->w2n cell+8<=w2n out ->w2n out+96<=dimword 64 ->
(forall p st args pc ls sh v u,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz1d0.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u cell=memory st cell) ->
memory ret cell=memory en cell.
Proof.
intros M Msg Reg Link Low Run Before Room Process;apply(top_wrapper_word_endpoint en ret out cell M Run Before Room).
intros p st f args pc ls sh v u Kind Path Here Entry Call.
cbn [driver_call List.map List.In] in Kind;destruct Kind as[<-|[<-|[<-|[]]]].
- exfalso;exact(wrapper_deployable_unreached en st msg ptr p args (proj1 M) Msg Reg Link Low Path Here).
- exfalso;exact(wrapper_create_unreached en st msg ptr p args (proj1 M) Msg Reg Link Low Path Here).
- exact(Process _ _ _ _ _ _ _ _ Path Here Entry Call).
Qed.
End Qz168d.

Module Qz168e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz168a Qz1684 Qz1685 Qz1688 Qzc8c Qze8a Qz350 Qz348.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be.
Import Qz9f1 Qz5d7 Qz12c Qzd Qz257 Qzff4 Qzd23 Qzff6 Qzff7 Qzb Qz98c.
Import Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz248 Qz45e Qz96 Qz256 Qz342.
Import Qz26 Qz30a Qz5d6 Qz5d4 Qz5d5 Qz30c Qz3c6 Qz310 Qz9af Qz993 Qz459 Qz46a.
Import Qz858 Qz377 Qz11 Qz422 Qz424 Qz428 Qz1e Qz7f3 Qz7f2 Qz7b2 Qz7a8.
Import Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd5 Qzb0 Qzd28 Qz7b4 Qz5d8 Qzff9.
Import Qz2ef Qz7ca Qz5d1 Qz795 Qz1dd Qz7d9 Qz30f Qz7ce Qz1d0 Qz9c8.
Import Qz7d0 Qza0 Qza1 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qz1e3 Qzd81.
Import Qz7d6 Qzf Qz969 Qz15 Qz850 Qz7ae Qz7d2 Qz7b0 Qz7f0 Qz1a0 Qz1009.
Import Qz1008 Qz100a Qz1e2 Qz1de Qzc7 Qz255 Qz5cb Qz9b Qz647 Qzd25 Qzaff.
Import Qzff5 Qz1007 Qzffa Qz99 Qzc4 Qz135 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qzfa.
Import Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz258 Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6.
Import Qz37d Qz954 Qz9c5 Qzef5 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb.
Import Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz259 Qz46c Qzeff Qzf00 Qzf03.
Import Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz953 ProtectedGlobal Qz327 Qzfb9 Qz959 Qzfe9 Qz100b.
Import Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzddd Qz769 Qz1019.
Import Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c.
Import Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qzf09 Qz1689 Qz1687 Qz9ab Qzcef Qzd78.
Import Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150.
Import Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d.
Import Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8.
Import Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qz2c1 Qzd7b Qz819 Qzd97 Qz89e Qz84d.
Import Qz848 Qzc45 Qzdfe Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz432 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz509 Qz351.
Import Qz1db Qz306 Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb.
Import Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f.
Import Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5.
Import Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad.
Import Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e.
Import Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b.
Import Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44.
Import Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a.
Import Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb.
Import Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Example message_floor:floor_checks message_wrapper.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* The driver residual footprints of process_message for slab words, kept as named obligations. *)
Definition msg_slab_sites {F}(start first:state 64 F)lower(lo floor:word 64):=
forall w en z out msg,reached sys_body first system_route w ->reached system_route w message_wrapper en ->state_frame en=state_frame w ->
has_word w(strlit "m")msg ->has_word en(strlit "msg")msg ->reached Qz15.entry_call start message_wrapper en ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->
forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->
forall p st args pc ls sh,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz1d0.entry_call st(strlit "process_message")args pc ls sh ->process_residuals pc(set_locals ls(dec_clock st))a.

Theorem slab_wrapper_word input ctxt s0 k first lower(lo floor:word 64)w en z out msg a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start sys_body first ->msg_slab_sites start first(lower+1)lo floor ->
reached sys_body first system_route w ->reached system_route w message_wrapper en ->state_frame en=state_frame w ->
has_word w(strlit "m")msg ->has_word en(strlit "msg")msg ->reached Qz15.entry_call start message_wrapper en ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->lower+1<=clock z ->
allocated_through(w2n floor)(globals en) ->w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory z a=memory en a.
Proof.
intros D start U P Sys Core Site Local Link Nm Arg Entry Run Time(h & Hh & FlH & HiH)A1 A2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Entry)as Me;pose proof(declaration_base _ _ _ D)as B.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys Site)as AtW.
destruct(system_message_target start w msg(lower+1)M B AtW U P ltac:(pose proof(path_clock_bound _ _ _ _ Local);pose proof(evaluate_clock _ _ _ _ Run);lia)Nm)as(ptr & Good & Region & Field).
assert(Reg:allocated_region en msg)by(eapply region_globals;[exact(f_equal(@globals 64 _)Link)|exact Region]).
assert(Fld:gas_cell en msg 24=panSem.Word ptr)by(change(gas_cell(state_frame en)msg 24=panSem.Word ptr);rewrite Link;exact Field).
destruct(message_buffer_allocated en z _(proj1 Me)Run)as(o & V & H & Fit);unfold ValWord in V;injection V as <-.
rewrite Hh in H;injection H as <-.
assert(Lim:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
assert(Ss:scratchStart=2952790016)by(vm_compute;reflexivity).
specialize(Fit ltac:(lia)).
apply(system_wrapper_process_word en z h a msg ptr Me Arg Reg Fld Good Run ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia)).
intros p st args pc ls sh v u Path Here Enter Ev.
pose proof(top_reached_reached Path)as R;pose proof(path_mapped _ _ _ _ Me R)as Ms.
destruct(process_entry_ready en st msg ptr p args pc ls sh Me Arg Reg Fld(initialized_entry_message_fields input ctxt s0 k _ en msg D Entry)Path Here Enter)as(Pc & Ready & Es).
pose proof(Core w en z h msg Site Local Link Nm Arg Entry Run Time a A1 A2 p st args pc ls sh Path Here Enter)as Resid.
destruct(wrapper_process_residual_core start en z h lower msg ptr p st args pc ls sh a M B U P Entry ltac:(lia)Run Arg Reg Fld
(initialized_entry_message_fields input ctxt s0 k _ en msg D Entry)Path Here Enter Resid)as(Res & ResL & Sites).
apply(process_message_word st u args pc ls sh v a(proj1 Ms)Enter);[|exact Ev].
pose proof(wrapper_callee_reached en st p _ args pc ls sh Path Here Enter)as Called.
split;[exact Ms|split;[exact Es|split;[lia|split;[exact Res|split;[exact ResL|split;[|split;[|exact(conj Sites Ready)]]]]]]].
2:{ intros site probe xs Av Callee;pose proof(av_reached _ _ _ _ _ Av)as Visit.
pose proof(reached_calls_slack _ _ _ _ _ _ _ _ Run(Qz1e3.reached_trans _ _ _ _ _ _ Called Visit)Callee)as Strict.
exact(cm_call_arenas start _ pc(lower+1)site probe xs M B U P(Qz1e3.reached_trans _ _ _ _ _ _ Entry Called)Visit Callee ltac:(lia)). }
intros q probe Visit.
assert(Ce:code(set_locals ls(dec_clock st))=guest_table)by(exact(proj1 Ms)).
destruct(open_site_call _ probe pc q Ce ltac:(rewrite Pc;exact process_open_excluded)Visit)as(kind & b & ->).
pose proof(reached_call_slack _ _ _ _ _ _ _ _ _ Run(Qz1e3.reached_trans _ _ _ _ _ _ Called Visit))as Slack.
exact(nested_open_arenas start(set_locals ls(dec_clock st))pc(lower+1)M B U P(Qz1e3.reached_trans _ _ _ _ _ _ Entry Called)ltac:(rewrite Pc;exact process_open_excluded)_ probe Visit ltac:(lia)).
Qed.

(* (O2) at its call site: the process_message_call binding of the system route. *)
Definition msg_entry_ok {F}(first:state 64 F)lower lo floor:=
forall c y rv msg,reached sys_body first system_route c ->has_word c(strlit "m")msg ->
evaluate(system_route,c)=(Some(panSem.Return rv),y) ->lower<=clock y ->
forall vs b ls rt v z,extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs ->
lookup_code guest_table(strlit "process_message_call")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock c))=(Some(panSem.Return v),z) ->
setup_inv first lo floor(set_locals ls(dec_clock c)) ->setup_inv first lo floor z.

Lemma system_route_shape:
system_route=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. destruct actual_system_out_bind as(E1 & E2);rewrite<-E1;exact E2. Qed.

Theorem slab_msg_entry_ok input ctxt s0 k first lower(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start sys_body first ->msg_slab_sites start first(lower+1)lo floor ->
msg_entry_ok first(lower+1)lo floor.
Proof.
intros D start U P Sys Core c y rv msg Route Mc RunR Ty vs b ls rt v z Args Look Get I.
pose proof I as(Mi & Bi & Si & Ai).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Mc;rewrite Mc in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(R0:reached system_route c(DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail)c)
by(rewrite<-system_route_shape;exact(reached_root _ _)).
pose proof RunR as RunD;rewrite system_route_shape in RunD.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ R0 RunD)as(vs' & b' & ls' & rt' & v' & mid & last & Args' & Look' & Lc & Get' & _ & Tail & _ & Cl).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs')in Args';cbn[extra.OPT_MMAP eval]in Args';rewrite Mc in Args';injection Args' as <-.
assert(Cc:code c=guest_table)by(exact(proj1 Mi)).
unfold lookup_code in Look';rewrite Cc,Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as <- <- <-|discriminate Look'].
rewrite Get in Get';injection Get' as Ev Ez;subst v' mid.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tz:lower+1<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock z)in Le;lia. }
assert(Entry:reached Qz15.entry_call start message_wrapper en)
by(exact(Qz1e3.reached_trans _ _ _ _ _ _ Sys(Qz1e3.reached_trans _ _ _ _ _ _ Route Lc))).
destruct message_floor as(C1 & C2 & C3).
destruct(message_buffer_allocated en z v(proj1 Mi)Get)as(out & Vo & _ & _);subst v.
split;[exact(mapped_preserved _ _ _ _ Get Mi)|split;[rewrite(evaluated_byte_order _ _ _ _ Get);exact Bi|split]].
- apply(slab_kept_trans lo floor first en z Si).
intros a A1 A2.
exact(slab_wrapper_word input ctxt s0 k first lower lo floor c en z out msg a D U P Sys Core Route Lc eq_refl Mc eq_refl Entry Get Tz Ai A1 A2).
- exact(returning_marked_heap_floor message_wrapper en z _ _(proj1 Mi)C1 C2 C3 Ai Get).
Qed.

(* setup_slab, also exposing the message word bound to m by the walk. *)
Theorem setup_slab_msg {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->setup_inv x lo floor x ->
evaluate(setup_from_te,x)=(Some(panSem.Return rv),y) ->
exists c q z msg,q=system_out_bind /\reached setup_from_te x q c /\setup_inv x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z /\has_word c(strlit "m")msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root setup_from_te x)as At.
assert(Fy:state_frame y=state_frame y)by reflexivity.
unfold setup_from_te in At,Run;cbn[function_body guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:setup_inv x lo floor ?c,Fy:state_frame y=state_frame ?zz,
Wm:has_word ?c(strlit "m")?mm |- _=>
exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|exact Wm]]]]] end.
Qed.

(* system_slab_before with all three fragment obligations taken at their call sites. *)
Theorem system_slab_before_sites {F}(first fin:state 64 F)lower lo floor rv:
88<=w2n lo ->setup_inv first lo floor first ->lower<=clock fin ->
slab_step_ok sys_body first first lo floor fresh_tx_call ->
ext_entry_ok first lower lo floor ->msg_entry_ok first lower lo floor ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof Run as Run0.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]setup_from_te),first)
=(Some(panSem.Return rv),fin))in Run.
destruct(returning_sequence fresh_tx_call _ first fin rv eq_refl Run)as(m1 & F1 & T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(setup_inv_frame first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ipre:setup_inv first lo floor pre)by exact(setup_inv_frame first mid pre lo floor eq_refl I2).
destruct(setup_slab_msg pre last lo floor rv Lo88(setup_inv_base pre lo floor first Ipre)Tail)as(c & q & z & msg & -> & AtQ & Ic & RunQ & Fz & Mc).
pose proof(setup_inv_rebase first pre c lo floor Ipre Ic)as Ic'.
pose proof(reached_trans _ _ _ _ _ _ Post AtQ)as AtC.
assert(Tz:lower<=clock z).
{ pose proof(reached_return_time _ _ _ _ AtC)as T;rewrite Run0,RunQ in T;cbn[snd]in T;lia. }
destruct actual_system_out_bind as(E1 & E2).
assert(AtR:reached sys_body first system_route c)by(rewrite<-E1;exact AtC).
assert(RunR:evaluate(system_route,c)=(Some(panSem.Return rv),z))by(rewrite<-E1;exact RunQ).
rewrite E2 in AtC,RunQ.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2 & b2 & ls2 & rt2 & v2 & mid2 & last2 & Args2 & Look2 & Enter2 & Get2 & Post2 & Tail2 & Exit2 & Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk c z rv msg AtR Mc RunR Tz vs2 b2 ls2 rt2 v2 mid2 Args2 Look2 Get2(setup_inv_frame first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Ipre2:setup_inv first lo floor pre2)by exact(setup_inv_frame first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(returning_sequence panLang.Skip system_incorporate_then_mark pre2 last2 rv eq_refl Tail2)as(u & Sk & T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.

(* The slab from the system entry to the incorporation mark: O1a, O1b and O2 discharged; the
   process_message driver residuals (msg_slab_sites) remain. *)
Theorem system_slab_sites input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sys_body first ->
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->lower+1<=clock fin ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
88<=w2n lo ->setup_inv first lo floor first ->
msg_slab_sites start first(lower+1)lo floor ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 Core.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Tf:lower+1<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower+1<=clock s).
{ intros s At;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(returning_system_first_group input ctxt s0 k first fin(lower+1)bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)
as(_ & _ & _ & target & _ & _ & _ & _ & Tg & _ & _ & _ & _ & _ & _ & TLo & THi & _).
exact(system_slab_before_sites first fin(lower+1)lo floor rv Lo88 I0 Cut
(fresh_tx_slab_ok start first(lower+1)lo floor M Base Root U P Time Lo88)
(arena_ext_entry_ok input ctxt s0 k first(lower+1)bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG
Tg ltac:(lia) ltac:(lia))
(slab_msg_entry_ok input ctxt s0 k first lower lo floor D U P Root Core)Run).
Qed.
End Qz168e.

Module Qz168f.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz869 Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef.
Import Parameters.
Import alignment.
(* The run_frames loop: Dec go 1 (Seq (While (go<>0) (Dec done 0 (Seq rf_disp rf_fin))) (Return 0)).
   rf_disp dispatches one opcode under try/catch; rf_fin runs frame_epilogue and either exits
   at the kind-0 base record (restoring the outer ev and cur_cont, go := 0) or pops via
   finish_child under try/catch. *)
Import Qzf09 Qz100d Qzfea Qzf02 Qz469 Qzfb9 Qz100b.
Import Qz1012 Qz459 Qz1011 Qzeff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The reached version of the run_frames invariant: every point reached from a live loop head lies either at a later
   loop head (where frame_inv holds or the loop has exited to the outer ev/cur_cont), or inside the body evaluation
   started from a loop head where frame_inv holds and go<>0. Derived from rf_iter, as rf_while is. *)
Section Reached.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.












(* The same with the ordered frame stack at the entry of the enclosing iteration (MarkedFrameStack.marked_stack). *)


End Reached.
End Qz168f.

Module Qz1690.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz869 Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef.
Import Parameters.
Import alignment.
(* The run_frames loop: Dec go 1 (Seq (While (go<>0) (Dec done 0 (Seq rf_disp rf_fin))) (Return 0)).
   rf_disp dispatches one opcode under try/catch; rf_fin runs frame_epilogue and either exits
   at the kind-0 base record (restoring the outer ev and cur_cont, go := 0) or pops via
   finish_child under try/catch. *)
Import Qzf09 Qz100d Qzfea Qzf02 Qz469 Qzfb9 Qz100b.
Import Qz1012 Qz459 Qz1011 Qzeff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz168f Qz248 Qz476 Qz206.
Section Selector.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.

(* The finish selector of run_frames is the only If whose then-branch starts Skip;frame_epilogue(); only the 19 functions
   that can reach run_frames contain it. *)
Definition sel_mark(p:prog 64):bool:=match p with
| If _(Seq panLang.Skip(Seq(panLang.Call _ f _)_))_=>bool_decide(f=strlit "frame_epilogue") |_=>false end.
Fixpoint sel_callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>sel_callees b | Seq a b|If _ a b=>sel_callees a++sel_callees b | DecCall _ _ g _ b=>g::sel_callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>sel_callees h |_=>[] end | _=>[] end.
Definition sel_memb(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition sel_table:=map(fun it=>(fst it,sel_callees(fst(snd(snd it)))))(functions guestAst).
Fixpoint sel_grow(n:nat)(bad:list funname):=match n with O=>bad
|S n=>sel_grow n(bad++map fst(filter(fun it=>negb(sel_memb(fst it)bad) &&existsb(fun g=>sel_memb g bad)(snd it))sel_table)) end.














(* Every finish-selector state reached inside an iteration that starts with frame_inv is the state after its dispatch,
   where disp_run gives frame_inv. *)



(* Placement at every finish selector reached from a live run_frames head. *)



(* The launch records at such a selector: the root and every older record lie at or above scratchStart+280, the current
   record lies at or above frame_mem_ptr and 104 bytes below its frame record. *)


End Selector.
End Qz1690.

Module Qz1691.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qz1d6 Qz128 Qz166 Qz171 Qz12c Qzfa.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8.
Import Parameters.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1017 Qz1018.
Import Qz1019 Qz1690 Qz168f Qz248 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section PmReach.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
















(* A finish selector reached from pm_rest (snapshot, cur_cont+24 store, frame_start, run_frames) whose entry carries
   frame_inv is reached from a live run_frames head, so it has the ordered frame stack. *)


End PmReach.
End Qz1691.

Module Qz1692.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* First closed store class of the driver residuals: raw stores inside activations of functions
   that pass ProvCheck's checker on their own (every call summarized, no spans). Their tracked
   pointers come from alloc, so they sit at or above the heap floor of the root entry and miss
   every word below it. That covers the slab [lo,floor) and the cells below bs alike. *)
















Section Certified.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).








End Certified.

(* Instances at the message wrapper: the floor holds at its entry, and the wrapper passes the floor checks. *)
End Qz1692.

Module Qz1693.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import Ast.
Import Qz957 Qz1011 Qzefa Qzf00 Qz1257 Qz1034 Qz953 Qz1029 Qzef6 Qz1692.
Open Scope N_scope.
(* Census of the driver-residual store sites: the call closure of process_message that does not
   pass through the in_wn families, and its raw stores that are neither full frame stores nor
   mark stores (the sites residual_low_av ranges over). *)
Fixpoint av_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>
match todo with []=>seen|f::r=>if in_wn f then av_closure n seen r else if existsb(fun g=>bool_decide(g=f))seen then av_closure n seen r
else av_closure n(f::seen)(callees(body_named f)++r)end end.
Definition pm_closure:=Eval vm_compute in av_closure 20000 [] [strlit "process_message"].
Section Sites.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
(* One entry per residual store site: whether the intraprocedural checker certifies it. *)
Fixpoint site_marks(se:senv)(env ix:renv)(p:prog 64):list bool:=match p with
| Seq a b=>site_marks se env ix a ++ site_marks se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_marks se env ix a ++ site_marks se env ix b
| While g b=>site_marks se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_marks((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_marks((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_marks(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>if full_site de dv||mark_store(panLang.Store de dv) then [] else
[match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end]
| StoreByte de _=>[ptr_ok2 stat env ix de 1]
| _=>[] end.
End Sites.
Definition fparams(f:funname):senv:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with
| Some(_,(ps,_))=>ps | None=>[] end.








(* Sites closed by ResidualCertified (whole function passes the checker). *)



(* A disjoint partition of the 492 sites, first match wins: certified by the intraprocedural band
   checker; destination based on a global; on a parameter of the enclosing function; on another
   local; on a load; anything else. *)
Inductive bucket:=BCert|BGlobal|BParam|BLocal|BLoad|BOther.
Fixpoint dest_base(e:exp 64):option(bool*varname):=match e with
| Var Global g=>Some(true,g) | Var Local x=>Some(false,x) | Op _(a::_)=>dest_base a | _=>None end.
Fixpoint is_load(e:exp 64):bool:=match e with panLang.Load _ _=>true | Op _(a::_)=>is_load a | _=>false end.
Definition classify(ps:senv)(ok:bool)(de:exp 64):bucket:=
if ok then BCert else match dest_base de with
| Some(true,_)=>BGlobal
| Some(false,x)=>if existsb(fun p=>bool_decide(fst p=x))ps then BParam else BLocal
| None=>if is_load de then BLoad else BOther end.
Section Buckets.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
Fixpoint site_buckets(ps se:senv)(env ix:renv)(p:prog 64):list bucket:=match p with
| Seq a b=>site_buckets ps se env ix a ++ site_buckets ps se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_buckets ps se env ix a ++ site_buckets ps se env ix b
| While g b=>site_buckets ps se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_buckets ps((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_buckets ps((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_buckets ps(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>if full_site de dv||mark_store(panLang.Store de dv) then [] else
[classify ps(match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end)de]
| StoreByte de _=>[classify ps(ptr_ok2 stat env ix de 1)de]
| _=>[] end.
End Buckets.
Definition all_buckets:=List.concat(List.map(fun f=>site_buckets(fparams f)(fparams f)[] [](body_named f))pm_closure).
Definition bcount b:=List.length(List.filter(fun x=>match x,b with
|BCert,BCert|BGlobal,BGlobal|BParam,BParam|BLocal,BLocal|BLoad,BLoad|BOther,BOther=>true |_,_=>false end)all_buckets).
Definition partition:=Eval vm_compute in(bcount BCert,bcount BGlobal,bcount BParam,bcount BLocal,bcount BLoad,bcount BOther).
End Qz1693.

Module Qz1694.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz1053 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8.
Import Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133.
Import Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09.
Import PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont.
Import Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa.
Import Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe.
Import Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9.
Import Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953.
Import Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032.
Import Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038.
Import Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* ProvCheck's checker with a site filter: only stores selected by want must pass; the others are
   accepted. The invariants (okH, okLo, okIx, sok) never depend on store checks, so the whole
   soundness carries over, and each selected reached store gets its bounds. *)
Section W.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Fixpoint chkw(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chkw se env ix a && chkw se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chkw se env ix a && chkw se env ix b
| While g b=>chkw se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chkw((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok isW wreq spec inS stat env ix f args && chkw((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok isW wreq spec inS stat env ix f args && match o with Some(_,Some(_,(key,h)))=>chkw(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>if want de dv then match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end else true
| StoreByte de dv=>if want de dv then ptr_ok2 stat env ix de 1 else true
| _=>true end.
Definition fcheckw(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chkw ps(env0 spec f)[] bd |None=>false end.






Section WAct.
Context {F:Type}(H L:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.




End WAct.




Section WGlobal.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chkw se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckw f=true.






End WGlobal.
End W.
End Qz1694.

Module Qz1695.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1693.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6.
Import Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7.
Import Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160.
Import Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a.
Import Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec.
Import RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1.
Import Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c.
Import Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa.
Import Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028.
Import Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a.
Import Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1.
Import Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862.
Import Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6.
Import Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26.
Import Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2.
Import Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca.
Import Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7.
Import Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009.
Import Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4.
Import Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869.
Import Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9.
Import Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019.
Import Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c.
Import Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78.
Import Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150.
Import Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d.
Import Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8.
Import Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848.
Import Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33.
Import Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637.
Import Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e.
Import Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6.
Import Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0.
Import Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8.
Import Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b.
Import Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42.
Import Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee.
Import Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Per-site form of the fresh-allocation class. A store site is named by its expressions through
   a computable syntactic comparison (it only selects sites, so it needs no soundness). Each
   function wants the sites whose every occurrence passes the intraprocedural band checker; the
   table check below confirms each function then passes the filtered checker. *)
Fixpoint shape_eqb(a b:shape):bool:=match a,b with
| panLang.One,panLang.One=>true
| panLang.Comb l1,panLang.Comb l2=>(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>shape_eqb x y && go xs ys |_,_=>false end)l1 l2
| _,_=>false end.
Definition binop_eqb(a b:binop):bool:=match a,b with asm.Add,asm.Add|asm.Sub,asm.Sub|asm.And,asm.And|asm.Or,asm.Or|asm.Xor,asm.Xor=>true |_,_=>false end.
Definition cmp_eqb(a b:cmp):bool:=match a,b with asm.Equal,asm.Equal|asm.Lower,asm.Lower|asm.Less,asm.Less|asm.Test,asm.Test|asm.NotEqual,asm.NotEqual|asm.NotLower,asm.NotLower|asm.NotLess,asm.NotLess|asm.NotTest,asm.NotTest=>true |_,_=>false end.
Definition vk_eqb(a b:varkind):bool:=match a,b with panLang.Local,panLang.Local|panLang.Global,panLang.Global=>true |_,_=>false end.
Fixpoint exp_eqb(a b:exp 64):bool:=match a,b with
| panLang.Const w1,panLang.Const w2=>N.eqb(w2n w1)(w2n w2)
| Var k1 x1,Var k2 x2=>vk_eqb k1 k2 && bool_decide(x1=x2)
| RField i1 e1,RField i2 e2=>N.eqb i1 i2 && exp_eqb e1 e2
| panLang.Load s1 e1,panLang.Load s2 e2=>shape_eqb s1 s2 && exp_eqb e1 e2
| Load32 e1,Load32 e2=>exp_eqb e1 e2
| LoadByte e1,LoadByte e2=>exp_eqb e1 e2
| Op o1 l1,Op o2 l2=>binop_eqb o1 o2 &&(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>exp_eqb x y && go xs ys |_,_=>false end)l1 l2
| Panop panLang.Mul l1,Panop panLang.Mul l2=>(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>exp_eqb x y && go xs ys |_,_=>false end)l1 l2
| Cmp c1 x1 y1,Cmp c2 x2 y2=>cmp_eqb c1 c2 && exp_eqb x1 x2 && exp_eqb y1 y2
| BaseAddr,BaseAddr|TopAddr,TopAddr|BytesInWord,BytesInWord=>true
| _,_=>false end.

Section Pairs.
Let stat:renv:=[].
Fixpoint site_pairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>site_pairs se env ix a ++ site_pairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_pairs se env ix a ++ site_pairs se env ix b
| While g b=>site_pairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_pairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_pairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_pairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End Pairs.
Definition same_site(a b:exp 64*exp 64):bool:=exp_eqb(fst a)(fst b) && exp_eqb(snd a)(snd b).
Definition body_want(ps:senv)(bd:prog 64):exp 64->exp 64->bool:=
let xs:=site_pairs ps [] [] bd in
fun de dv=>existsb(fun t=>same_site(fst t)(de,dv))xs && forallb(fun t=>negb(same_site(fst t)(de,dv)) || snd t)xs.
Definition wantf(f:funname):exp 64->exp 64->bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>body_want ps bd |None=>fun _ _=>false end.










Section SiteClass.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).






End SiteClass.

(* Coverage: residual sites of the census selected by their function's want. *)
End Qz1695.

Module Qz1696.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1258 Qz1692 Qz1695 Qz5d7 Qz463 Qz248 Qz633.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8.
Import Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133.
Import Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09.
Import PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont.
Import Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa.
Import Qzfc9 Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957.
Import Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956.
Import CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509.
Import Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033.
Import Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee.
Import Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1694 Qz1693 Qz1053 Qzc8c Qz432 Qz168e.
Import Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a Qz5d8 Qz168a.
Import Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987 Qz988.
Import Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c.
Import Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c Qz310.
Import Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2 Qz7a8.
Import Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1 Qz795.
Import Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e.
Import Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008 Qz100a.
Import Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz1d6 Qz128.
Import Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4 Qz4f8 Qz789.
Import Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869 Qz466 Qz259.
Import Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b.
Import Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019 Qz101a.
Import Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c Qz168d.
Import Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79.
Import Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150 Qz9cc Qz1537.
Import Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487.
Import Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa.
Import Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc.
Import Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1.
Import Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849.
Import Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0.
Import Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82.
Import Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3.
Import Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb.
Import Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71.
Import Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e.
Import Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Lower side of StaticRule's global tracking: globals assigned from alloc(const) inside one
   activation hold at least the heap floor while tracked. *)



Section GTL.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F)(L:N).
Hypothesis C:code e=guest_table.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.








End GTL.

(* Alloc call sites of the global-assignment form see the root-entry floor. *)







(* Class theorem: a store inside an activation of a gtrack-certified function, entered from a state
   reached from a floor-checked root, misses every word below the root-entry floor. *)



Import Qz168e Qz348.



Import Qz1693.
(* Census sites newly covered (beyond the parameter class): all in bn254_init. *)
End Qz1696.

Module Qz1697.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1258 Qzc1 Qzed Qzecf Qz869 Qzaf Qz1d8 Qz1e2 Qzc7 Qz7cd Qz248 Qz15 Qz1693.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz1692 Qz1695 Qz5d7 Qz463 Qz633 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa.
Import Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200.
Import Qz206 Qz1d0 Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0.
Import Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6.
Import Qz483 Qzee8 Qz4d0 Qz4c7 Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d.
Import Qze13 Qz2ef Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0.
Import Qzef2 Qz505 Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4.
Import Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7.
Import Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469.
Import Qz468 Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc.
Import Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1694 Qz1053 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987.
Import Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7.
Import Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c.
Import Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2.
Import Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1.
Import Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4.
Import Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008.
Import Qz100a Qz1de Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz1d6 Qz128.
Import Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz2d4 Qz4f8 Qz789 Qz2e6.
Import Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz466 Qz259 Qzeff Qzf00.
Import Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012.
Import LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019 Qz101a Qz101b.
Import Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c Qz168d Qz101d Qz101f.
Import Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01.
Import Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb.
Import Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564.
Import Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485.
Import Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576.
Import Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f.
Import Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8.
Import Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c.
Import Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d.
Import Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf.
Import Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1.
Import Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9.
Import Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c.
Import Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc.
Import Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76 Qz1696 Qz381 Qzff.
Import Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5.
Import Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab.
Import Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1 Qz22 Qz76.
Import Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8.
Import Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313 Qz25e Qz46b.
Import Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Continuation-record stores: right after frame_open, cur_cont is the fresh record at scratch_ptr,
   inside the ordered scratch arena. The tracker keeps that fact across statements and callees
   that preserve cur_cont, and requires every cur_cont-based store to occur while it holds, within
   104 bytes of the record. *)
Definition cck:=strlit "cur_cont".
Definition fopen_call(a:prog 64):bool:=match a with panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "frame_open") |_=>false end.
Definition cpost(d:nat)(fl:bool)(a:prog 64):bool:=fopen_call a || (fl && gk d cck a).
Fixpoint ctr(d:nat)(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctr d se fl a && ctr d se(cpost d fl a)b
| If _ a b=>ctr d se fl a && ctr d se fl b
| While _ b=>ctr d se(fl && gk d cck b)b
| Dec y sh _ b=>ctr d((y,sh)::se)fl b
| DecCall y sh f _ b=>ctr d((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && preserves_key cck d f))b
| panLang.Call o f _=>match o with Some(_,Some(_,(key,h)))=>ctr d(srem key se)(fl && preserves_key cck d f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && (c+1<=?104) else true |None=>true end
| _=>true end.
Definition fopen_obs(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "frame_open") |_=>false end.













Lemma entry_sok {F}(s:state 64 F) f args bd ls rt:code s=guest_table ->Qz1d0.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & Lk & _);unfold lookup_code in Lk;rewrite C in Lk.
unfold params;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate Lk].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in Lk;[injection Lk as <- <- <-|discriminate Lk].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
Qed.

Section CT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->fopen_obs q=true ->mapped s /\guest_arenas s.








End CT.

(* Class theorem: a cur_cont-based store in an activation of a function passing the tracker,
   entered from a state reached from root, misses every word below scratchStart, given ordered
   arenas at the frame_open calls of the run. *)



(* For cur_cont stores outside the tracker (process_message after depth0_prepare, the entry stores of
   frame_start and frame_exception): given the record bounds at the store state, the store misses
   every word below scratchStart. The value size is taken syntactically (constants). *)
End Qz1697.

Module Qz1698.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1258 Qzc1 Qzed Qzecf Qz869 Qzaf Qz1d8 Qz1e2 Qzc7 Qz7cd Qz248 Qz15 Qz1693 Qz1697 Qz257 Qz957.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz1692 Qz1695 Qz5d7 Qz463 Qz633 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa.
Import Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200.
Import Qz206 Qz1d0 Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0.
Import Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6.
Import Qz483 Qzee8 Qz4d0 Qz4c7 Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d.
Import Qze13 Qz2ef Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0.
Import Qzef2 Qz505 Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4.
Import Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7.
Import Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469.
Import Qz468 Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc.
Import Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1694 Qz1053 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987.
Import Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7.
Import Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c.
Import Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2.
Import Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1.
Import Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4.
Import Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008.
Import Qz100a Qz1de Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz1d6 Qz128.
Import Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz2d4 Qz4f8 Qz789 Qz2e6.
Import Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz466 Qz259 Qzeff Qzf00.
Import Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012.
Import LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019 Qz101a Qz101b.
Import Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c Qz168d Qz101d Qz101f.
Import Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01.
Import Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb.
Import Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564.
Import Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485.
Import Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576.
Import Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f.
Import Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8.
Import Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c.
Import Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d.
Import Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf.
Import Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1.
Import Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9.
Import Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c.
Import Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc.
Import Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76 Qz1696 Qz381 Qzff.
Import Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5.
Import Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab.
Import Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1 Qz22 Qz76.
Import Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8.
Import Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313 Qz25e Qz46b.
Import Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The cur_cont tracker with a depth-free keep check: callowK holds for functions whose call closure
   writes no cur_cont (reach fixpoint), and callow_table checks the closure condition for every
   function. *)
Fixpoint writes_g(g:varname)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>writes_g g a||writes_g g b
| While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>writes_g g b
| panLang.Call(Some(Some(Global,k),h))_ _=>bool_decide(k=g)||match h with Some(_,(_,b))=>writes_g g b |None=>false end
| panLang.Call(Some(_,Some(_,(_,b))))_ _=>writes_g g b
| Assign Global k _=>bool_decide(k=g)
| _=>false end.
Definition fnames:=map fst(functions guestAst).
Definition inl(l:list funname)(f:funname):bool:=existsb(fun g=>bool_decide(g=f))l.
Fixpoint grow(n:nat)(R:list funname):list funname:=match n with O=>R |S n=>
grow n(R++List.filter(fun f=>negb(inl R f) && existsb(inl R)(callees(body_named f)))fnames) end.
Definition cur_reach:=Eval vm_compute in grow 40(List.filter(fun f=>writes_g cck(body_named f))fnames).
Definition callowK(f:funname):bool:=negb(inl cur_reach f).


(* A handler that never completes normally: a handled call that completes normally did so through
   the callee's own normal return. *)
Fixpoint nofall(p:prog 64):bool:=match p with
| panLang.Return _|Raise _ _=>true
| Seq a b=>nofall a || nofall b
| If _ a b=>nofall a && nofall b
| _=>false end.


Definition dest_ok(dst:option(varkind*varname)):bool:=match dst with Some(Global,k)=>negb(bool_decide(k=cck)) |_=>true end.
Definition handled_ok(a:prog 64):bool:=match a with panLang.Call(Some(dst,Some(_,(_,h))))f _=>callowK f && nofall h && dest_ok dst |_=>false end.




Fixpoint kk(p:prog 64):bool:=keeps_key cck callowK p || handled_ok p || match p with
| Seq a b=>kk a && kk b
| If _ a b=>kk a && kk b
| Dec _ _ _ b=>kk b
| DecCall _ _ f _ b=>callowK f && kk b
| _=>false end.


Definition kpost(fl:bool)(a:prog 64):bool:=fopen_call a || (fl && kk a).
Fixpoint ctk(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctk se fl a && ctk se(kpost fl a)b
| If _ a b=>ctk se fl a && ctk se fl b
| While _ b=>ctk se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctk((y,sh)::se)fl b
| DecCall y sh f _ b=>ctk((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>match o with Some(_,Some(_,(key,h)))=>ctk(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && (c+1<=?104) else true |None=>true end
| _=>true end.



Section CK.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->fopen_obs q=true ->mapped s /\guest_arenas s.








End CK.

(* Class theorem for the closure-based tracker; process_message passes it (process_message_tracked),
   covering its cur_cont store after depth0_prepare and state_snapshot. *)
End Qz1698.

Module Qz1699.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1258 Qzc1 Qzed Qzecf Qz869 Qzaf Qz1d8 Qz1e2 Qzc7 Qz7cd Qz248 Qz15 Qz1693 Qz1697 Qz257 Qz957 Qz1698.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz1692 Qz1695 Qz5d7 Qz463 Qz633 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa.
Import Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200.
Import Qz206 Qz1d0 Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0.
Import Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6.
Import Qz483 Qzee8 Qz4d0 Qz4c7 Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d.
Import Qze13 Qz2ef Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0.
Import Qzef2 Qz505 Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4.
Import Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7.
Import Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469.
Import Qz468 Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc.
Import Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1694 Qz1053 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987.
Import Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7.
Import Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c.
Import Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2.
Import Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1.
Import Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4.
Import Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008.
Import Qz100a Qz1de Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz1d6 Qz128.
Import Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz2d4 Qz4f8 Qz789 Qz2e6.
Import Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz466 Qz259 Qzeff Qzf00.
Import Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012.
Import LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019 Qz101a Qz101b.
Import Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c Qz168d Qz101d Qz101f.
Import Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01.
Import Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb.
Import Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564.
Import Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485.
Import Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576.
Import Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f.
Import Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8.
Import Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c.
Import Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d.
Import Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf.
Import Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1.
Import Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9.
Import Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c.
Import Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc.
Import Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76 Qz1696 Qz381 Qzff.
Import Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5.
Import Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab.
Import Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1 Qz22 Qz76.
Import Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8.
Import Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313 Qz25e Qz46b.
Import Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* frame_start's entry store: frame_start is called only from start_child and process_message, and
   ctkn requires the fresh-record flag at every call to frame_start. Its body is checked with the
   flag set on entry. *)
Fixpoint ctkn(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctkn se fl a && ctkn se(kpost fl a)b
| If _ a b=>ctkn se fl a && ctkn se fl b
| While _ b=>ctkn se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctkn((y,sh)::se)fl b
| DecCall y sh f _ b=>(negb(bool_decide(f=strlit "frame_start")) || fl) && ctkn((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>(negb(bool_decide(f=strlit "frame_start")) || fl) && match o with Some(_,Some(_,(key,h)))=>ctkn(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && (c+1<=?104) else true |None=>true end
| _=>true end.




Section CKN.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->fopen_obs q=true ->mapped s /\guest_arenas s.










End CKN.



(* A cur_cont store inside a frame_start activation, entered from a call in an activation of a
   ctkn-checked caller, misses every word below scratchStart. *)
End Qz1699.

Module Qz169a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1258 Qzc1 Qzed Qzecf Qz869 Qzaf Qz1d8 Qz1e2 Qzc7 Qz7cd Qz248 Qz15 Qz1693 Qz1697 Qz257 Qz957 Qz1698.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz1692 Qz1695 Qz5d7 Qz463 Qz633 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa.
Import Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200.
Import Qz206 Qz1d0 Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0.
Import Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6.
Import Qz483 Qzee8 Qz4d0 Qz4c7 Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d.
Import Qze13 Qz2ef Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0.
Import Qzef2 Qz505 Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4.
Import Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7.
Import Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469.
Import Qz468 Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc.
Import Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1694 Qz1053 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987.
Import Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7.
Import Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c.
Import Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2.
Import Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1.
Import Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4.
Import Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008.
Import Qz100a Qz1de Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz1d6 Qz128.
Import Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz2d4 Qz4f8 Qz789 Qz2e6.
Import Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz466 Qz259 Qzeff Qzf00.
Import Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012.
Import LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019 Qz101a Qz101b.
Import Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c Qz168d Qz101d Qz101f.
Import Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01.
Import Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb.
Import Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564.
Import Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485.
Import Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576.
Import Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f.
Import Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8.
Import Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c.
Import Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d.
Import Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf.
Import Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1.
Import Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9.
Import Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c.
Import Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc.
Import Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76 Qz1696 Qz381 Qzff.
Import Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5.
Import Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab.
Import Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1 Qz22 Qz76.
Import Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8.
Import Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313 Qz25e Qz46b.
Import Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qz1699 Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100d Qz100f Qz1010 Qzf02.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* R3: frame_exception's `st cur_cont + 32, 1`. frame_exception is called only from frame_start
   (failure path, before frame_start moves cur_cont) and from run_frames' rf_handler. Its body passes
   ctkn from the flag "cur_cont holds a record in [scratchStart, scratchEnd]", so each case reduces
   to that flag at the frame_exception call state. *)
Definition fexc:=strlit "frame_exception".






(* Arena pointers at every reached frame_exception call. *)







(* The run_frames invariant gives the flag: cur_cont = rec, rec+104<=ev<=scratchEnd-280 by the
   chain top, and scratchStart<=frame_mem_ptr<=scratch_ptr<=rec by the arenas and scratch_order. *)


(* pop_branch_low's handler invariant: the finish_child evm-exception postcondition (Pz, Oz in
   pop_branch_low) transfers to the rf_handler state, whose memory and globals are those of z1. *)



(* ctkr r: ctkn with the flag required at calls to r instead of frame_start. *)
Fixpoint ctkr(r:funname)(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctkr r se fl a && ctkr r se(kpost fl a)b
| If _ a b=>ctkr r se fl a && ctkr r se fl b
| While _ b=>ctkr r se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctkr r((y,sh)::se)fl b
| DecCall y sh f _ b=>(negb(bool_decide(f=r)) || fl) && ctkr r((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>(negb(bool_decide(f=r)) || fl) && match o with Some(_,Some(_,(key,h)))=>ctkr r(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && (c+1<=?104) else true |None=>true end
| _=>true end.


Section CKR.
Context {F:Type}(fr:funname)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->fopen_obs q=true ->mapped s /\guest_arenas s.




End CKR.



Section Act.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis C:code en=guest_table.
Hypothesis HOall:forall q0 t,reached root en q0 t ->fopen_obs q0=true ->mapped t /\guest_arenas t.


(* A cur_cont store in the activation of g, entered from a reached call with the flag set,
   when g's body passes ctkn from true. *)


(* The flag at a call to r inside the activation of g, when g's body passes ctkr r. *)


(* The flag at a frame_start call inside a ctkn-checked caller activation entered from false. *)


(* R3, frame_start failure path: caller (start_child or process_message, ctkn from false) ->
   frame_start (ctkr fexc from true) -> frame_exception (ctkn from true). *)


(* R3, run_frames path: at a reached rf_handler call with the run_frames invariant and arena
   pointers (fexc_arenas), the frame_exception store misses every word below scratchStart. *)


End Act.
End Qz169a.

Module Qz169b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1258 Qzc1 Qzed Qzecf Qz869 Qzaf Qz1d8 Qz1e2 Qzc7 Qz7cd Qz248 Qz15 Qz1693 Qz1697 Qz257 Qz957 Qz1698.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz1692 Qz1695 Qz5d7 Qz463 Qz633 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa.
Import Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200.
Import Qz206 Qz1d0 Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0.
Import Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6.
Import Qz483 Qzee8 Qz4d0 Qz4c7 Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d.
Import Qze13 Qz2ef Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0.
Import Qzef2 Qz505 Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4.
Import Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7.
Import Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469.
Import Qz468 Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc.
Import Qzef6 Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1694 Qz1053 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987.
Import Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7.
Import Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c.
Import Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2.
Import Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1.
Import Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4.
Import Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008.
Import Qz100a Qz1de Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz1d6 Qz128.
Import Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz2d4 Qz4f8 Qz789 Qz2e6.
Import Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz466 Qz259 Qzeff Qzf00.
Import Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012.
Import LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019 Qz101a Qz101b.
Import Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c Qz168d Qz101d Qz101f.
Import Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01.
Import Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb.
Import Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564.
Import Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485.
Import Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576.
Import Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f.
Import Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8.
Import Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c.
Import Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d.
Import Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf.
Import Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1.
Import Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9.
Import Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c.
Import Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc.
Import Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76 Qz1696 Qz381 Qzff.
Import Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5.
Import Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab.
Import Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1 Qz22 Qz76.
Import Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8.
Import Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313 Qz25e Qz46b.
Import Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qz1699 Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100d Qz100f Qz1010 Qzf02.
Import Qz169a.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The reached run_frames handler: every rf_handler state that a run_frames activation reaches
   satisfies frame_inv, given frame_inv at the activation's entry. The proof inverts the local
   reach relation along the run_frames spine and reuses rf_iter, disp_run, frag_inv and
   marked_finish_child_evm_R; the other branches cannot reach a frame_exception call. *)
Fixpoint has_fexc(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>has_fexc a || has_fexc b
| While _ b|Dec _ _ _ b=>has_fexc b
| DecCall _ _ f _ b=>bool_decide(f=fexc) || has_fexc b
| panLang.Call o f _=>bool_decide(f=fexc) || match o with Some(_,Some(_,(_,h)))=>has_fexc h |_=>false end
| _=>false end.



















Lemma lreach_dec_inv {F} y sh ex b(e:state 64 F) q x:lreach(Dec y sh ex b)e q x ->
(q=Dec y sh ex b /\x=e) \/exists v,eval e ex=Some v /\sh=shape_of v /\lreach b(set_var y v e)q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(v & Ev & Sh & A)].
- inversion L;subst;right;eexists;split;[eassumption|split;[first[eassumption|reflexivity]|apply lr0]].
- right;exists v;split;[exact Ev|split;[exact Sh|exact(lrs _ _ _ _ _ _ A L)]].
Qed.
Lemma lreach_seq_inv {F} a b(e:state 64 F) q x:lreach(Seq a b)e q x ->
(q=Seq a b /\x=e) \/lreach a e q x \/exists u,evaluate(a,e)=(None,u) /\lreach b u q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|[A|(w & Ew & A)]].
- inversion L;subst;[right;left;apply lr0|right;right;eexists;split;[eassumption|apply lr0]].
- right;left;exact(lrs _ _ _ _ _ _ A L).
- right;right;exists w;split;[exact Ew|exact(lrs _ _ _ _ _ _ A L)].
Qed.
Lemma lreach_if_inv {F} g a b(e:state 64 F) q x:lreach(If g a b)e q x ->
(q=If g a b /\x=e) \/exists w,eval e g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)e q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(w & G & A)].
- inversion L;subst;right;eexists;split;[eassumption|apply lr0].
- right;exists w;split;[exact G|exact(lrs _ _ _ _ _ _ A L)].
Qed.
Lemma lreach_call_inv {F} o f args(e:state 64 F) q x:lreach(panLang.Call o f args)e q x ->
(q=panLang.Call o f args /\x=e) \/exists dst tag key h body ls rt exn u sh,o=Some(dst,Some(tag,(key,h))) /\entry_call e f args body ls rt /\
evaluate(body,set_locals ls(dec_clock e))=(Some(Exception tag exn),u) /\FLOOKUP(eshapes e)tag=Some sh /\shape_of exn=sh /\
is_valid_value e Local key exn=true /\lreach h(set_var key exn(set_locals(locals e)u))q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(dst & tag & key & h & body & ls & rt & exn & u0 & sh & Eo & En & Bb & Sp & Sx & Vv & A)].
- inversion L;subst;right;do 10 eexists;split;[reflexivity|].
do 5(split;[first[eassumption|reflexivity]|]);apply lr0.
- right;exists dst,tag,key,h,body,ls,rt,exn,u0,sh;do 6(split;[assumption|]);exact(lrs _ _ _ _ _ _ A L).
Qed.
Inductive witer {F}(g:exp 64)(p:prog 64)(e:state 64 F):state 64 F->Prop:=
| wi0:witer g p e e
| wi1 w wv r u:witer g p e w ->eval w g=Some(ValWord wv) ->wv<>n2w 0 ->clock w<>0 ->evaluate(p,dec_clock w)=(r,u) ->(r=None \/r=Some Continue) ->witer g p e u.
Lemma lreach_while_inv {F} g p(e:state 64 F) q x:lreach(While g p)e q x ->exists w,witer g p e w /\
((q=While g p /\x=w) \/exists wv,eval w g=Some(ValWord wv) /\wv<>n2w 0 /\clock w<>0 /\lreach p(dec_clock w)q x).
Proof.
induction 1 as[|p0 s q u R IH L];[exists e;split;[apply wi0|left;split;reflexivity]|].
destruct IH as(w & Wi & [[-> ->]|(wv & G & Nz & Ck & A)]).
- inversion L;subst.
+ eexists;split;[exact Wi|right;eexists;split;[eassumption|split;[eassumption|split;[eassumption|apply lr0]]]].
+ eexists;split;[eapply wi1;eassumption|left;split;reflexivity].
- exists w;split;[exact Wi|right;exists wv;split;[exact G|split;[exact Nz|split;[exact Ck|exact(lrs _ _ _ _ _ _ A L)]]]].
Qed.




Section RH.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.


(* disp_run's callee summary, rebuilt from the exported disp_run. *)


(* Every node a disp_ok Off fragment locally reaches either calls no frame_exception, or is
   disp_ok in some phase, with frame_inv when the phase is Off. *)
Definition dinv(q:prog 64)(x:state 64 F):=has_fexc q=false \/exists ph,disp_ok ph q=true /\(ph=Off ->frame_inv base oev ocont x).






(* rf_pop: the frame_exception call reached in the finish_child handler. *)






(* One loop iteration: both frame_exception calls (dispatch handler and finish_child handler). *)


(* The reached run_frames handlers: every frame_exception call that a run_frames activation,
   entered with frame_inv, locally reaches has frame_inv at the call state. *)


End RH.
End Qz169b.

Module Qz169c.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qz1d6 Qz128 Qz166 Qz171 Qz12c Qzfa.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8.
Import Parameters.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1017 Qz1018.
Import Qz1019 Qz1690 Qz168f Qz248 Qz459 Qz1691 Qz4ae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section PmEntry.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.


Ltac feed H:=repeat lazymatch type of H with
| forall _:word 64,_=>fail
| forall _:funname->bool,_=>specialize(H W)
| forall _:_,_=>specialize(H ltac:(assumption)) end.

(* A finish selector reached from a process_message activation entered as pm_low requires (pm_open_ready) has the
   ordered frame stack: the guard and depth0_prepare branch cannot reach it, the base frame_open gives frame_inv
   (as in pm_low), depth_low keeps it through a completed depth branch, and pm_rest_selector finishes. *)


End PmEntry.
End Qz169c.

Module Qz169d.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qz1d6 Qz128 Qz166 Qz171 Qz12c Qzfa.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8.
Import Parameters.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1017 Qz1018.
Import Qz1019 Qz1690 Qz168f Qz248 Qz459 Qz1691 Qz4ae.
Import Qz169b.
Import alignment.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import Qz1257 Qz165e Qz1258 Qzc1 Qzed Qzecf Qz1e2 Qz7cd Qz15 Qz1693 Qz1697 Qz1698.
Import Qz1692 Qz1695 Qz5d7 Qz463 Qz633 Qz2da Qz9f4 Qzd9e Qz3c6 Qz1037 Qz96 Qzd9f.
Import Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1a0 Qz9b.
Import Qze74 Qzee7 Qz2e8 Qz361 Qz6f Qzeb Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz489 Qze0d Qze13 Qz160 Qz133 Qzeec Qzeed.
Import Qz487 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4.
Import Qzf36 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qzfe5 SiteEm.
Import Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfef.
Import HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff.
Import Qz1027 Qz2e9 Qz1028 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz2c1.
Import Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1694 Qz1053 Qzc8c Qz432.
Import Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz5d6 Qz5d8 Qz168a Qz1684.
Import Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987 Qz988.
Import Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d.
Import Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c Qz310 Qz9af.
Import Qz993 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec.
Import Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1 Qz795.
Import Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81.
Import Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008 Qz100a Qz1de Qz5cb.
Import Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz101a Qz101b Qz4b2.
Import Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b.
Import Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518.
Import Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02.
Import Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559.
Import Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a.
Import Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12.
Import Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9.
Import Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f.
Import Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16.
Import Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66.
Import Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7.
Import Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b.
Import Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39.
Import Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb.
Import Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11.
Import Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba.
Import Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76 Qz1696 Qz381 Qzff Qz9a.
Import Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5 Qz2ff.
Import Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab.
Import Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1 Qz22 Qz76 Qz2c0.
Import Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6 Qz3f5.
Import Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458 Qz41f.
Import Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313 Qz25e Qz46b Qz46f.
Import Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470 Qz1699 Qzf06 Qz491.
Import Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169a Qz169c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The run_frames frame_exception sites of an initialized process_message activation: from a
   process_message activation entered as pm_low requires (pm_open_ready), the run_frames call it
   locally reaches has frame_inv (base frame_open, depth branch, snapshot, the cur_cont+24 store and
   frame_start keep it, as in pm_entry_selector), and every frame_exception call that the run_frames
   activation locally reaches then has frame_inv by rf_fexc_inv. *)
Fixpoint hasc(r:funname)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>hasc r a || hasc r b
| While _ b|Dec _ _ _ b=>hasc r b
| DecCall _ _ f _ b=>bool_decide(f=r) || hasc r b
| panLang.Call o f _=>bool_decide(f=r) || match o with Some(_,Some(_,(_,h)))=>hasc r h |_=>false end
| _=>false end.
Lemma lchild_hasc {F} r p(s:state 64 F) q u:lchild p s q u ->hasc r q=true ->hasc r p=true.
Proof.
destruct 1;cbn[hasc];intros Hq;
first[exact Hq|rewrite Hq;reflexivity|rewrite Hq;apply orb_true_r|destruct(negb _);rewrite Hq;[reflexivity|apply orb_true_r]].
Qed.
Lemma lreach_hasc {F} r root(e:state 64 F) q x:lreach root e q x ->hasc r q=true ->hasc r root=true.
Proof. induction 1 as[|p s q u R IH L];[auto|intros Hq;exact(IH(lchild_hasc r p s q u L Hq))]. Qed.
Lemma hasc_here r q args:calls_here q r args ->hasc r q=true.
Proof.
intros H;destruct q;cbn[calls_here]in H;try contradiction;destruct H as[-> _];cbn[hasc];
rewrite bool_decide_eq_true_2 by reflexivity;reflexivity.
Qed.
Lemma no_call_reach {F} r p(e x:state 64 F) q args:lreach p e q x ->calls_here q r args ->hasc r p=false ->False.
Proof. intros L Hq N;rewrite(lreach_hasc r p e q x L(hasc_here r q args Hq))in N;discriminate N. Qed.
Lemma lreach_deccall_inv {F} k sh f args b(e:state 64 F) q x:lreach(DecCall k sh f args b)e q x ->
(q=DecCall k sh f args b /\x=e) \/exists body ls rt val u,Qz1d0.entry_call e f args body ls rt /\
evaluate(body,set_locals ls(dec_clock e))=(Some(panSem.Return val),u) /\shape_of val=sh /\shape_of val=rt /\
lreach b(set_var k val(set_locals(locals e)u))q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(body & ls & rt & val & u0 & En & Bb & S1 & S2 & A)].
- inversion L;subst;right;do 5 eexists;do 4(split;[first[eassumption|reflexivity]|]);apply lr0.
- right;exists body,ls,rt,val,u0;do 4(split;[assumption|]);exact(lrs _ _ _ _ _ _ A L).
Qed.
Lemma plain_call_none {F}(y y':state 64 F) f args:evaluate(panLang.Call(Some(None,None))f args,y)=(None,y') ->
exists pc ls sh v u,Qz1d0.entry_call y f args pc ls sh /\evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),u) /\
shape_of v=sh /\y'=set_locals(locals y)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock y=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[o u]eqn:B.
destruct o as[[| | | |v|tag exn|event]|];try discriminate E.
destruct(negb _)eqn:Sh in E;[discriminate E|];apply Bool.negb_false_iff,bool_decide_spec in Sh.
injection E as <-;exists pc,ls,sh,v,u;split;[exists vs;auto|split;[exact B|split;[first[exact Sh|exact(eq_sym Sh)]|reflexivity]]].
Qed.

Section PmFexc.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
Qz1d0.entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
Qz1d0.entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.


Ltac feed H:=repeat lazymatch type of H with
| forall _:word 64,_=>fail
| forall _:funname->bool,_=>specialize(H W)
| forall _:_,_=>specialize(H ltac:(assumption)) end.







Lemma skip_run(y:state 64 F):evaluate(panLang.Skip,y)=(None,y).
Proof. rewrite evaluate_eqn;reflexivity. Qed.
(* The run_frames call of an initialized process_message activation has frame_inv. *)


(* Composition: every frame_exception call that the run_frames activation of an initialized
   process_message activation locally reaches has frame_inv. *)


(* R3 at the run_frames handlers of an initialized process_message activation: the
   frame_exception cur_cont store misses every word below scratchStart, given the arena pointers
   at the frame_exception call (fexc_arenas) and mapped/guest_arenas at frame_open observers. *)


End PmFexc.
End Qz169d.

Module Qz169e.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qz1d6 Qz128 Qz166 Qz171 Qz12c Qzfa.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8.
Import Parameters.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1017 Qz1018.
Import Qz1019 Qz1690 Qz168f Qz248 Qz459 Qz1691 Qz4ae Qz169c Qz101a Qz206.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import alist.

Definition pm_name:=strlit "process_message".
Definition rf_allowed f:=negb(bool_decide(f=strlit "run_frames")).
(* Every function other than process_message and run_frames excludes the selector and never calls run_frames;
   process_message is the only caller of run_frames. *)





Definition pm_entry_ok(it:funname*(list(varname*shape)*(prog 64*shape))):bool:=
bool_decide(fst it=pm_name) ||negb(rf_allowed(fst it)) ||excludes_site sel_mark rf_allowed(fst(snd(snd it))).




Strategy opaque [pm_entry_ok].
Local Transparent guest_table.


Local Opaque guest_table.






(* Every point reached from a root that excludes the selector (calls to process_message allowed) is still excluded
   or lies inside a process_message activation entered on the way. *)



(* A process_message activation that is ready in the sense of BoMessageRuns.process_run_ready (the instantiation of
   pm_low used by process_message_word) has the ordered frame stack at each finish selector it reaches. *)



(* Composed: at every finish selector reached from a root that excludes it outside process_message, given readiness of
   each reached process_message activation, the ordered frame stack holds. *)




(* The initialized instance: SourceEntry.entry_call. *)
End Qz169e.

Module Qz169f.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qz1d6 Qz128 Qz166 Qz171 Qz12c Qzfa.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8.
Import Parameters.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1017 Qz1018.
Import Qz1019 Qz1690 Qz168f Qz248 Qz459 Qz1691 Qz4ae.
Import Qz169b.
Import alignment.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import Qz1257 Qz165e Qz1258 Qzc1 Qzed Qzecf Qz1e2 Qz7cd Qz15 Qz1693 Qz1697 Qz1698.
Import Qz1692 Qz1695 Qz5d7 Qz463 Qz633 Qz2da Qz9f4 Qzd9e Qz3c6 Qz1037 Qz96 Qzd9f.
Import Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1a0 Qz9b.
Import Qze74 Qzee7 Qz2e8 Qz361 Qz6f Qzeb Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz489 Qze0d Qze13 Qz160 Qz133 Qzeec Qzeed.
Import Qz487 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4.
Import Qzf36 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qzfe5 SiteEm.
Import Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfef.
Import HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff.
Import Qz1027 Qz2e9 Qz1028 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz2c1.
Import Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1694 Qz1053 Qzc8c Qz432.
Import Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz5d6 Qz5d8 Qz168a Qz1684.
Import Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987 Qz988.
Import Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d.
Import Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c Qz310 Qz9af.
Import Qz993 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec.
Import Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1 Qz795.
Import Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81.
Import Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008 Qz100a Qz1de Qz5cb.
Import Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz101b Qz4b2.
Import Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b.
Import Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518.
Import Qz822 Qzc41 Qz157f Qza27 Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02.
Import Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559.
Import Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a.
Import Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12.
Import Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9.
Import Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f.
Import Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16.
Import Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66.
Import Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7.
Import Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b.
Import Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39.
Import Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb.
Import Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11.
Import Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba.
Import Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76 Qz1696 Qz381 Qzff Qz9a.
Import Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5 Qz2ff.
Import Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab.
Import Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1 Qz22 Qz76 Qz2c0.
Import Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6 Qz3f5.
Import Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458 Qz41f.
Import Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313 Qz25e Qz46b Qz46f.
Import Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470 Qz1699 Qzf06 Qz491.
Import Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169a Qz169c.
Import Qz169d Qza14 Qz101a Qz1690.
Import Qz9e8 Qz1021 Qz169e Qz476.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* R3 as an observed store: every cur_cont store executed in a frame_exception activation that is
   reached inside a process_message activation entered from a reached call (with selector_run_ready
   at that entry) misses every word below scratchStart. activation_split on the frame_exception call
   names its caller: run_frames (whose call sits in the process_message body itself) or frame_start
   (called from the process_message body or from a start_child activation); a nested process_message
   activation is unreachable. *)
Local Transparent guest_table.
Lemma entry_in {F}(s:state 64 F) f args b ls rt:code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->
exists ps sh,List.In(f,(ps,(b,sh)))(functions guestAst).
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[b' sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _ _.
exists ps,sh;unfold guest_table in D;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate D];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;exact H.
Qed.
Local Opaque guest_table.
















(* No process_message call is reached inside a process_message activation. *)


Lemma lookup_body {F}(s:state 64 F) f args b ls rt ps bb sh:code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->
FLOOKUP guest_table f=Some(ps,(bb,sh)) ->b=bb.
Proof.
intros C(vs & _ & L & _) Lk;unfold lookup_code in L;rewrite C,Lk in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
Qed.
Lemma fs_lookup:exists ps,FLOOKUP guest_table(strlit "frame_start")=Some(ps,(function_body guestFn_frame_start,One)).
Proof. eexists;vm_compute;reflexivity. Qed.




Lemma reach_code {F}(e:state 64 F) p q u:code e=guest_table ->reached p e q u ->code u=guest_table.
Proof. intros C R;exact(path_code _ _ C _ _ R). Qed.
End Qz169f.

Module Qz16a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1693 Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e.
Import Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0.
Import Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74.
Import Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0.
Import Qz4c7 Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef.
Import Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b.
Import Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb.
Import Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468.
Import Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6.
Import Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633.
Import Qzc8c Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a.
Import Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a.
Import Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23.
Import Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342.
Import Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9.
Import Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1.
Import Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007.
Import Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8.
Import Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc.
Import Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327.
Import Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769.
Import Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5.
Import Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef.
Import Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e.
Import Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d.
Import Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508.
Import Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d.
Import Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49.
Import Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7.
Import Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d.
Import Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd.
Import Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208.
Import Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d.
Import Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309.
Import Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3.
Import Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Parameter propagation, activation level. With no summarized calls (isW false) every reached
   site lies in a checked activation, so span contracts (spec) carry the lower band from each
   caller's arguments into the callee's parameters. The root is a function body entered at a
   state reached from a floor-checked root. *)



Section Param.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable want:exp 64->exp 64->bool.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(pc:prog 64)(e:state 64 F).
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS[]want se0 en0 [] pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okLo low en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS[]want f=true.





End Param.
End Qz16a0.

Module Qz16a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0 Qz1693.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1693 Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e.
Import Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0.
Import Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74.
Import Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0.
Import Qz4c7 Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef.
Import Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b.
Import Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb.
Import Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468.
Import Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6.
Import Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633.
Import Qzc8c Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a.
Import Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a.
Import Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23.
Import Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342.
Import Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9.
Import Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1.
Import Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007.
Import Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8.
Import Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc.
Import Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327.
Import Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769.
Import Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5.
Import Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef.
Import Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e.
Import Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d.
Import Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508.
Import Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d.
Import Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49.
Import Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7.
Import Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d.
Import Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd.
Import Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208.
Import Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d.
Import Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309.
Import Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3.
Import Qze76.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The span contracts found by fixpoint inference (failing caller obligations blacklisted), stored
   as a literal; their soundness rests only on the checks below. *)
Definition pspec_table:list(funname*list(nat*N)):=[(strlit "p256_set_affine", [(0%nat, 96)]); (strlit "p256_ec_add_affine", [(0%nat, 96)]); (strlit "p256_ec_double", [(0%nat, 96)]); (strlit "p256_set_infinity", [(0%nat, 96)]);
(strlit "p256_ec_mul2", [(0%nat, 96)]); (strlit "iso_map_g1", [(0%nat, 144)]); (strlit "swu_g1", [(0%nat, 144)]); (strlit "bls_pairing_exec", [(2%nat, 32)]); (strlit "g2_decode", [(1%nat, 288)]);
(strlit "bls_fp_decode64", [(1%nat, 48)]); (strlit "g1_decode", [(1%nat, 144)]); (strlit "fp12_exp_x", [(0%nat, 576)]); (strlit "fp2_conj", [(0%nat, 96)]); (strlit "fp12_frob", [(0%nat, 576)]);
(strlit "fp12_inv", [(0%nat, 576)]); (strlit "fp6_neg", [(0%nat, 288)]); (strlit "fp12_conj", [(0%nat, 576)]); (strlit "fp2_scale", [(0%nat, 96)]); (strlit "pair_doubling_step", [(1%nat, 192)]);
(strlit "fp2_mul_xi", [(0%nat, 96)]); (strlit "pair_miller_loop", [(0%nat, 576)]); (strlit "fp2_inv", [(0%nat, 96)]); (strlit "g1_normalize", [(0%nat, 96)]); (strlit "fp6_set_one", [(0%nat, 96)]);
(strlit "fp12_set_one", [(0%nat, 96)]); (strlit "fp2_neg", [(0%nat, 96)]); (strlit "g2_neg", [(0%nat, 192)]); (strlit "g2_add", [(0%nat, 192)]); (strlit "g2_set_inf", [(0%nat, 192)]);
(strlit "kzg_neg_scalar", [(1%nat, 32)]); (strlit "fp2_set_one", [(0%nat, 96)]); (strlit "g1_add", [(0%nat, 144)]); (strlit "g1_double", [(0%nat, 144)]);
(strlit "kzg_decompress_g1", [(1%nat, 144)]); (strlit "g1_set_inf", [(0%nat, 144)]); (strlit "kzg_load_g1", [(1%nat, 144)]); (strlit "kzg_point_evaluation_exec", [(1%nat, 31)]);
(strlit "fq12_cast", [(0%nat, 800)]); (strlit "bn254_parse_g2", [(1%nat, 192)]); (strlit "bn254_parse_g1", [(1%nat, 96)]); (strlit "decode_account_from_leaf", [(2%nat, 8)]);
(strlit "ec_to_affine", [(0%nat, 96)]); (strlit "ec_double", [(0%nat, 96)]); (strlit "ec_add_affine", [(0%nat, 96)]); (strlit "ec_set_infinity", [(0%nat, 96)]); (strlit "ec_mul2", [(0%nat, 96)]);
(strlit "ec_set_affine", [(0%nat, 96)]); (strlit "secp256k1_decompress_r", [(2%nat, 96)]); (strlit "keccak256", [(2%nat, 32)]); (strlit "process_message", [(0%nat, 56)])].
Fixpoint slook(sm:list(funname*list(nat*N)))(f:funname):list(nat*N):=match sm with []=>[] |(g,l)::r=>if bool_decide(g=f) then l else slook r f end.
Definition pspec(f:funname):list(nat*N):=slook pspec_table f.
Definition full_closure:=Eval vm_compute in call_closure 20000 [] [strlit "process_message"].






(* Store sites with their checker verdict, by the same recursion as chkw. *)
Section Pairs.
Let stat:renv:=[].
Fixpoint spairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>spairs se env ix a ++ spairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>spairs se env ix a ++ spairs se env ix b
| While g b=>spairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>spairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>spairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>spairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End Pairs.
Definition fn_pairs(f:funname):list(exp 64*exp 64*bool):=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>spairs ps(env0 pspec f)[] bd |None=>[] end.
Definition all_pairs:=Eval vm_compute in List.concat(map fn_pairs full_closure).










(* Coverage over the census sites of the process_message closure outside in_wn. *)





(* The parameter class at the actual process_message entry from the message wrapper: given the
   message argument in the band [low, scratchStart-56], every wanted store reached in the run of
   process_message misses every word below the wrapper-entry heap floor. *)
End Qz16a1.

Module Qz16a2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qz4b2 Qz4b6 Qz137 Qz311.
Import Qzd9c.
Import Qzde4 Qz957 Qz257 Qz101b Qz1008 Qz30f.
Open Scope N_scope.
Import Qz101c Qz1257 Qz953.
Import Qz34e Qz4b8 Qz5dc Qz5d7 Qz5d5 Qz30a Qz7b4 Qz7cf Qz432 Qz509 Qz4b7 Qz7d2.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).


Local Opaque guestAst guest_table evaluate.
Definition root_ok(root:prog 64)(mark:prog 64->bool):bool:=
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root &&negb(mark root).
Lemma recover_sole_parent_at {F} root mark parent(start s:state 64 F) q:
(exists f ps rt,FLOOKUP guest_table f=Some(ps,(root,rt))) ->sole_parent mark parent ->root_ok root mark=true ->code start=guest_table ->reached root start q s ->mark q=true ->
exists x,reached root start parent x /\child_run parent x q s.
Proof.
intros(rootName & ps & rootRt & Fn)((D & P) & Only & _ & _) Ro C At M.
unfold root_ok in Ro;apply andb_true_iff in Ro as(Initial & Off);apply negb_true_iff in Off.
destruct(reached_incoming mark _ _ D P root start s q C Initial Off At M) as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C R Matched) as I.
assert(J:List.In p(guest_sites(immediate_mark mark) Qz15.entry_call)).
{ unfold guest_sites in *;apply List.in_or_app;right;apply List.in_app_iff in I as[A|A];[exact(guest_called_sites _ _ _ _ _ Fn p A)|exact A]. }
rewrite Only in J;clear I;rename J into I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_root_ok(root:prog 64)(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true|d::rest=>match descend d p with Some q=>root_ok root(path_mark rest mark) &&route_root_ok root rest mark q|None=>false end end.
Theorem recover_route_at {F} root ds mark body goal(start last:state 64 F):
(exists f ps rt,FLOOKUP guest_table f=Some(ps,(root,rt))) ->unique_route ds mark body goal ->route_root_ok root ds mark body=true ->code start=guest_table ->reached root start goal last ->
exists entry,reached root start body entry /\follows_route ds body entry goal last.
Proof.
intro Fn;revert body;induction ds as[|d rest IH];intros p H Ro C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn [unique_route route_root_ok] in H,Ro;destruct(descend d p) as[b|] eqn:Child;[|contradiction].
destruct H as(Parents & Tail);apply andb_true_iff in Ro as(Ro1 & Ro2).
destruct(IH b Tail Ro2 C R) as(u & At & Steps).
destruct(recover_sole_parent_at _ _ _ _ _ _ Fn Parents Ro1 C At(unique_mark _ _ _ _ Tail)) as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.



Local Opaque guestAst guest_table evaluate.
End Qz16a2.

Module Qz16a3.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qz1d6 Qz128 Qz166 Qz171 Qz12c Qzfa.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5.
Import Qz1e3 Qz256 Qz136 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qz2d0 Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7 Qzfb9 Qz959 Qzfe9 Qz100b Qz1011 Qz30f Qz466 Qz468 Qz259 Qz30a Qz46c Qzefe Qz788 Qz956 Qz955 Qz2ef Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qzaf Qz1018 Qzef5 Qzddd Qz769 Qz869 Qz1d8.
Import Parameters.
Import Qzf09 Qz100d.
Import Qzfea Qzf02 Qz469 Qz1017 Qz1018.
Import Qz1019 Qz1690 Qz168f Qz248 Qz459.
Open Scope N_scope.

Import Qzfd9 Qzefa Qzf00 Qzeff Qzf09 Qz1011 Qz96 Qz136 Qz956.
Import alignment.
Import lemmas.
Local Opaque evaluate guest_table.

(* Residual marked-cell obligations from store sites. Every marked cell lies at or above the current record rec
   (marked_cells rec ev = [rec,rec+24) u [rec+48,rec+64) u [ev+280,..), with rec+104<=ev). A residual word store is
   safe when it writes a known-size value into the record's own fields [rec+24,rec+48) or [rec+64,rec+104)
   (rec_field_site, reflected), or when its range ends at or below rec; a byte store when it lies below rec. *)









Lemma byte_align_le(w:word 64):w2n(byte_align w)<=w2n w.
Proof.
unfold byte_align;rewrite w2n_align;change(w2n w/8*8<=w2n w).
pose proof(N.mul_div_le(w2n w)8 ltac:(lia));lia.
Qed.

Section Sites.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F).
Hypothesis C0:code start=guest_table.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.






End Sites.
End Qz16a3.

Module Qz16a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1694 Qz1053 Qz255 Qz16a3.
Import lemmas.
Import list.
Import alist.
Import SourceSemantics.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957.
Import Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956.
Import CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509.
Import Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033.
Import Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee.
Import Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7.
Import Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954.
Import Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869 Qz466 Qz30a Qz259 Qzeff Qzf00 Qzf03.
Import Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells.
Import Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz100d Qzf02 Qz1019 Qz1690 Qz168f Qz459.
Import Qzfd9.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Interval avoidance: a tracked region [p,p+c) keeps clear of every protected word a (a+8<=p or
   p+c<=a). The lower band is the case P a := a+8<=L. Avoidance also covers regions pinned below
   the protected words, and a global still holding 0. *)
Definition avoids(P:word 64->Prop)(p c:N):=forall a,P a ->w2n a+8<=p \/p+c<=w2n a.


Definition okAv {F}(P:word 64->Prop)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->avoids P(w2n p)c.
Definition okGAv {F}(P:word 64->Prop)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->avoids P(w2n p)c.


















Section AvW.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.


Section AvAct.
Context {F:Type}(H L:N)(P:word 64->Prop)(b:prog 64)(e:state 64 F).
Hypothesis PL:forall a,P a ->w2n a+8<=L.
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGAv P stat s.




End AvAct.


End AvW.
End Qz16a4.

Module Qz16a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1693 Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e.
Import Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0.
Import Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74.
Import Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0.
Import Qz4c7 Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef.
Import Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b.
Import Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb.
Import Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468.
Import Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6.
Import Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633.
Import Qzc8c Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a.
Import Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a.
Import Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23.
Import Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342.
Import Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9.
Import Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1.
Import Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007.
Import Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8.
Import Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc.
Import Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327.
Import Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769.
Import Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5.
Import Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef.
Import Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e.
Import Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d.
Import Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508.
Import Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d.
Import Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49.
Import Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7.
Import Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d.
Import Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd.
Import Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208.
Import Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d.
Import Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309.
Import Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3.
Import Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Function-indexed activations: each checked activation records the function whose body it runs,
   so the site filter can be chosen per function. *)
Section ParamF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Inductive actf:funname->prog 64->state 64 F->prog 64->state 64 F->Prop:=
| af0 q u:lreach pc e q u ->actf f0 pc e q u
| af1 g b0 e0 p s f args bd ls rt q u:actf g b0 e0 p s ->calls_here p f args ->Qz1d0.entry_call s f args bd ls rt ->
lreach bd(set_locals ls(dec_clock s))q u ->actf f bd(set_locals ls(dec_clock s))q u.




Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS[](wantf f0)se0 en0 [] pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okLo low en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS[](wantf f)f=true.






End ParamF.
End Qz16a5.

Module Qz16a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0 Qz16a5 Qz16a4.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1693 Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e.
Import Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0.
Import Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74.
Import Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0.
Import Qz4c7 Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef.
Import Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b.
Import Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb.
Import Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468.
Import Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6.
Import Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633.
Import Qzc8c Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a.
Import Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a.
Import Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23.
Import Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342.
Import Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9.
Import Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1.
Import Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007.
Import Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8.
Import Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc.
Import Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327.
Import Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769.
Import Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5.
Import Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef.
Import Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e.
Import Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d.
Import Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508.
Import Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d.
Import Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49.
Import Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7.
Import Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d.
Import Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd.
Import Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208.
Import Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d.
Import Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309.
Import Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3.
Import Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Function-indexed activations with interval avoidance and a global table stat whose regions are
   assumed to avoid the protected words at every reached state. *)
Section AvoidF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Variable stat:renv.
Variable P:word 64->Prop.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Hypothesis PLow:forall a,P a ->w2n a+8<=low.
Hypothesis HGall:forall q(u:state 64 F),reached pc e q u ->okG scratchStart stat u.
Hypothesis HGav:forall q(u:state 64 F),reached pc e q u ->okGAv P stat u.
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS stat(wantf f0)se0 en0 [] pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okAv P en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS stat(wantf f)f=true.








End AvoidF.
End Qz16a6.

Module Qz16a7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0 Qz16a5 Qz1693 Qz16a1 Qz16a4 Qz16a6 Qz257.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6.
Import Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7.
Import Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160.
Import Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a.
Import Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec.
Import RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1.
Import Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c.
Import Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa.
Import Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028.
Import Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a.
Import Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1.
Import Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862.
Import Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6.
Import Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26.
Import Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2.
Import Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca.
Import Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7.
Import Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009.
Import Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4.
Import Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869.
Import Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9.
Import Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019.
Import Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c.
Import Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78.
Import Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150.
Import Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d.
Import Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8.
Import Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848.
Import Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33.
Import Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637.
Import Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e.
Import Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6.
Import Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0.
Import Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8.
Import Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b.
Import Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42.
Import Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee.
Import Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Contracts with a global table: the startup-initialized hash buffers and the block record bs.
   None of them is written in the process_message closure. *)
Definition gstat:renv:=[(strlit "keccak_pad",136);(strlit "sha_pad",128);(strlit "rmd_tab",160);(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128);(strlit "bs",80)].
Definition gspec_table:list(funname*list(nat*N)):=[(strlit "p256_set_affine", [(0%nat, 96)]); (strlit "p256_ec_add_affine", [(0%nat, 96)]); (strlit "p256_ec_double", [(0%nat, 96)]); (strlit "p256_set_infinity", [(0%nat, 96)]);
(strlit "p256_ec_mul2", [(0%nat, 96)]); (strlit "iso_map_g1", [(0%nat, 144)]); (strlit "swu_g1", [(0%nat, 144)]); (strlit "bls_pairing_exec", [(2%nat, 32)]); (strlit "g2_decode", [(1%nat, 288)]);
(strlit "bls_fp_decode64", [(1%nat, 48)]); (strlit "g1_decode", [(1%nat, 144)]); (strlit "fp12_exp_x", [(0%nat, 576)]); (strlit "fp2_conj", [(0%nat, 96)]); (strlit "fp12_frob", [(0%nat, 576)]);
(strlit "fp12_inv", [(0%nat, 576)]); (strlit "fp6_neg", [(0%nat, 288)]); (strlit "fp12_conj", [(0%nat, 576)]); (strlit "fp2_scale", [(0%nat, 96)]); (strlit "pair_doubling_step", [(1%nat, 192)]);
(strlit "fp2_mul_xi", [(0%nat, 96)]); (strlit "pair_miller_loop", [(0%nat, 576)]); (strlit "fp2_inv", [(0%nat, 96)]); (strlit "g1_normalize", [(0%nat, 96)]); (strlit "fp6_set_one", [(0%nat, 96)]);
(strlit "fp12_set_one", [(0%nat, 96)]); (strlit "fp2_neg", [(0%nat, 96)]); (strlit "g2_neg", [(0%nat, 192)]); (strlit "g2_add", [(0%nat, 192)]); (strlit "g2_set_inf", [(0%nat, 192)]);
(strlit "kzg_neg_scalar", [(1%nat, 32)]); (strlit "fp2_set_one", [(0%nat, 96)]); (strlit "g1_add", [(0%nat, 144)]); (strlit "g1_double", [(0%nat, 144)]);
(strlit "kzg_decompress_g1", [(1%nat, 144)]); (strlit "g1_set_inf", [(0%nat, 144)]); (strlit "kzg_load_g1", [(1%nat, 144)]); (strlit "kzg_point_evaluation_exec", [(1%nat, 31)]);
(strlit "fq12_cast", [(0%nat, 800)]); (strlit "bn254_parse_g2", [(1%nat, 192)]); (strlit "bn254_parse_g1", [(1%nat, 96)]); (strlit "ripemd160_block", [(0%nat, 40)]);
(strlit "decode_account_from_leaf", [(2%nat, 8)]); (strlit "ec_to_affine", [(0%nat, 96)]); (strlit "ec_double", [(0%nat, 96)]); (strlit "ec_add_affine", [(0%nat, 96)]);
(strlit "ec_set_infinity", [(0%nat, 96)]); (strlit "ec_mul2", [(0%nat, 96)]); (strlit "ec_set_affine", [(0%nat, 96)]); (strlit "secp256k1_decompress_r", [(2%nat, 96)]);
(strlit "keccak256", [(2%nat, 32)]); (strlit "process_message", [(0%nat, 56)])].
Definition gspec(f:funname):list(nat*N):=slook gspec_table f.
Section GPairs.
Let stat:=gstat.
Fixpoint gpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>gpairs se env ix a ++ gpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>gpairs se env ix a ++ gpairs se env ix b
| While g b=>gpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>gpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>gpairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>gpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End GPairs.












(* The buffer globals are never written inside the closure. *)









(* At the actual process_message entry from the message wrapper: given the buffer table and the
   message argument avoiding the protected words, every store wanted by its activation's function
   misses them. *)
End Qz16a7.

Module Qz16a8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0 Qz16a5 Qz1693 Qz16a1 Qz16a4 Qz16a6 Qz257 Qz16a7 Qzb45 Qz45e Qzb42 Qz428.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6.
Import Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7.
Import Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160.
Import Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a.
Import Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec.
Import RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1.
Import Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c.
Import Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa.
Import Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028.
Import Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a.
Import Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1.
Import Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862.
Import Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6.
Import Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26.
Import Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2.
Import Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca.
Import Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7.
Import Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009.
Import Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4.
Import Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869.
Import Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9.
Import Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019.
Import Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c.
Import Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78.
Import Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150.
Import Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d.
Import Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8.
Import Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848.
Import Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33.
Import Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637.
Import Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e.
Import Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6.
Import Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0.
Import Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8.
Import Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b.
Import Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42.
Import Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee.
Import Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Contracts with the global table of entries whose placement is derived at the call: the SHA and
   Keccak pads and the block record bs. *)
Definition kstat:renv:=[(strlit "keccak_pad",136);(strlit "sha_pad",128);(strlit "bs",80)].




Section KPairs.
Let stat:=kstat.
Fixpoint kpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>kpairs se env ix a ++ kpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>kpairs se env ix a ++ kpairs se env ix b
| While g b=>kpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>kpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>kpairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>kpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End KPairs.












(* The buffer globals are never written inside the closure. *)









(* At the actual process_message entry from the message wrapper: given the buffer table and the
   message argument avoiding the protected words, every store wanted by its activation's function
   misses them. *)



(* Entry facts for kstat at a reached process_message call: the pads from startup, bs from its
   value. Protected words lie at or above sponge_frontier and clear of the 80-byte block record. *)
End Qz16a8.

Module Qz16a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1694 Qz1053 Qz255 Qz16a3 Qz16a4 Qz16a5 Qz16a6 Qz9a Qz2e9.
Import lemmas.
Import list.
Import alist.
Import SourceSemantics.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957.
Import Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956.
Import CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509.
Import Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033.
Import Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee.
Import Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7.
Import Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954.
Import Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869 Qz466 Qz30a Qz259 Qzeff Qzf00 Qzf03.
Import Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells.
Import Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz100d Qzf02 Qz1019 Qz1690 Qz168f Qz459.
Import Qzfd9.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The avoidance checker with scratch_alloc as a second fresh source: its results sit between
   frame_mem_ptr and scratch_ptr, in the scratch arena above every protected word below the heap
   limit. Upper bound scratchEnd. *)
Definition cbdc3(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")||bool_decide(f=strlit "scratch_alloc") then match args with [a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end |_=>e' end else e'.




Section W.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Fixpoint chks(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chks se env ix a && chks se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chks se env ix a && chks se env ix b
| While g b=>chks se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chks((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok isW wreq spec inS stat env ix f args && chks((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok isW wreq spec inS stat env ix f args && match o with Some(_,Some(_,(key,h)))=>chks(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>if want de dv then match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end else true
| StoreByte de dv=>if want de dv then ptr_ok2 stat env ix de 1 else true
| _=>true end.
Definition fchecks(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chks ps(env0 spec f)[] bd |None=>false end.









Section AvAct.
Context {F:Type}(H L:N)(P:word 64->Prop)(b:prog 64)(e:state 64 F).
Hypothesis PL:forall a,P a ->w2n a+8<=L.
Hypothesis PLs:forall a,P a ->w2n a+8<=scratchStart.
Hypothesis HE:scratchEnd<=H.
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HSc:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "scratch_alloc")args tl)s ->
exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\w2n fp<=w2n sp /\w2n sp<=scratchEnd.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGAv P stat s.




End AvAct.



End W.
End Qz16a9.

Module Qz16aa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0 Qz16a5 Qz16a4 Qz16a6 Qz16a9.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1693 Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e.
Import Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0.
Import Qza0 Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74.
Import Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0.
Import Qz4c7 Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef.
Import Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b.
Import Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb.
Import Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468.
Import Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6.
Import Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633.
Import Qzc8c Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a.
Import Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a.
Import Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23.
Import Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342.
Import Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9.
Import Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1.
Import Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007.
Import Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8.
Import Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc.
Import Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327.
Import Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769.
Import Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5.
Import Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef.
Import Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e.
Import Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d.
Import Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508.
Import Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d.
Import Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49.
Import Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7.
Import Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d.
Import Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd.
Import Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208.
Import Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d.
Import Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309.
Import Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3.
Import Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Function-indexed activations with interval avoidance and a global table stat whose regions are
   assumed to avoid the protected words at every reached state. *)
Section ScratchF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Variable stat:renv.
Variable P:word 64->Prop.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Hypothesis PLow:forall a,P a ->w2n a+8<=low.
Hypothesis PLs:forall a,P a ->w2n a+8<=scratchStart.
Hypothesis HSall:forall y sh args tl(s:state 64 F),reached pc e(DecCall y sh(strlit "scratch_alloc")args tl)s ->
exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\w2n fp<=w2n sp /\w2n sp<=scratchEnd.
Hypothesis HGall:forall q(u:state 64 F),reached pc e q u ->okG scratchEnd stat u.
Hypothesis HGav:forall q(u:state 64 F),reached pc e q u ->okGAv P stat u.
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chks isW wreq spec inS stat(wantf f0)se0 en0 [] pc=true.
Hypothesis Ro:okH scratchEnd en0 e.
Hypothesis Rl:okAv P en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fchecks isW wreq spec inS stat(wantf f)f=true.






End ScratchF.
End Qz16aa.

Module Qz16ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0 Qz16a5 Qz1693 Qz16a1 Qz16a4 Qz16a6 Qz257 Qz16a7 Qzb45 Qz45e Qzb42 Qz428 Qz16a8 Qz16a9 Qz16aa.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6.
Import Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7.
Import Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160.
Import Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a.
Import Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec.
Import RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1.
Import Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c.
Import Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa.
Import Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028.
Import Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a.
Import Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1.
Import Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862.
Import Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6.
Import Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26.
Import Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2.
Import Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca.
Import Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7.
Import Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009.
Import Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4.
Import Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869.
Import Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9.
Import Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019.
Import Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c.
Import Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78.
Import Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150.
Import Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d.
Import Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8.
Import Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848.
Import Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33.
Import Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637.
Import Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e.
Import Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6.
Import Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0.
Import Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8.
Import Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b.
Import Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42.
Import Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee.
Import Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The parameter class with scratch_alloc results as a second fresh source (ProvScratch), over the
   derived table kstat. *)




Section SPairs.
Let stat:=kstat.
Fixpoint spairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>spairs se env ix a ++ spairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>spairs se env ix a ++ spairs se env ix b
| While g b=>spairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>spairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>spairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>spairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End SPairs.

















(* At the actual process_message call: kstat from startup and bs; the scratch arena ordered at every
   reached scratch_alloc call in the run (scratchStart <= frame_mem_ptr <= scratch_ptr <= scratchEnd). *)
End Qz16ab.

Module Qz16ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Every cur_cont store executed in the process_message activation of the first-beacon slab.
   activation_split on the store names its innermost activation; by the store table this is
   start_child, process_message, frame_start or frame_exception. A store in the process_message body
   is process_cont_store, one in start_child is child_cont_store, and one in frame_start is
   frame_start_store (caller: the process_message body or a start_child activation). A nested
   process_message activation is unreachable (no_pm_reach). A frame_exception store is closed by
   initialized_fexc_store, with selector_run_ready from the initialized wrapper entry
   (wrapper_selector_run_ready, the system message target and initialized_entry_message_fields). *)
Fixpoint hasst(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>hasst a || hasst b
| While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>hasst b
| panLang.Call o _ _=>match o with Some(_,Some(_,(_,h)))=>hasst h |_=>false end
| panLang.Store de _=>match gform de with Some(g,_)=>bool_decide(g=cck) |None=>false end
| _=>false end.
End Qz16ac.

Module Qz16ad.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1259 Qz1258 Qz1257 Qz257 Qz785 Qz489 Qza1 Qz487 Qz30f Qz1d0 Qz1dd Qzf Qzd Qz428 Qz432 Qz9b Qz1a0 Qz959 Qz483.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition static_room {F}(s:state 64 F) key span:Prop:=
forall ptr,FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n ptr+span<=w2n heap_limit.

Definition static_room_leaf key span (p:prog 64):bool:=
keeps_key key(sallow key)p ||
match gapat p with
|Some(g,Const size)=>bool_decide(g=key) && bool_decide(size=n2w span)
|_=>false
end.

Local Lemma static_room_frame {F}(s t:state 64 F) key span:
FLOOKUP(globals t)key=FLOOKUP(globals s)key ->
static_room s key span ->static_room t key span.
Proof. unfold static_room;intros ->;exact(fun H=>H). Qed.

Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F) key span value:
evaluate(allocate_global_bytes key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold allocate_global_bytes in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.

Theorem returning_static_room_init {F}(s t:state 64 F) key span p ret:
In(key,span)statT ->span<dimword 64 ->
code s=guest_table ->static_room s key span ->
invariant_check(static_room_leaf key span)(sallow key)p=true ->
(forall en,reached p s(allocate_global_bytes key span)en ->allocated_through 0(globals en)) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
static_room t key span.
Proof.
intros Member Narrow Code Before Check Heaps Run.
assert(Same:forall (x y:state 64 F),memory_globals y=memory_globals x ->
static_room x key span ->static_room y key span).
{ intros x y Eq;apply static_room_frame.
rewrite(f_equal snd Eq:globals y=globals x);reflexivity. }
pose proof(stat_closed_g key span Member)as Closed.
refine(invariant_check_sound p s (fun st=>static_room st key span) Same
(static_room_leaf key span)(sallow key) _ _ p Check s _ t (reached_root _ _) Before Run Logic.I).
- intros q Leaf x o y At Room Execute Flow.
pose proof(path_code _ _ Code _ _ At)as C.
unfold static_room_leaf in Leaf;apply orb_true_iff in Leaf as[SameKey|Install].
+ refine(static_room_frame x y key span _ Room).
exact(run_keeps_key _ _ Closed (q,x) C SameKey _ _ Execute).
+ destruct(gapat q)as[[g arg]|]eqn:Allocation;[|discriminate Install].
destruct arg;try discriminate Install.
apply andb_true_iff in Install as(Name & Size);apply bool_decide_spec in Name,Size.
subst g w;pose proof(gapat_sound q key (Const(n2w span))Allocation)as ->.
destruct o as[[| | | |value|tag exc|evt]|];cbn[launch_flow Qz483.finish_or_error]in Flow;try contradiction.
* exact(False_rect _(allocated_statement_has_no_return x y key span value Execute)).
* subst tag;exfalso.
exact(evm_free_sound (allocate_global_bytes key span,x) C
ltac:(vm_compute;reflexivity) _ _ Execute exc eq_refl).
* destruct(Heaps x At)as(hp & Heap & _ & Limit).
destruct(allocate_global_layout x y key span hp C Heap Limit Narrow Execute)
as(Grow & Max & _ & Globals).
intros addr Binding;rewrite Globals,FLOOKUP_UPDATE in Binding.
destruct(decide(key=key));[injection Binding as <-;lia|congruence].
- intros q f args Allowed Here x b ls sh o y At Room Enter Execute _.
destruct Enter as(vs & _ & Lookup & _).
pose proof(path_code _ _ Code _ _ At)as C.
assert(Callee:keeps_key key(sallow key)b=true).
{ unfold lookup_code in Lookup;rewrite C in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[body rt]]|]eqn:Decl;[|discriminate Lookup].
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(lookup_guest_entry key(sallow key) f ps body rt Closed Decl Allowed). }
refine(static_room_frame x y key span _ Room).
exact(run_keeps_key _ _ Closed (b,set_locals ls(dec_clock x)) C Callee _ _ Execute).
Qed.
End Qz16ad.

Module Qz16ae.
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
Import Qz16ad Qz1259 Qz1258 Qz1257 Qz257 Qz785 Qz489 Qz248 Qz5d5 Qz30a Qz5d7 Qz306 Qz5d8 Qz633 Qz30f Qz432 Qz1d0 Qz1dd Qzf Qzd Qz428 Qz45c Qz12 Qz45b Qzed Qzaf Qz9b Qz1e Qzc7 Qz1e2.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition static_allocation(p:prog 64):bool:=
match gapat p with Some _=>true|None=>false end.

Local Example static_allocation_closed:
forallb(excluded_entry static_allocation writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition static_body_check key span (p:prog 64):bool:=
check_marks [] p && writes_other_heap p && excludes_site mem_init_mark after_memory_init p &&
invariant_check(static_room_leaf key span)(sallow key)p.

Local Lemma static_body_room {F}(s t:state 64 F) key span p ret:
In(key,span)statT ->span<dimword 64 ->
code s=guest_table ->allocated_through 0(globals s) ->static_room s key span ->
static_body_check key span p=true ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
static_room t key span.
Proof.
intros Member Narrow Code Heap Room Check Run.
unfold static_body_check in Check;repeat rewrite andb_true_iff in Check.
destruct Check as(((Marks & Pure) & NoInit) & Body).
refine(returning_static_room_init s t key span p ret Member Narrow Code Room Body _ Run).
intros en At.
assert(NoReset:forall q x args,reached p s q x ->calls_here q(strlit "mem_init")args ->False).
{ intros q x args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
refine(runtime_heap_floor p s 0 Code NoReset static_allocation static_allocation_closed
Marks Pure Heap (allocate_global_bytes key span)en At _).
vm_compute;reflexivity.
Qed.

Local Definition startup_names:=List.map strlit
["sha256_init";"keccak_init";"ssz_init";"mpt_init";"u256_ws_init";"secp256k1_init";
"bn254_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init";
"evm_init";"fork_init"].

Local Definition startup_call name:prog 64:=panLang.Call(Some(None,None))name [].
Local Definition startup_calls(names:list funname):prog 64:=
List.fold_right(fun name tail=>Seq(startup_call name)tail)panLang.Skip names.

Local Example startup_call_shape:following_initializers=startup_calls startup_names.
Proof. reflexivity. Qed.

Local Definition checked_startup_room key span f:bool:=
sallow key f ||
match FLOOKUP guest_table f with
|Some(_, (body, _))=>static_body_check key span body
|None=>false
end.

Local Transparent guest_table.
Local Example startup_names_checked:
forallb(fun item=>
(snd item <? dimword 64) &&
forallb(checked_startup_room (fst item)(snd item))startup_names)statT=true /\
forallb(fun f=>arena_check checkpoint_env(startup_call f))startup_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guest_table.

Local Lemma startup_call_keeps_room {F}(s t:state 64 F) key span f:
In(key,span)statT ->span<dimword 64 ->
mapped s ->guest_arenas s ->static_room s key span ->
checked_startup_room key span f=true ->
evaluate(startup_call f,s)=(None,t) ->
static_room t key span.
Proof.
intros Member Narrow Map Arena Room Check Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & mid & _ & Lookup & Body & _ & ->).
change(static_room mid key span).
rewrite(proj1 Map)in Lookup;unfold lookup_code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[pc rt]]|]eqn:Decl;[|discriminate Lookup].
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold checked_startup_room in Check;apply orb_true_iff in Check as[Safe|Init].
- assert(Keep:keeps_key key(sallow key)pc=true)
by exact(lookup_guest_entry key(sallow key)f ps pc rt(stat_closed_g key span Member)Decl Safe).
pose proof(run_keeps_key _ _ (stat_closed_g key span Member)
(pc,set_locals ls(dec_clock s))(proj1 Map)Keep _ _ Body)as Key.
unfold static_room in *;now rewrite Key.
- rewrite Decl in Init.
destruct Arena as(hp & fp & sp & Ptr & (_ & Limit & _)).
refine(static_body_room (set_locals ls(dec_clock s)) mid key span pc ret
Member Narrow (proj1 Map) _ Room Init Body).
exists hp;split;[exact(proj1 Ptr)|split;[apply N.le_0_l|exact Limit]].
Qed.

Local Lemma startup_spine_keeps_room {F}(s t:state 64 F) key span fs:
In(key,span)statT ->span<dimword 64 ->mapped s ->guest_arenas s ->
static_room s key span ->
forallb(checked_startup_room key span)fs=true ->
forallb(fun f=>arena_check checkpoint_env(startup_call f))fs=true ->
evaluate(startup_calls fs,s)=(None,t) ->
static_room t key span.
Proof.
intros Member Narrow;revert s t;induction fs as[|f fs IH];intros s t Map Arena Room Check Arenas Run.
- cbn[startup_calls List.fold_right]in Run;rewrite evaluate_eqn in Run;injection Run as <-;exact Room.
- cbn[startup_calls List.fold_right]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(startup_call f,s))as[[exit|]mid]eqn:First;[discriminate Run|].
cbn[forallb]in Check,Arenas;apply andb_true_iff in Check as(Head & Rest);
apply andb_true_iff in Arenas as(A & As).
apply(IH mid t).
+ exact(mapped_preserved _ _ _ _ First Map).
+ exact(arena_check_sound checkpoint_env checkpoint_env_sound _ A s mid None Map Arena First Logic.I).
+ exact(startup_call_keeps_room s mid key span f Member Narrow Map Arena Room Head First).
+ exact Rest.
+ exact As.
+ exact Run.
Qed.

Theorem returning_startup_installs_static_rooms {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->okG(w2n heap_limit)statT s ->
evaluate(startup_prefix,s)=(None,t) ->
okG(w2n heap_limit)statT t.
Proof.
intros Map Base Room Run key span ptr Member Key.
change(evaluate(Seq first_initializer following_initializers,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(first_initializer,s))as[[exit|]mid]eqn:First;[discriminate Run|].
pose proof(first_initializer_arenas s mid Map Base First)as Arena.
pose proof(mapped_preserved _ _ _ _ First Map)as M.
pose proof(proj1(forallb_forall _ _)(proj1 startup_names_checked)(key,span)Member)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(Narrow & Checked);apply N.ltb_lt in Narrow.
assert(Keeps:keeps_key key(sallow key)first_initializer=true).
{ clear - Member;change(In(key,span)statT)in Member.
cbv[statT In]in Member;repeat destruct Member as[Eq|Member];try contradiction;
injection Eq as <- <-;vm_compute;reflexivity. }
assert(Old:static_room mid key span).
{ unfold static_room;rewrite(run_keeps_key _ _ (stat_closed_g key span Member)
(first_initializer,s)(proj1 Map)Keeps _ _ First).
intros a Binding;exact(Room key span a Member Binding). }
rewrite startup_call_shape in Run.
exact(startup_spine_keeps_room mid t key span startup_names Member Narrow M Arena Old
Checked(proj2 startup_names_checked)Run ptr Key).
Qed.
End Qz16ae.

Module Qz16af.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16ae Qz1259 Qz1257 Qz5d1 Qz7a6 Qz15 Qz20e Qz12 Qz45f Qze Qz248 Qz459 Qz1d0 Qz1dd Qz30f Qzf Qzd Qz1e Qz2ef Qz9b Qz26 Qzb45 Qzb42 Qz45d Qz45c.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition portable_precompile_names:=List.map strlit
["pre_ecrecover";"pre_sha256";"pre_ripemd160";"pre_identity";"pre_modexp";
"pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check";
"pre_blake2f";"pre_kzg_point_evaluation";"pre_bls_g1_add";"pre_bls_g1_msm";
"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp_to_g1";
"pre_bls_map_fp2_to_g2";"pre_p256verify"].

Definition portable_precompile f:bool:=
List.existsb(fun n=>bool_decide(f=n))portable_precompile_names.

Definition portable_precompile_call (p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>portable_precompile f|_=>false end.

Example portable_precompiles_after_startup:
forallb(excluded_entry portable_precompile_call fork_startup)(functions guestAst)=true /\
init_spine portable_precompile_call fork_startup 14 main_body=true /\
root_keeps post_fork=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example precompile_rooms_declared_zero:
forallb(fun item=>
declared_literal(fst item)(n2w 0)false guestAst && (snd item<=?w2n heap_limit))statT=true.
Proof. vm_compute;reflexivity. Qed.

Lemma declared_precompile_rooms {F}(s t:state 64 F):
evaluate_decls s guestAst=Some t ->okG(w2n heap_limit)statT t.
Proof.
intros Decls key span ptr Member Binding.
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(Zero & Fits);apply N.leb_le in Fits.
pose proof(declared_literal_sound key (n2w 0)guestAst s t false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls Zero)as Init.
rewrite Init in Binding;injection Binding as <-.
change(w2n(n2w 0:word 64))with 0;lia.
Qed.

Local Example portable_precompiles_after_sha:
init_spine portable_precompile_call fork_startup 2 main_body=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma reached_initial_sha_buffers {F}(en s:state 64 F) p:
mapped en ->base_addr en=n2w sourceBase ->
portable_precompile_call p=true ->reached main_body en p s ->
sha_globals s sha_state_address sha_pad_address.
Proof.
intros Map Base Mark Visit.
destruct(skipped_init_spine portable_precompile_call fork_startup 2 main_body en p s
(proj1 portable_precompiles_after_startup)(proj1 Map)portable_precompiles_after_sha Mark Visit)
as(ready & Boot & At).
change(evaluate(Seq first_initializer(Seq sha_start panLang.Skip),en)=(None,ready))in Boot.
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(first_initializer,en))as[[exit|]mid]eqn:Mem;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(sha_start,mid))as[[exit|]after]eqn:Sha;[discriminate Boot|].
rewrite evaluate_eqn in Boot;injection Boot as <-.
exact(fixed_sha_runtime en mid after Map Base Mem Sha p s At).
Qed.

Local Transparent guest_table.
Theorem installed_precompile_caller_workspaces input ctxt s0 k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0)p s ->
portable_precompile_call p=true ->
mapped s /\okG(w2n heap_limit)statT s /\sha_globals s sha_state_address sha_pad_address.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in *.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qz45f.declaration_base _ _ _ D).
pose proof(declared_precompile_rooms _ _ D)as Init.
split;[exact(path_mapped _ _ _ _ M Site)|].
destruct(reach_first _ _ _ _ Site)as[(<- & <-)|(body & main & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & Time);unfold lookup_code in Lookup;
rewrite(proj1 M),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]
end.
destruct portable_precompiles_after_startup as(Closed & Scan & Safe).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(skipped_init_spine portable_precompile_call fork_startup 14 main_body main p s
Closed (proj1 M)Scan Mark Within)as(ready & Boot & At).
pose proof(returning_startup_installs_static_rooms main ready M Base Init Boot)as Rooms.
pose proof(mapped_preserved _ _ _ _ Boot (M:mapped main))as Ready.
split.
- exact(okG_reached (w2n heap_limit)post_fork ready (proj1 Ready)Safe Rooms p s At).
- exact(reached_initial_sha_buffers main s p M Base Mark Within).
Qed.
End Qz16af.

Module Qz16b0.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz16af Qz13ba Qz248 Qz5d5 Qz30a Qz5d7 Qz306 Qz5d8 Qz633 Qz30f Qz432 Qz1d0 Qz1dd Qzf Qzd Qz9b Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition alloc_call(p:prog 64):bool:=
match p with DecCall _ _ name _ _=>bool_decide(name=strlit "alloc")|_=>false end.

Local Example alloc_call_observer_closed:
forallb(excluded_entry alloc_call writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition precompile_heap_check f:bool:=
let p:=Qz13ba.bodyof f in
check_marks [] p && writes_other_heap p && excludes_site mem_init_mark after_memory_init p.

Local Transparent guest_table.
Local Example precompile_heap_checks:forallb precompile_heap_check portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem reached_precompile_heap_fits {F}(en s:state 64 F) f low y sh args tail:
portable_precompile f=true ->code en=guest_table ->allocated_through low(globals en) ->
reached (Qz13ba.bodyof f)en(DecCall y sh(strlit "alloc")args tail)s ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=scratchStart.
Proof.
intros Name Code Init At.
unfold portable_precompile in Name;apply existsb_exists in Name as(g & In & Same).
apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)precompile_heap_checks f In)as Check.
unfold precompile_heap_check in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((Marks & Pure) & NoInit).
assert(NoReset:forall p z a,reached (Qz13ba.bodyof f)en p z ->
calls_here p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor (Qz13ba.bodyof f)en low Code NoReset alloc_call alloc_call_observer_closed
Marks Pure Init (DecCall y sh(strlit "alloc")args tail)s At eq_refl).
Qed.
End Qz16b0.

Module Qz16b1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16af Qz633 Qz16b0 Qz5d5 Qz30a Qz5d7 Qz248 Qz1d1 Qz1e3 Qz1d0 Qz30f Qz15 Qz45f Qz1e Qzf Qz9b Qz1a0 Qz45e Qz45d Qz462 Qz428 Qz5d1 Qz459 Qz45c Qz5d8 Qze Qz26 Qz432.

Open Scope N_scope.
Local Opaque evaluate.

Local Example precompiles_after_heap_start:
init_spine portable_precompile_call fork_startup 3 main_body=true.
Proof. vm_compute;reflexivity. Qed.

Local Example precompile_heap_observer:
forallb(excluded_entry portable_precompile_call writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque guestAst.

Local Lemma returning_sponge_startup {F}(en t:state 64 F):
evaluate(Seq first_initializer(Seq sha_start(Seq sponge_start panLang.Skip)),en)=(None,t) ->
exists after_mem after_sha,
evaluate(first_initializer,en)=(None,after_mem) /\
evaluate(sha_start,after_mem)=(None,after_sha) /\
evaluate(sponge_start,after_sha)=(None,t).
Proof.
intro Boot.
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(first_initializer,en))as[[flow|]after_mem]eqn:Mem;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(sha_start,after_mem))as[[flow|]after_sha]eqn:Sha;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(sponge_start,after_sha))as[[flow|]after_sponge]eqn:Sponge;[discriminate Boot|].
rewrite evaluate_eqn in Boot;injection Boot as <-.
exists after_mem,after_sha;exact(conj eq_refl(conj Sha Sponge)).
Qed.

Theorem initialized_precompile_heap_and_sponge input ctxt initial k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)p s ->
portable_precompile_call p=true ->
allocated_through(w2n sponge_frontier)(globals s) /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros Decls Visit Check.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qz45f.declaration_base _ _ _ Decls).
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & used & Edge & Within)];[discriminate Check|].
inversion Edge;subst.
lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
destruct E as(values & Args & Lookup & Time);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]
end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(skipped_init_spine portable_precompile_call fork_startup 3 main_body main p s
(proj1 portable_precompiles_after_startup)(proj1 Map)precompiles_after_heap_start Check Within)
as(ready & Boot & At).
change(evaluate(Seq first_initializer(Seq sha_start(Seq sponge_start panLang.Skip)),main)=(None,ready))in Boot.
destruct(returning_sponge_startup main ready Boot)as(after_mem & after_sha & Mem & Sha & Sponge).
pose proof(post_sponge_cursor main after_mem after_sha ready Map Base Mem Sha Sponge)as Floor.
split;[|exact(fixed_runtime_scratch_layout main after_mem after_sha ready Map Base Mem Sha Sponge p s At)].
pose proof(evaluate_code_invariant _ _ _ _ Boot)as Code;change(code ready=code start)in Code;rewrite(proj1 Map)in Code.
destruct permanent_sponge_checks as(Closed & NoInit & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup ready (w2n sponge_frontier) Code _
portable_precompile_call precompile_heap_observer Marks Pure Floor p s At Check).
intros q u args Route Here.
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Route)as Excluded.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Excluded.
Qed.

Corollary initialized_precompile_heap_anchor input ctxt initial k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)p s ->
portable_precompile_call p=true ->
allocated_through(w2n sponge_frontier)(globals s).
Proof.
intros Decls Visit Mark.
exact(proj1(initialized_precompile_heap_and_sponge input ctxt initial k p s Decls Visit Mark)).
Qed.
End Qz16b1.

Module Qz16b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0 Qz16a5 Qz1693 Qz16a1 Qz16a4 Qz16a6 Qz257 Qz16a7 Qzb45 Qz45e Qzb42 Qz428 Qz16a8 Qz16a9 Qz16aa.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6.
Import Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7.
Import Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160.
Import Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a.
Import Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec.
Import RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1.
Import Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c.
Import Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa.
Import Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028.
Import Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a.
Import Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1.
Import Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862.
Import Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6.
Import Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26.
Import Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2.
Import Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca.
Import Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7.
Import Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009.
Import Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4.
Import Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869.
Import Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9.
Import Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019.
Import Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c.
Import Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78.
Import Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150.
Import Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d.
Import Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8.
Import Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848.
Import Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33.
Import Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637.
Import Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e.
Import Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6.
Import Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0.
Import Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8.
Import Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b.
Import Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42.
Import Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee.
Import Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76.
Import extra.
Import finite_map alist.
Import Qz16ab Qz16af Qz16b1 Qz45d Qz16b0 Qz45c Qze Qz16ae Qz1259 Qz7a6 Qz20e Qz12.
Import Qz45a Qzed Qz3d7 Qz429.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The scratch parameter class over hstat: hstat plus the static hash states keccak_st (200 bytes)
   and sha_st (64 bytes), both fixed below sponge_frontier at every process_message call
   (pm_call_hash_buffers). The spec table adds keccak_f1600 and keccak_absorb_block, whose state
   parameter keccak256 binds to keccak_st. *)
Definition hstat:renv:=kstat++[(strlit "keccak_st",200);(strlit "sha_st",64)].




Section HPairs.
Let stat:=hstat.
Fixpoint hpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>hpairs se env ix a ++ hpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>hpairs se env ix a ++ hpairs se env ix b
| While g b=>hpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>hpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>hpairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>hpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End HPairs.


















(* At the actual process_message call: hstat from startup, the hash states and bs; the scratch arena ordered at every
   reached scratch_alloc call in the run (scratchStart <= frame_mem_ptr <= scratch_ptr <= scratchEnd). *)
End Qz16b2.

Module Qz16b3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qz13bb Qz125a Qz125b Qz125c Qz1259.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3 Qze74.
Import Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0.
Import Qz4c7 Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef.
Import Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b.
Import Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb.
Import Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468.
Import Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6.
Import Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1257 Qz1258.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The u256 division workspace class: word stores executed in a digits_divmod or divmnu activation
   stay inside the 640-byte workspace u256_ws, so they miss every word at or above u256_ws+640. *)
Definition dd_body:=function_body guestFn_digits_divmod.






Lemma ws_closed:forallb(Qz257.entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true.
Proof. exact(stat_closed_g _ 640(or_introl eq_refl)). Qed.
(* digits_divmod's own stores (the q and r zeroing loops). *)


(* divmnu's stores, from its entry locals (the per-store core of divmnu_keeps). *)
End Qz16b3.

Module Qz16b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qz13bb Qz125a Qz125b Qz125c Qz1259.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3 Qze74.
Import Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0.
Import Qz4c7 Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef.
Import Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b.
Import Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb.
Import Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468.
Import Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6.
Import Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1257 Qz1258.
Import Qz16b3 Qz169b Qz169d Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz96 Qz1012.
Import asm.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import extra.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Qz165e Qzc1 Qzed Qzecf Qz869 Qz1d8 Qzc7 Qz7cd Qz15 Qz1693 Qz1697 Qz1698.
Import Qz1692 Qz1695 Qz5d7 Qz463 Qz633 Qz1694 Qz1053 Qzc8c Qz432 Qz168e Qz348.
Import Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz5d6 Qz30a Qz5d8 Qz168a Qz1684 Qz1685.
Import Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987 Qz988 Qz640.
Import Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197.
Import Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26 Qz30c Qz310 Qz9af Qz993.
Import Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec.
Import Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca Qz5d1 Qz795.
Import Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81.
Import Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009 Qz1008 Qz100a Qz1de Qz5cb.
Import Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171.
Import Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954.
Import Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2.
Import Qzfb8 Qzda6 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 LowCells Qz1013 Qz1014 Qz1017.
Import Qz1018 Qzddd Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020.
Import Qz45f Qz4b6 Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689.
Import Qz1687 Qz9ab Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f.
Import Qza14 Qza27 Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04.
Import Qz1493 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd.
Import Qz14d4 Qz1532 Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819.
Import Qzd97 Qz89e Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1.
Import Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351.
Import Qz1db Qz462 Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20.
Import Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67.
Import Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3.
Import Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c.
Import Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73.
Import Qzd74 Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b.
Import Qzdfb Qz465 Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1.
Import Qz15b2 Qz1580 Qz15b3 Qze76 Qz1696 Qz381 Qzff Qz9a Qz382 Qz383.
Import Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4.
Import Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab Qz3b2 Qz9d Qzb2.
Import Qzc Qz3df Qz9c Qz3e0 Qz3e1 Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d.
Import Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed.
Import Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332.
Import Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c.
Import Qz45a Qz307 Qz308 Qz336 Qz317 Qz313 Qz25e Qz46b Qz46f Qz464 Qz207.
Import Qz7cc Qz7aa Qz773 Qz747 Qz470 Qz1699 Qzf06 Qz491 Qz37f Qz100c Qze07.
Import Qz100d Qz100f Qz1010 Qzf02 Qz169a Qz1690 Qz168f Qz1691 Qz4ae Qz169c Qz3d7 Qz429.
Import Qz1e0 Qz1df Qz311 Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza.
Import Qz77 Qzfb Qzf7 Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* digits_divmod reaches its divmnu call with q=u256_ws+216, r=u256_ws+352, 1<=n<=8, n<=mm<=m:
   the reached-state walk of its body, using the per-call results of u256_to_digits
   (nonzero_packed_divisor), digits_len (nonzero_packed_length, digits_length_result) and the
   mm<n early exit. *)








Definition lv(k:string.string):exp 64:=Var Local(strlit k).
















Lemma one_nonzero:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false.
Proof. apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. Qed.
Ltac hwchain:=unfold has_word;cbn[set_var set_locals locals];repeat(rewrite upd_ne by discriminate);first[apply upd_eq|assumption].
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
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* The u256 division workspace class of the first-beacon slab: every store executed in a
   digits_divmod activation, or in the divmnu activation it calls, stays inside u256_ws. The one
   premise is dd_entry_ready at each reached digits_divmod entry: u256_ws ends below lo, m<=16 and
   the divisor d is nonzero (the per-site guards in ReachedDivisorInput, MulmodGuard and the addmod
   site). *)
Lemma dd_lookup:exists ps,FLOOKUP guest_table(strlit "digits_divmod")=Some(ps,(dd_body,Comb[One;One;One;One])).
Proof. eexists;vm_compute;reflexivity. Qed.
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
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The u256 workspace order: u256_ws is installed at startup, before state_init allocates the
   block record bs, so u256_ws+640<=bs at state_init's return and through the attempt tail
   (as block_index_order_in_attempt does for mpt_key_scratch). *)
Example ws_order_checks:digit_observer_checked block_allocation_mark=true /\block_allocation_mark block_creation=true /\
keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))block_state_fields=true /\
keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))initialized_attempt_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem state_init_after_digit_workspace input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists ws bs,FLOOKUP(globals t)(strlit "u256_ws")=Some(ValWord ws) /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs.
Proof.
intros D start Site Run;set(root:=function_body guestFn_state_init)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct ws_order_checks as(Obs & Mk & Kf & _).
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(reached_digit_workspace start u block_allocation_mark block_creation M(declaration_base _ _ _ D)(declared_workspace_zero _ _ D)Obs Mk Visit)
as(ws & _ & Gu & (bs & H & Low & Hi)).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Wm:FLOOKUP(globals mid)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Gu]. }
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
pose proof(proj1(mapped_preserved _ _ _ _ Alloc Mu))as Cm.
exists ws,bs;split;[|split;[|exact Low]].
- rewrite Gl,(run_keeps_key _ _ ws_closed(block_state_fields,mid)Cm Kf _ _ Init);exact Wm.
- rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) Cm initialized_block_key_frame _ _ Init);exact Bs.
Qed.
Theorem digit_order_in_attempt input ctxt s0 k st p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st p u ->
exists ws bs,FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz15.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_after_digit_workspace input ctxt s0 k _ _ _ D E Run)as(ws & bs & Ws & Bs & Bound).
destruct ws_order_checks as(_ & _ & _ & Kt).
pose proof(proj1(path_mapped _ _ _ _ M Site))as Cs.
exists ws,bs;split;[|split;[|exact Bound]].
- rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs Kt To));exact Ws.
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) To));exact Bs.
Qed.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).


(* The division link with dd_entry_ready discharged: the only workspace premise is u256_ws+640<=bs at first. *)
End Qz16b6.

Module Qz16b7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz257 Qz428 Qz45c Qz45a Qzed Qzaf Qz9b Qz1e Qzd Qz1d1 Qz2c1 Qz1e2 Qz11 Qzc7.
Import Qzb Qz45d Qzb0 Qz3d7 Qz3d4 Qz429 Qz3c6 Qzd5 Qz422.
Local Opaque evaluate guest_table.

Import Qz1e0 Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qz4c4 Qzcc5.
Import Qzcc6 Qzcc7 Qzcc9.
Import Qzcca Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qz2ef Qz1d6 Qz96 Qzcdd Qzcde Qz7a5 Qz1df Qz8e.
Import Qzce1 Qzcb4 Qzcbf Qz30f.
Import Qz342 Qzce0 Qz310 Qz248 Qzcdf Qz95 Qz7f8 Qz7f7.
Definition blob_price_body:=function_body guestFn_calculate_blob_gas_price.
Example blob_digit_checks pack:let mark:=digits_body_mark pack in
mark blob_price_body=false /\ excludes_site(disallowed_parent mark(fun _=>false))(fun _=>true)blob_price_body=true /\
excludes_site forbidden_digit_parent validation_callees blob_price_body=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem blob_digit_caller {F}pack(start en s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start blob_price_body en ->reached blob_price_body en (digits_body pack)s ->
exists p u args ls rt,reached Qz15.entry_call start p u /\reached blob_price_body en p u /\
(if pack then p=pack_call false \/p=pack_call true else p=packed_call_site) /\
calls_here p (digits_callee pack)args /\Qz1d0.entry_call u(digits_callee pack)args(digits_body pack)ls rt /\
s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark & _ & Decls & Parents & _);destruct(blob_digit_checks pack)as(Off & No & Safe);pose proof(path_code _ _ C _ _ Root)as Ce.
destruct(reached_incoming (digits_body_mark pack)(fun _=>false)(fun f=>bool_decide(f=digits_callee pack)) Decls Parents _ en s _ Ce No Off R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed & _ & Packs & Wrappers).
pose proof(excluded_reach _ _ Closed blob_price_body en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:digit_pack_mark p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(digit_pack_mark site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected digit_pack_mark _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:packed_call_marker p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(packed_call_marker site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected packed_call_marker _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
Definition blob_digit_words {F}(s:state 64 F)(ws:word 64):=forall f (vs:list(panSem.v 64)) pc ls sh,division_writer f=true ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->forall u v rv,reached blob_price_body s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->
forall a,w2n ws+640<=w2n a ->memory v a=memory u a.
Lemma blob_division_frame {F}(start en:state 64 F)ws:
mapped start ->reached Qz15.entry_call start blob_price_body en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->blob_digit_words en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached blob_price_body en p call ->FLOOKUP(globals call)workspace_key=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked blob_price_body en p call (path_code _ _ (proj1 M) _ _ Root) eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(blob_digit_caller true start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
assert(S:exists num,p=pack_call num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_ <-];exact(pack_frame_at_caller num start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
- assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qz2ee.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(blob_digit_caller false start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
subst p;destruct Here as[_ <-];exact(packed_wrapper_at_caller start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
Qed.

Import Qz4a1 Qz49f.
Example blob_fee_returns_checked:checked_frame_control fee_primitive (fees_checked 9) blob_price_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem blob_price_high_words {F}(start en t:state 64 F) ws rv:
mapped start ->reached Qz15.entry_call start blob_price_body en ->
FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->
evaluate(blob_price_body,en)=(Some(panSem.Return rv),t) ->
forall a,w2n ws+640<=w2n a ->memory t a=memory en a.
Proof.
intros M At W Run a High;set(P:=fun u:state 64 F=>memory u a=memory en a).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Writers:returning_frame_calls blob_price_body en P division_writer).
{ intros f vs pc ls sh H L u v val R E Prev.
change(memory v a=memory en a);exact(eq_trans(blob_division_frame start en ws M At W f vs pc ls sh H L u v val R E a High) Prev). }
exact(checked_normal_frame_control blob_price_body en P C fee_primitive (fees_checked 9)
(fees_checked_sound blob_price_body en P 9 C Writers) (primitive_frame_control blob_price_body en P)
blob_price_body blob_fee_returns_checked en t _ (reached_root _ _) Run Logic.I eq_refl).
Qed.
End Qz16b7.

Module Qz16b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz45e Qz9fa.
Import Qza02 Qzcbc Qz7a6 Qz7a5 Qz9fb Qz342 Qz9f7 Qz34e Qz2c1.
Import Qzcff Qzcfe Qz9d3 Qz9d1 Qz5d1 Qz9d4 Qz9b0 Qzcac.
Local Opaque functions keeps_key Qz257.entry_ok after_fork_routine forallb.
Import Qzcbd Qz16b7.
End Qz16b8.

Module Qz16b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a.
Local Opaque guest_table guestAst evaluate.
(* Interval-aware provenance checker: chk with the IntervalCheck interval domain threaded through (relations off).
   Index facts (i,hi+1) are derived from intervals, so signed loop guards (refT on Less) yield indexed destinations. *)
Definition ixi(ie:ienv):renv:=map(fun p=>(fst p,snd(snd p)+1))ie.
Lemma okIx_ixi {F} ie(s:state 64 F):iok ie s ->okIx(ixi ie)s.
Proof.
intros O i b iv I L;unfold ixi in I;apply in_map_iff in I as([y[lo hi]] & Eq & I);cbn in Eq;injection Eq as <- <-.
destruct(O y lo hi I)as(w & Lw & B);rewrite L in Lw;injection Lw as ->;lia.
Qed.
Lemma okIx_app {F} a b(s:state 64 F):okIx a s ->okIx b s ->okIx(a++b)s.
Proof. intros A B i bd iv I L;apply in_app_or in I as[I|I];[exact(A i bd iv I L)|exact(B i bd iv I L)]. Qed.
Lemma rok_nil {F}(s:state 64 F):rok [] s.
Proof. intros x y wx wy[]. Qed.
Section ProvI.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
(* Parameter interval contracts: (j,(lo,hi)) means argument j is a word in [lo,hi]; checked at every non-summarized call. *)
Variable ispec:funname->list(nat*(N*N)).
Definition iarg_ok(ie:ienv)(args:list(exp 64))(jb:nat*(N*N)):bool:=match nth_error args(fst jb)with
| Some e=>match aev ie [] e with Some(lo,hi)=>(fst(snd jb)<=?lo) && (hi<=?snd(snd jb)) |None=>false end |None=>false end.
Definition cokI(env ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=callok isW wreq spec inS stat env(ixi ie++ix)f args &&
(isW f || forallb(iarg_ok ie args)(ispec f)).
(* Declarations of an interval-indexed pointer base+E*k get the base room minus the largest offset. *)
Definition dpat(e:exp 64):option(bool*varname*exp 64*word 64):=match e with
| Op asm.Add[Var Global g;Panop Mul[E;Const k]]=>Some(true,g,E,k)
| Op asm.Add[Var Local x;Panop Mul[E;Const k]]=>Some(false,x,E,k) |_=>None end.
Lemma dpat_sound e gl x E k:dpat e=Some(gl,x,E,k) ->e=Op asm.Add[Var(if gl then Global else Local)x;Panop Mul[E;Const k]].
Proof. unfold dpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <- <-;reflexivity. Qed.
Definition decI(y:varname)(e:exp 64)(env:renv)(ie:ienv):renv:=match dpat e with
| Some(gl,x,E,k)=>match(if gl then aget stat x else aget env x),aev ie [] E with
| Some r,Some(_,hi)=>if hi*w2n k<=?r then(y,r-hi*w2n k)::ck(neqv y)env else decenv stat y e env |_,_=>decenv stat y e env end
| None=>decenv stat y e env end.
Lemma idx_room {F}(s:state 64 F) H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie [] E=Some(lo,hi) ->hi*w2n k<=r ->
eval s b=Some(ValWord pb) ->w2n pb+r<=H ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->
exists w,val=ValWord w /\w2n w+(r-hi*w2n k)<=H.
Proof.
intros Hd Ii Ae Le Eb Rb Ev.
destruct(add_inputs _ _ _ _ Ev)as(pa & mb & Ea & Mb & ->);rewrite Eb in Ea;injection Ea as <-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie [] s Ii(rok_nil s)E lo hi ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia.
Qed.
Definition pokI(env ix:renv)(ie:ienv)(e:exp 64)(n:N):bool:=ptr_ok2 stat env(ixi ie++ix)e n.
Fixpoint chkI(se:senv)(env ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkI se env ix ie a && chkI se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)(post [] a ie)b
| If g a b=>chkI se env ix(refT [] g ie)a && chkI se env ix(refF g ie)b
| While g b=>match ifix(fun J0=>post [] b(refT [] g J0))8 ie with
| Some J=>chkI se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT [] g J)b |None=>false end
| Dec y sh e b=>chkI((y,sh)::se)(decI y e env ie)(ck(neqv y)ix)(iassign ie [] y e)b
| DecCall y sh f args b=>cokI env ix ie f args && chkI((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)(ikill y ie)b
| panLang.Call o f args=>cokI env ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkI(srem key se)(ck(neqv key)env)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>pokI env ix ie de(8*n) |None=>false end end
| StoreByte de _=>pokI env ix ie de 1
| _=>true end.
Lemma decI_ok {F} H env ie(s:state 64 F) y e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->iok ie s ->eval s e0=Some val ->okH H(decI y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:okH H(ck(neqv y)env)(set_var y val s))by(apply(okH_keep H env _ s _ O);intros k K;apply set_var_key;exact(neqv_true y k K)).
pose proof(decenv_ok isW wreq spec inS stat H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(dpat_sound e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie [] E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(add_inputs _ _ _ _ Ev)as(pa & mb & Ea & _ & _).
assert(Rb:w2n pa+r<=H).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(aget_in _ _ _ Ag)Ea)|exact(O _ _ _(aget_in _ _ _ Ag)Ea)]. }
destruct(idx_room s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w & Q & B);injection Q as ->;exact B.
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chkI_step se env ix ie p(s:state 64 F) q u:lreach b e p s ->chkI se env ix ie p=true ->okH H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkI se' env' ix' ie' q=true /\okH H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI x e0 env ie),(ck(neqv x)ix),(iassign ie [] x e0);split;[exact A|split;[|split;[|split]]].
+ exact(decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassign_ok [] s x e0 val ie Ii(rok_nil s)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post [] p ie);split;[tauto|split;[|split;[|split]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(post_sound [](p,s)ie None u eq_refl Ii(rok_nil s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ exists se,env,ix,(refT [] g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+ exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(ifix_closed _ 7 J Cl),!ck_idem;exact A|split;[|split;[|split]]];
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
3:{ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(cval_sound s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
Qed.
Theorem chkI_sound se env ix ie q(u:state 64 F):chkI se env ix ie b=true ->okH H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkI se' env' ix' ie' q=true /\okH H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma storeI_site {F} H se env ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkI se env ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);exact(ptr2_sound isW wreq spec inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma byteI_site {F} H se env ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkI se env ix ie(StoreByte de dv)=true ->
okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(ptr2_sound isW wreq spec inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma cokI_of se env ix ie q f args:chkI se env ix ie q=true ->calls_here q f args ->cokI env ix ie f args=true.
Proof. intros A Here;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[chkI]in A;apply andb_true_iff in A;tauto. Qed.
Definition ie0(f:funname):ienv:=map(fun jb=>(pname f(fst jb),snd jb))(ispec f).
Definition fcheckI(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && forallb(fun jb=>Nat.ltb(fst jb)(length ps))(ispec f) &&
chkI ps(env0 spec f)[] (ie0 f)bd |None=>false end.
Lemma entry_okI {F} H(s:state 64 F) f args bd ls rt:H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheckI f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
(forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkI(params f)(env0 spec f)[] (ie0 f)bd=true /\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0 f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkI se0 en0 [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI f=true.
Lemma iok_nil {G}(x:state 64 G):iok [] x.
Proof. intros y lo hi[]. Qed.
Theorem actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI se env ix ie q=true /\okH H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkI_sound H rb start C Hd HS _ _ se0 en0 [] [] q u Root Ro(okIx_nil _)(iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokI_of se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok & Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iarg_ok in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie [] x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(aev_sound ie [] s Iip(rok_nil s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(scall_site isW wreq spec inS stat H env _ f args s Hd Cok Wf Op Oix(HGall p s(act_reached isW rb start _ _ _ _ A)))as(Si & Bds).
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] _ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actI_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actI_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
Theorem actI_wcall b0 e0 q(s:state 64 F) f args:act isW rb start b0 e0 q s ->calls_here q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(wcall_site isW wreq spec inS stat H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(act_reached isW rb start _ _ _ _ A))).
Qed.


End GlobalI.
End ProvI.
End Qz16b9.

Module Qz16ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a Qz16b9 Qz2ef Qz8a Qz3b1 Qz22.
Local Opaque guest_table guestAst evaluate.
(* ProvCheckI with contract alternatives: each non-summarized function f has a list alts f of (spans, parameter
   intervals); a call site must satisfy one alternative, and the body is checked under every alternative. Arguments of
   summarized calls whose interval is a single value are replaced by that constant before computing wreq. *)
Section ProvA.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Definition mpat(e:exp 64):option(word 64*exp 64):=match e with Panop Mul[Const k;a]=>Some(k,a) |_=>None end.
Lemma mpat_sound e k a:mpat e=Some(k,a) ->e=Panop Mul[Const k;a].
Proof. unfold mpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <-;reflexivity. Qed.
Definition xval(ie:ienv)(e:exp 64):option N:=match aev ie [] e with
| Some(lo,hi)=>if(lo=?hi) &&(lo<?W64) then Some lo else None
| None=>match mpat e with Some(k,a)=>match aev ie [] a with Some(lo,hi)=>if(lo=?hi) &&(w2n k*lo<?W64) then Some(w2n k*lo) else None |None=>None end |None=>None end end.
Lemma xval_eval {F} ie(s:state 64 F) e c v:iok ie s ->xval ie e=Some c ->eval s e=Some v ->v=ValWord(n2w c).
Proof.
intros Ii X E;unfold xval in X;destruct(aev ie [] e)as[[lo hi]|]eqn:A.
- destruct((lo=?hi) &&(lo<?W64))eqn:B;[|discriminate X];injection X as <-.
apply andb_true_iff in B as(B1 & _);apply N.eqb_eq in B1;subst hi.
destruct(aev_sound ie [] s Ii(rok_nil s)e lo lo v A E)as(x & -> & Bx);f_equal;rewrite <-(n2w_w2n x);f_equal;lia.
- destruct(mpat e)as[[k a]|]eqn:M;[|discriminate X];rewrite(mpat_sound e k a M)in E.
destruct(aev ie [] a)as[[lo hi]|]eqn:Aa;[|discriminate X].
destruct((lo=?hi) &&(w2n k*lo<?W64))eqn:B;[|discriminate X];injection X as <-.
apply andb_true_iff in B as(B1 & B2);apply N.eqb_eq in B1;apply N.ltb_lt in B2;subst hi.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E].
destruct(aev_sound ie [] s Ii(rok_nil s)a lo lo va Aa Ea)as(x & -> & Bx);cbn in E;injection E as <-.
f_equal;apply w2n_11;rewrite wmul_small by(unfold W64 in B2;change(dimword 64)with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small by(unfold W64 in B2;change(dimword 64)with 18446744073709551616;nia);nia.
Qed.
Definition opPair(e:exp 64):option(asm.binop*exp 64*exp 64):=match e with Op op[a;b]=>Some(op,a,b) |_=>None end.
Lemma opPair_sound e op a b:opPair e=Some(op,a,b) ->e=Op op[a;b].
Proof. unfold opPair;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <-;reflexivity. Qed.
Definition csub1(ie:ienv)(a:exp 64):exp 64:=match xval ie a with Some c=>Const(n2w c) |None=>a end.
Lemma csub1_eval {F} ie(s:state 64 F) a v:iok ie s ->eval s a=Some v ->eval s(csub1 ie a)=Some v.
Proof. intros Ii E;unfold csub1;destruct(xval ie a)as[c|]eqn:X;[rewrite(xval_eval ie s a c v Ii X E);reflexivity|exact E]. Qed.
(* Exactly known values are substituted, also inside the two operands of a binary operation. *)
Definition csub(ie:ienv)(e:exp 64):exp 64:=match xval ie e with Some c=>Const(n2w c)
|None=>match opPair e with Some(op,a,b)=>Op op[csub1 ie a;csub1 ie b] |None=>e end end.
Definition altok(env ix:renv)(ie:ienv)(args:list(exp 64))(al:list(nat*N)*list(nat*(N*N))):bool:=
forallb(fun jr=>match nth_error args(fst jr)with Some e=>ptr_ok2 stat env(ixi ie++ix)(csub ie e)(snd jr) |None=>false end)(fst al) &&
forallb(iarg_ok ie args)(snd al).
Definition cokA(env ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreq f(map(csub ie)args)with Some rs=>forallb(fun r=>ptr_ok2 stat env(ixi ie++ix)(fst r)(snd r))rs |None=>false end
else inS f && existsb(altok env ix ie args)(alts f).
Definition aconst(ie:ienv)(a:exp 64):option(word 64):=match cval a with Some w=>Some w
|None=>match xval ie a with Some c=>Some(n2w c) |None=>None end end.
Lemma aconst_eval {F} ie(s:state 64 F) a w v:iok ie s ->aconst ie a=Some w ->eval s a=Some v ->v=ValWord w.
Proof.
intros Ii C E;unfold aconst in C;destruct(cval a)as[w0|]eqn:Cv.
- injection C as <-;rewrite(cval_sound s a w0 Cv)in E;injection E as <-;reflexivity.
- destruct(xval ie a)as[c|]eqn:X;[|discriminate C];injection C as <-;exact(xval_eval ie s a c v Ii X E).
Qed.
Definition iassignA(ie:ienv)(y:varname)(e:exp 64):ienv:=match xval ie e with Some c=>iset ie y(c,c) |None=>iassign ie [] y e end.
Lemma iassignA_ok {F}(s:state 64 F) y e val ie:iok ie s ->eval s e=Some val ->iok(iassignA ie y e)(set_var y val s).
Proof.
intros Ii E;unfold iassignA;destruct(xval ie e)as[c|]eqn:X;[|exact(iassign_ok [] s y e val ie Ii(rok_nil s)E)].
rewrite(xval_eval ie s e c val Ii X E);apply(iok_set y(c,c)ie s(n2w c)Ii).
unfold xval in X;destruct(aev ie [] e)as[[lo hi]|];
[destruct((lo=?hi) &&(lo<?W64))eqn:B;[|discriminate X];injection X as <-;apply andb_true_iff in B as(_ & B);apply N.ltb_lt in B
|destruct(mpat e)as[[k a]|];[|discriminate X];destruct(aev ie [] a)as[[lo hi]|];[|discriminate X];
destruct((lo=?hi) &&(w2n k*lo<?W64))eqn:B;[|discriminate X];injection X as <-;apply andb_true_iff in B as(_ & B);apply N.ltb_lt in B];
cbn[fst snd];rewrite w2n_n2w,N.mod_small by(unfold W64 in B;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition cbdcA(y f:funname)(args:list(exp 64))(env:renv)(ie:ienv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [a]=>match aconst ie a with Some w=>(y,w2n w)::e' |None=>e' end |_=>e' end else e'.
(* Guards decided by the intervals: the dead branch is not checked. *)
Definition gdec(ie:ienv)(g:exp 64):option bool:=match g with
| Cmp asm.Equal a b=>match aev ie [] a,aev ie [] b with
| Some(la,ha),Some(lb,hb)=>if(ha<?lb) ||(hb<?la) then Some false else if(la=?ha) &&(lb=?hb) &&(la=?lb) then Some true else None |_,_=>None end
| Cmp asm.NotEqual a b=>match aev ie [] a,aev ie [] b with
| Some(la,ha),Some(lb,hb)=>if(ha<?lb) ||(hb<?la) then Some true else if(la=?ha) &&(lb=?hb) &&(la=?lb) then Some false else None |_,_=>None end
| _=>None end.
Lemma gdec_sound {F} ie g(s:state 64 F) w bv:gdec ie g=Some bv ->iok ie s ->eval s g=Some(ValWord w) ->if bv then w<>n2w 0 else w=n2w 0.
Proof.
intros D Ii E;destruct g as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm a b|sf e1 e2| | |];try discriminate D.
assert(Ev:exists wa wb,eval s a=Some(ValWord wa) /\eval s b=Some(ValWord wb) /\w=(if asm.word_cmp cm wa wb then n2w 1 else n2w 0)).
{ revert E;cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;destruct(eval s b)as[[[wb]| |]|];try discriminate.
intro E;injection E as E;exists wa,wb;split;[reflexivity|split;[reflexivity|]];rewrite <-E;destruct(asm.word_cmp cm wa wb);reflexivity. }
destruct Ev as(wa & wb & Ea & Eb & ->).
destruct cm;try discriminate D;cbn[gdec]in D;
(destruct(aev ie [] a)as[[la ha]|]eqn:Aa;[|discriminate D]);(destruct(aev ie [] b)as[[lb hb]|]eqn:Ab;[|discriminate D]);
destruct(aev_sound ie [] s Ii(rok_nil s)a la ha _ Aa Ea)as(xa & Qa & Ba);injection Qa as <-;
destruct(aev_sound ie [] s Ii(rok_nil s)b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-;cbn[asm.word_cmp].
- destruct((ha<?lb) ||(hb<?la))eqn:Sep.
+ injection D as <-;apply orb_true_iff in Sep;assert(Ne:wa<>wb)by(intro Q;subst;destruct Sep as[S|S];apply N.ltb_lt in S;lia).
destruct(bool_decide(wa=wb))eqn:Bd;[apply bool_decide_spec in Bd;contradiction|reflexivity].
+ destruct((la=?ha) &&(lb=?hb) &&(la=?lb))eqn:Same;[|discriminate D];injection D as <-.
repeat rewrite andb_true_iff in Same;destruct Same as((S1 & S2) & S3);apply N.eqb_eq in S1,S2,S3.
assert(Q:wa=wb)by(apply w2n_11;lia);subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate.
- destruct((ha<?lb) ||(hb<?la))eqn:Sep.
+ injection D as <-;apply orb_true_iff in Sep;assert(Ne:wa<>wb)by(intro Q;subst;destruct Sep as[S|S];apply N.ltb_lt in S;lia).
destruct(bool_decide(wa=wb))eqn:Bd;[apply bool_decide_spec in Bd;contradiction|cbn;discriminate].
+ destruct((la=?ha) &&(lb=?hb) &&(la=?lb))eqn:Same;[|discriminate D];injection D as <-.
repeat rewrite andb_true_iff in Same;destruct Same as((S1 & S2) & S3);apply N.eqb_eq in S1,S2,S3.
assert(Q:wa=wb)by(apply w2n_11;lia);subst;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity.
Qed.
Fixpoint exits(ie:ienv)(p:prog 64):bool:=match p with
| panLang.Return _=>true
| panLang.Call None _ _=>true
| Seq a b=>exits ie a || exits(post [] a ie)b
| If g a b=>match gdec ie g with Some true=>exits(refT [] g ie)a |Some false=>exits(refF g ie)b
|None=>exits(refT [] g ie)a && exits(refF g ie)b end
| Dec y _ e b=>exits(iassign ie [] y e)b
| DecCall y _ _ _ b=>exits(ikill y ie)b
| _=>false end.
Lemma exits_sound {F} p:forall ie(s t:state 64 F),exits ie p=true ->iok ie s ->evaluate(p,s)<>(None,t).
Proof.
induction p as[|x sh e p IHp|vk x e|x pop es|ea eb|ea eb|ea eb|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f l|x sh f l p IHp|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
intros ie s0 t0 X Ii E;cbn[exits]in X;try discriminate X.
- destruct(normal_decl _ _ _ _ _ _ E)as(v & u & Ev & Eb & _).
exact(IHp _ _ _ X(iassign_ok [] s0 x e v ie Ii(rok_nil s0)Ev)Eb).
- destruct(seq_done _ _ _ _ E)as(u & Ea & Eb);apply orb_true_iff in X as[X|X];[exact(IHp1 _ _ _ X Ii Ea)|].
exact(IHp2 _ _ _ X(post_sound [](p1,s0)ie None u eq_refl Ii(rok_nil s0)Ea(or_introl eq_refl))Eb).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s0 e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
assert(Xa:exits(refT [] e ie)p1=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exact X|exfalso;exact(Nz(gdec_sound ie e s0 w false Gd Ii G))|apply andb_true_iff in X;tauto]. }
exact(IHp1 _ _ _ Xa(refT_ok [] e ie s0 w Ii(rok_nil s0)G Nz)E).
+ apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
assert(Xb:exits(refF e ie)p2=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exfalso;exact(gdec_sound ie e s0 _ true Gd Ii G eq_refl)|exact X|apply andb_true_iff in X;tauto]. }
exact(IHp2 _ _ _ Xb(refF_ok e ie s0 Ii G)E).
- destruct o;[discriminate X|exact(tail_never_normal _ _ _ _ E)].
- destruct(binding_end _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val & u & last & _ & Ev & _).
refine(IHp _ _ _ X _ Ev).
apply(iok_kill x ie s0 _ Ii);intros k Nk;rewrite setv_other by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
- exact(ends_with_return_sound(panLang.Return e)eq_refl s0 t0 E).
Qed.
Definition pokA(env ix:renv)(ie:ienv)(e:exp 64)(n:N):bool:=pokI stat env ix ie e n || iptr [] stat env ie e n.
Fixpoint chkA(se:senv)(env ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkA se env ix ie a &&(exits ie a || chkA se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)(post [] a ie)b)
| If g a b=>match gdec ie g with Some true=>chkA se env ix(refT [] g ie)a |Some false=>chkA se env ix(refF g ie)b
|None=>chkA se env ix(refT [] g ie)a && chkA se env ix(refF g ie)b end
| While g b=>match ifix(fun J0=>post [] b(refT [] g J0))8 ie with
| Some J=>chkA se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT [] g J)b |None=>false end
| Dec y sh e b=>chkA((y,sh)::se)(decI stat y e env ie)(ck(neqv y)ix)(iassignA ie y e)b
| DecCall y sh f args b=>cokA env ix ie f args && chkA((y,sh)::se)(cbdcA y f args env ie)(ck(neqv y)ix)(ikill y ie)b
| panLang.Call o f args=>cokA env ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkA(srem key se)(ck(neqv key)env)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>pokA env ix ie de(8*n) |None=>false end end
| StoreByte de _=>pokA env ix ie de 1
| _=>true end.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chkA_step se env ix ie p(s:state 64 F) q u:lreach b e p s ->chkA se env ix ie p=true ->okH H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkA se' env' ix' ie' q=true /\okH H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+ exact(decI_ok isW wreq(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignA_ok s x e0 val ie Ii H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post [] p ie);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(post_sound [](p,s)ie None u eq_refl Ii(rok_nil s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT [] g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT [] g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(ifix_closed _ 7 J Cl),!ck_idem;exact A|split;[|split;[|split]]];
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
3:{ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
Qed.
Theorem chkA_sound se env ix ie q(u:state 64 F):chkA se env ix ie b=true ->okH H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkA se' env' ix' ie' q=true /\okH H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma storeA_site {F} H se env ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkA se env ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(ptr2_sound isW wreq(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(iptr_sound [] stat H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
Qed.
Lemma byteA_site {F} H se env ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkA se env ix ie(StoreByte de dv)=true ->
okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(ptr2_sound isW wreq(fun _=>[])inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(iptr_sound [] stat H env ie s de 1 dst Hd O Og Ii(rok_nil s)A D)].
Qed.
Lemma cokA_of se env ix ie q f args:chkA se env ix ie q=true ->calls_here q f args ->cokA env ix ie f args=true.
Proof. intros A Here;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[chkA]in A;apply andb_true_iff in A;tauto. Qed.
Lemma csub_eval {F} ie(s:state 64 F) e v:iok ie s ->eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros Ii E;unfold csub;destruct(xval ie e)as[c|]eqn:X;[rewrite(xval_eval ie s e c v Ii X E);reflexivity|].
destruct(opPair e)as[[[op a]b]|]eqn:Op;[|exact E];rewrite(opPair_sound e op a b Op)in E.
cbn[eval extra.OPT_MMAP]in E|-*;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E].
rewrite(csub1_eval ie s a va Ii Ea),(csub1_eval ie s b vb Ii Eb);exact E.
Qed.
Lemma wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA env ix ie f args=true ->isW f=true ->okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->
exists rs,wreq f(map(csub ie)args)=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(ptr2_sound isW wreq(fun _=>[])inS stat H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Definition ie0A(al:list(nat*N)*list(nat*(N*N)))(f:funname):ienv:=map(fun jb=>(pname f(fst jb),snd jb))(snd al).
Definition fcheckA(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) && forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&
chkA ps(env0(fun _=>fst al)f)[] (ie0A al f)bd)(alts f) |None=>false end.
Lemma entry_okA {F} H(s:state 64 F) f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheckA f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkA(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true /\okH H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkA se0 en0 [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA f=true.
Theorem actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA se env ix ie q=true /\okH H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkA_sound H rb start C Hd HS _ _ se0 en0 [] [] q u Root Ro(okIx_nil _)(iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokA_of se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(act_reached isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(ptr2_sound isW wreq(fun _=>[])inS stat H env _ s _ r a Hd Op Oix Og P(csub_eval ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iarg_ok in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie [] x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(aev_sound ie [] s Iip(rok_nil s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] _ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actA_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actA_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
(* Summarized calls: the requirements of wreq on the constant-substituted arguments, which evaluate as the originals. *)
Theorem actA_wcall b0 e0 q(s:state 64 F) f args:act isW rb start b0 e0 q s ->calls_here q f args ->isW f=true ->
exists ie rs,iok ie s /\wreq f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
destruct(wcallA_site H env ix ie f args s Hd(cokA_of se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A)))as(rs & Rq & Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(csub_eval ie s e v Iip E).
Qed.


End GlobalA.
End ProvA.
End Qz16ba.

Module Qz16bb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a Qz16b9 Qz16ba Qz2ef Qz8a Qz3b1 Qz22 Qz1028.
Local Opaque guest_table guestAst evaluate.
(* ProvCheckA with symbolic rooms: entries (x,(z,(k,c))) mean that local x holds an address with room k*value(z)+c below H.
   They are created by alloc(z), alloc(z+c), alloc(z*k) when z's interval excludes wraparound, and checked against the
   symbolic size requirements of summarized calls (wreqS: destination and size expressions). *)
Definition symE:=list(varname*(varname*(N*N))).


Definition ckS(pr:varname->bool)(sym:symE):symE:=filter(fun e=>pr(fst e) && pr(fst(snd e)))sym.






Definition avar(a:exp 64):option varname:=match a with Var Local z=>Some z |_=>None end.


Definition apat0(a:exp 64):option(varname*word 64*bool):=match a with
| Op asm.Add[Var Local z;Const c]=>Some(z,c,true) | Panop Mul[Var Local z;Const k]=>Some(z,k,false) |_=>None end.


(* Size patterns: z (k=1,c=0), z+c, z*k, with the interval of z ruling out wraparound. *)
Definition apat(ie:ienv)(a:exp 64):option(varname*(N*N)):=match avar a with Some z=>Some(z,(1,0))
|None=>match apat0 a with
| Some(z,c,b)=>match aev ie [] (Var Local z) with
| Some(_,hi)=>if b then(if hi+w2n c<?W64 then Some(z,(1,w2n c)) else None) else(if hi*w2n c<?W64 then Some(z,(w2n c,0)) else None)
| None=>None end
| None=>None end end.


Lemma raise_not_none {F} eid e(s t:state 64 F):evaluate(Raise eid e,s)<>(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP(eshapes s)eid),(eval s e);try destruct(_ && _)%bool;discriminate. Qed.
Fixpoint exitsS(ie:ienv)(p:prog 64):bool:=match p with
| panLang.Return _|Raise _ _=>true
| panLang.Call None _ _=>true
| Seq a b=>exitsS ie a || exitsS(post [] a ie)b
| If g a b=>match gdec ie g with Some true=>exitsS(refT [] g ie)a |Some false=>exitsS(refF g ie)b
|None=>exitsS(refT [] g ie)a && exitsS(refF g ie)b end
| Dec y _ e b=>exitsS(iassign ie [] y e)b
| DecCall y _ _ _ b=>exitsS(ikill y ie)b
| _=>false end.
Lemma exitsS_sound {F} p:forall ie(s t:state 64 F),exitsS ie p=true ->iok ie s ->evaluate(p,s)<>(None,t).
Proof.
induction p as[|x sh e p IHp|vk x e|x pop es|ea eb|ea eb|ea eb|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f l|x sh f l p IHp|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
intros ie s0 t0 X Ii E;cbn[exitsS]in X;try discriminate X.
- destruct(normal_decl _ _ _ _ _ _ E)as(v & u & Ev & Eb & _).
exact(IHp _ _ _ X(iassign_ok [] s0 x e v ie Ii(rok_nil s0)Ev)Eb).
- destruct(seq_done _ _ _ _ E)as(u & Ea & Eb);apply orb_true_iff in X as[X|X];[exact(IHp1 _ _ _ X Ii Ea)|].
exact(IHp2 _ _ _ X(post_sound [](p1,s0)ie None u eq_refl Ii(rok_nil s0)Ea(or_introl eq_refl))Eb).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s0 e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
assert(Xa:exitsS(refT [] e ie)p1=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exact X|exfalso;exact(Nz(gdec_sound ie e s0 w false Gd Ii G))|apply andb_true_iff in X;tauto]. }
exact(IHp1 _ _ _ Xa(refT_ok [] e ie s0 w Ii(rok_nil s0)G Nz)E).
+ apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
assert(Xb:exitsS(refF e ie)p2=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exfalso;exact(gdec_sound ie e s0 _ true Gd Ii G eq_refl)|exact X|apply andb_true_iff in X;tauto]. }
exact(IHp2 _ _ _ Xb(refF_ok e ie s0 Ii G)E).
- destruct o;[discriminate X|exact(tail_never_normal _ _ _ _ E)].
- destruct(binding_end _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val & u & last & _ & Ev & _).
refine(IHp _ _ _ X _ Ev).
apply(iok_kill x ie s0 _ Ii);intros k Nk;rewrite setv_other by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
- exact(raise_not_none eid e s0 t0 E).
- exact(ends_with_return_sound(panLang.Return e)eq_refl s0 t0 E).
Qed.
(* Else branch of c <+ z: z <= c. *)
Definition lpat(g:exp 64):option(word 64*varname):=match g with Cmp asm.Lower(Const c)(Var Local z)=>Some(c,z) |_=>None end.
Lemma lpat_sound g c z:lpat g=Some(c,z) ->g=Cmp asm.Lower(Const c)(Var Local z).
Proof. unfold lpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <-;reflexivity. Qed.
Definition refFS(g:exp 64)(ie:ienv):ienv:=match lpat g with
| Some(c,z)=>match iget ie z with Some(lz,hz)=>if lz<=?w2n c then iset ie z(lz,N.min hz(w2n c)) else ie |None=>iset ie z(0,w2n c) end
| None=>refF g ie end.
Lemma refFS_ok {F} g ie(s:state 64 F):iok ie s ->eval s g=Some(ValWord(n2w 0)) ->iok(refFS g ie)s.
Proof.
intros O G;unfold refFS;destruct(lpat g)as[[c z]|]eqn:Lp;[|exact(refF_ok g ie s O G)].
pose proof(lpat_sound g c z Lp)as ->.
assert(Wz:exists wz,FLOOKUP(locals s)z=Some(ValWord wz) /\w2n wz<=w2n c).
{ cbn[eval]in G;destruct(FLOOKUP(locals s)z)as[[[wz]| |]|]eqn:Lz;cbn in G;try discriminate G.
exists wz;split;[reflexivity|].
lazymatch type of G with context[if ?b then _ else _]=>destruct b eqn:Wc end.
- exfalso;injection G as G;vm_compute in G;discriminate G.
- apply N.nlt_ge;intro Q;pose proof(proj2(WORD_LO c wz)Q)as T;
lazymatch type of Wc with ?b=false=>assert(T':b=true)by exact T end;congruence. }
destruct Wz as(wz & Lz & Nl).
destruct(iget ie z)as[[lz hz]|]eqn:Gz.
2:{ intros y lo hi[Eq|I];[injection Eq as <- <- <-;exists wz;split;[exact Lz|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O y lo hi I). }
destruct(lz<=?w2n c)eqn:Le;[|exact O];apply N.leb_le in Le.
destruct(O z lz hz(iget_in _ _ _ Gz))as(wz' & Lz' & Bz);rewrite Lz in Lz';injection Lz' as <-.
intros y lo hi[Eq|I];[injection Eq as <- <- <-;exists wz;split;[exact Lz|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O y lo hi I).
Qed.
(* Post of an If whose then-branch exits: the else-branch refinement survives. *)
Definition postS(ie:ienv)(p:prog 64):ienv:=match p with
| If g a b=>if exitsS(refT [] g ie)a then post [] b(refFS g ie) else post [] p ie
| _=>post [] p ie end.
Lemma postS_sound {F} ie p(s t:state 64 F):iok ie s ->evaluate(p,s)=(None,t) ->iok(postS ie p)t.
Proof.
intros Ii E;assert(Df:iok(post [] p ie)t) by exact(post_sound [](p,s)ie None t(proj2(forallb_forall _ _)(fun x(H:In x [])=>match H with end))Ii(rok_nil s)E(or_introl eq_refl)).
destruct p;try exact Df;cbn[postS].
destruct(exitsS(refT [] e ie)p1)eqn:X;[|exact Df].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok [] e ie s w Ii(rok_nil s)G Nz)E).
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
exact(post_sound [](p2,s)(refFS e ie)None t eq_refl(refFS_ok e ie s Ii G)(rok_nil s)E(or_introl eq_refl)).
Qed.
Section ProvS.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
(* Return contracts: an interval for the result of a call, justified by HR below. *)
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Definition symok(sym:symE)(d sz:exp 64):bool:=match avar d with
| Some x=>match avar sz with
| Some z=>existsb(fun e=>bool_decide(fst e=x) && bool_decide(fst(snd e)=z) &&(1<=?fst(snd(snd e))))sym
| None=>match apat0 sz with Some(z,k,false)=>existsb(fun e=>bool_decide(fst e=x) && bool_decide(fst(snd e)=z) &&(w2n k<=?fst(snd(snd e))))sym |_=>false end end
| None=>false end.
Definition reqok(env:renv)(sym:symE)(ix:renv)(ie:ienv)(r:exp 64*exp 64):bool:=match xval ie(snd r)with
| Some c=>ptr_ok2 stat env(ixi ie++ix)(csub ie(fst r))c
| None=>symok sym(fst r)(snd r) ||match aev ie [] (snd r)with Some(_,hi)=>ptr_ok2 stat env(ixi ie++ix)(csub ie(fst r))hi |None=>false end end.
Definition cokS(env:renv)(sym:symE)(ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreqS f args with Some rs=>forallb(reqok env sym ix ie)rs |None=>false end
else inS f && existsb(altok stat env ix ie args)(alts f).
Definition cbdcS(y f:funname)(args:list(exp 64))(sym:symE)(ie:ienv):symE:=
let s':=ckS(neqv y)sym in if bool_decide(f=strlit "alloc") then match args with
| [a]=>match apat ie a with Some(z,kc)=>if bool_decide(z=y) then s' else(y,(z,kc))::s' |None=>s' end |_=>s' end else s'.
Fixpoint chkS(se:senv)(env:renv)(sym:symE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkS se env sym ix ie a &&(exitsS ie a ||
chkS se(ck(fun k=>keeps_local k a)env)(ckS(fun k=>keeps_local k a)sym)(ck(fun k=>keeps_local k a)ix)(postS ie a)b)
| If g a b=>match gdec ie g with Some true=>chkS se env sym ix(refT [] g ie)a |Some false=>chkS se env sym ix(refFS g ie)b
|None=>chkS se env sym ix(refT [] g ie)a && chkS se env sym ix(refFS g ie)b end
| While g b=>match ifix(fun J0=>post [] b(refT [] g J0))8 ie with
| Some J=>chkS se(ck(fun k=>keeps_local k b)env)(ckS(fun k=>keeps_local k b)sym)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT [] g J)b |None=>false end
| Dec y sh e b=>chkS((y,sh)::se)(decI stat y e env ie)(ckS(neqv y)sym)(ck(neqv y)ix)(iassignA ie y e)b
| DecCall y sh f args b=>cokS env sym ix ie f args && chkS((y,sh)::se)(cbdcA y f args env ie)(cbdcS y f args sym ie)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd |None=>ikill y ie end)b
| panLang.Call o f args=>cokS env sym ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkS(srem key se)(ck(neqv key)env)(ckS(neqv key)sym)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>pokA stat env ix ie de(8*n) |None=>false end end
| StoreByte de _=>pokA stat env ix ie de 1
| _=>true end.
End ProvS.


Section ProvS2.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
(* Return contracts: an interval for the result of a call, justified by HR below. *)
Variable rets:funname->list(exp 64)->ienv->option(N*N).




Section ActS.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.




End ActS.




Definition fcheckS(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) && forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&
chkS isW wreqS alts inS stat rets ps(env0(fun _=>fst al)f)[] [] (ie0A al f)bd)(alts f) |None=>false end.


End ProvS2.
Section GlobalS.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
(* Return contracts: an interval for the result of a call, justified by HR below. *)
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkS isW wreqS alts inS stat rets se0 en0 [] [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckS isW wreqS alts inS stat rets f=true.
Hypothesis HRall:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.






(* Summarized calls: every (destination,size) requirement of wreqS holds for the evaluated destination and size. *)




End GlobalS.
End Qz16bb.

Module LinDom.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a.
Import ZArith.
Local Opaque guest_table guestAst evaluate.
(* Linear forms over word-valued locals (Z coefficients), bounded on the interval box, with a one-relation entailment.
   Used for parameter-relative rooms: room(x) >= L, guards L1 < L2, and size requirements. *)
Definition lin:=(Z*list(varname*Z))%type.
Fixpoint lterm {F}(s:state 64 F)(ts:list(varname*Z)):option Z:=match ts with []=>Some 0%Z
|(x,a)::r=>match FLOOKUP(locals s)x,lterm s r with Some(Val(Word w)),Some t=>Some(a*Z.of_N(w2n w)+t)%Z |_,_=>None end end.
Definition leval {F}(s:state 64 F)(L:lin):option Z:=option_map(Z.add(fst L))(lterm s(snd L)).
Fixpoint lins(x:varname)(a:Z)(ts:list(varname*Z)):list(varname*Z):=match ts with []=>[(x,a)]
|(y,b)::r=>if bool_decide(y=x) then(y,(a+b)%Z)::r else(y,b)::lins x a r end.
Fixpoint lnormt(ts:list(varname*Z)):list(varname*Z):=match ts with []=>[] |(x,a)::r=>lins x a(lnormt r) end.
Lemma lterm_lins {F}(s:state 64 F) x a ts:lterm s(lins x a ts)=lterm s((x,a)::ts).
Proof.
induction ts as[|[y b]r IH];cbn[lins lterm];[reflexivity|].
destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst y;cbn[lterm].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try reflexivity;destruct(lterm s r);[f_equal;lia|reflexivity].
- cbn[lterm];rewrite IH;cbn[lterm].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|],(FLOOKUP(locals s)y)as[[[w']| |]|];try reflexivity;
destruct(lterm s r);try reflexivity;f_equal;lia.
Qed.
Lemma lterm_norm {F}(s:state 64 F) ts:lterm s(lnormt ts)=lterm s ts.
Proof.
induction ts as[|[x a]r IH];[reflexivity|];cbn[lnormt];rewrite lterm_lins;cbn[lterm];rewrite IH;reflexivity.
Qed.




Definition ladd(L1 L2:lin):lin:=((fst L1+fst L2)%Z,snd L1++snd L2).
Definition lscale(k:Z)(L:lin):lin:=((k*fst L)%Z,map(fun p=>(fst p,(k*snd p)%Z))(snd L)).
Definition lsub(L1 L2:lin):lin:=ladd L1(lscale(-1)L2).
Definition lconst(c:Z):lin:=(c,[]).
Lemma lterm_app {F}(s:state 64 F) t1 t2 v1 v2:lterm s t1=Some v1 ->lterm s t2=Some v2 ->lterm s(t1++t2)=Some(v1+v2)%Z.
Proof.
revert v1;induction t1 as[|[x a]r IH];intros v1 E1 E2;cbn[lterm app]in *;[injection E1 as <-;rewrite E2;f_equal;lia|].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E1;destruct(lterm s r)as[t|]eqn:R;[|discriminate E1].
injection E1 as <-;rewrite(IH t eq_refl E2);f_equal;lia.
Qed.
Lemma lterm_scale {F}(s:state 64 F) k t v:lterm s t=Some v ->lterm s(map(fun p=>(fst p,(k*snd p)%Z))t)=Some(k*v)%Z.
Proof.
revert v;induction t as[|[x a]r IH];intros v E;cbn[lterm map fst snd]in *;[injection E as <-;f_equal;lia|].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E;destruct(lterm s r)as[tr|]eqn:R;[|discriminate E].
injection E as <-;rewrite(IH tr eq_refl);f_equal;lia.
Qed.
Lemma leval_add {F}(s:state 64 F) L1 L2 v1 v2:leval s L1=Some v1 ->leval s L2=Some v2 ->leval s(ladd L1 L2)=Some(v1+v2)%Z.
Proof.
unfold leval,ladd;cbn[fst snd];destruct(lterm s(snd L1))as[t1|]eqn:T1;[|discriminate];destruct(lterm s(snd L2))as[t2|]eqn:T2;[|discriminate].
cbn;intros E1 E2;injection E1 as <-;injection E2 as <-;rewrite(lterm_app s _ _ t1 t2 T1 T2);cbn;f_equal;lia.
Qed.
Lemma leval_scale {F}(s:state 64 F) k L v:leval s L=Some v ->leval s(lscale k L)=Some(k*v)%Z.
Proof.
unfold leval,lscale;cbn[fst snd];destruct(lterm s(snd L))as[t|]eqn:T;[|discriminate].
cbn;intro E;injection E as <-;rewrite(lterm_scale s k _ t T);cbn;f_equal;lia.
Qed.
Lemma leval_sub {F}(s:state 64 F) L1 L2 v1 v2:leval s L1=Some v1 ->leval s L2=Some v2 ->leval s(lsub L1 L2)=Some(v1-v2)%Z.
Proof. intros E1 E2;unfold lsub;rewrite(leval_add s _ _ v1(-1*v2)E1(leval_scale s(-1)L2 v2 E2));f_equal;lia. Qed.
(* Box bounds of a normalized form. *)
Fixpoint tmax(ie:ienv)(ts:list(varname*Z)):option Z:=match ts with []=>Some 0%Z
|(x,a)::r=>match iget ie x,tmax ie r with Some(lo,hi),Some m=>Some((if(0<=?a)%Z then a*Z.of_N hi else a*Z.of_N lo)+m)%Z |_,_=>None end end.
Fixpoint tmin(ie:ienv)(ts:list(varname*Z)):option Z:=match ts with []=>Some 0%Z
|(x,a)::r=>match iget ie x,tmin ie r with Some(lo,hi),Some m=>Some((if(0<=?a)%Z then a*Z.of_N lo else a*Z.of_N hi)+m)%Z |_,_=>None end end.
Definition lmax(ie:ienv)(L:lin):option Z:=option_map(Z.add(fst L))(tmax ie(lnormt(snd L))).
Definition lmin(ie:ienv)(L:lin):option Z:=option_map(Z.add(fst L))(tmin ie(lnormt(snd L))).
Lemma tbound_sound {F} ie(s:state 64 F) ts mx mn:iok ie s ->tmax ie ts=Some mx ->tmin ie ts=Some mn ->exists v,lterm s ts=Some v /\(mn<=v<=mx)%Z.
Proof.
intro O;revert mx mn;induction ts as[|[x a]r IH];intros mx mn X N;cbn[tmax tmin lterm]in *.
- injection X as <-;injection N as <-;exists 0%Z;split;[reflexivity|lia].
- destruct(iget ie x)as[[lo hi]|]eqn:G;[|discriminate X].
destruct(tmax ie r)as[mr|];[|discriminate X];destruct(tmin ie r)as[nr|];[|discriminate N].
injection X as <-;injection N as <-.
destruct(IH mr nr eq_refl eq_refl)as(v & Ev & Bv).
destruct(O x lo hi(iget_in _ _ _ G))as(w & Lw & Bw);rewrite Lw,Ev.
exists(a*Z.of_N(w2n w)+v)%Z;split;[reflexivity|].
destruct(Z.leb_spec 0 a);nia.
Qed.
Lemma tmax_tmin ie ts m:tmax ie ts=Some m ->exists n,tmin ie ts=Some n.
Proof.
revert m;induction ts as[|[x a]r IH];intros m X;cbn[tmax tmin]in *;[eauto|].
destruct(iget ie x)as[[lo hi]|];[|discriminate X];destruct(tmax ie r)as[mr|]eqn:R;[|discriminate X].
destruct(IH mr eq_refl)as(n & ->);eauto.
Qed.
Lemma tmin_tmax ie ts m:tmin ie ts=Some m ->exists n,tmax ie ts=Some n.
Proof.
revert m;induction ts as[|[x a]r IH];intros m X;cbn[tmax tmin]in *;[eauto|].
destruct(iget ie x)as[[lo hi]|];[|discriminate X];destruct(tmin ie r)as[mr|]eqn:R;[|discriminate X].
destruct(IH mr eq_refl)as(n & ->);eauto.
Qed.
Lemma lmax_sound {F} ie(s:state 64 F) L m:iok ie s ->lmax ie L=Some m ->exists v,leval s L=Some v /\(v<=m)%Z.
Proof.
intros O X;unfold lmax in X;destruct(tmax ie(lnormt(snd L)))as[t|]eqn:T;[|discriminate X];injection X as <-.
destruct(tmax_tmin _ _ _ T)as(n & N);destruct(tbound_sound ie s _ t n O T N)as(v & Ev & Bv).
rewrite lterm_norm in Ev;exists(fst L+v)%Z;split;[unfold leval;rewrite Ev;reflexivity|lia].
Qed.
Lemma lmin_sound {F} ie(s:state 64 F) L m:iok ie s ->lmin ie L=Some m ->exists v,leval s L=Some v /\(m<=v)%Z.
Proof.
intros O X;unfold lmin in X;destruct(tmin ie(lnormt(snd L)))as[t|]eqn:T;[|discriminate X];injection X as <-.
destruct(tmin_tmax _ _ _ T)as(n & N);destruct(tbound_sound ie s _ n t O N T)as(v & Ev & Bv).
rewrite lterm_norm in Ev;exists(fst L+v)%Z;split;[unfold leval;rewrite Ev;reflexivity|lia].
Qed.
(* Relations: each R means R <= 0. *)
Definition rok_lin {F}(rels:list lin)(s:state 64 F):=forall R,In R rels ->exists v,leval s R=Some v /\(v<=0)%Z.


Definition leq0(ie:ienv)(L:lin):bool:=match lmax ie L with Some m=>(m<=?0)%Z |None=>false end.
End LinDom.

Module LinRel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a Qz16b9 Qz16ba Qz16bb LinDom Qzfc9 Qz1256 Qz1038.
Local Opaque guest_table guestAst evaluate.
(* Linear bounds of expressions: lb returns forms (L,U) with L <= value <= U, using a two-relation entailment for
   the no-wraparound side conditions, with the interval evaluator as fallback. *)
Definition mults2:list Z:=[1;2;4;8;16]%Z.
Definition ent(ie:ienv)(rels:list lin)(L:lin):bool:=
leq0 ie L || existsb(fun R=>existsb(fun t=>leq0 ie(lsub L(lscale t R)))mults2)rels ||
existsb(fun R1=>existsb(fun R2=>existsb(fun t1=>existsb(fun t2=>leq0 ie(lsub(lsub L(lscale t1 R1))(lscale t2 R2)))mults2)mults2)rels)rels.
Lemma leq0_sound {F} ie(s:state 64 F) L v:iok ie s ->leq0 ie L=true ->leval s L=Some v ->(v<=0)%Z.
Proof.
intros O E Ev;unfold leq0 in E;destruct(lmax ie L)as[m|]eqn:M;[|discriminate E];apply Z.leb_le in E.
destruct(lmax_sound ie s L m O M)as(v' & Ev' & B);rewrite Ev in Ev';injection Ev' as <-;lia.
Qed.
Lemma mults2_pos t:In t mults2 ->(0<=t)%Z.
Proof. unfold mults2;cbn;intuition lia. Qed.
Lemma ent_sound {F} ie rels(s:state 64 F) L v:iok ie s ->rok_lin rels s ->ent ie rels L=true ->leval s L=Some v ->(v<=0)%Z.
Proof.
intros O R E Ev;unfold ent in E;apply orb_true_iff in E as[E|E];[apply orb_true_iff in E as[E|E]|].
- exact(leq0_sound ie s L v O E Ev).
- apply existsb_exists in E as(Rr & Ir & E);apply existsb_exists in E as(t & It & E);pose proof(mults2_pos t It).
destruct(R Rr Ir)as(vr & Er & Br).
pose proof(leq0_sound ie s _ _ O E(leval_sub s L _ v(t*vr)Ev(leval_scale s t Rr vr Er)));nia.
- apply existsb_exists in E as(R1 & I1 & E);apply existsb_exists in E as(R2 & I2 & E).
apply existsb_exists in E as(t1 & It1 & E);apply existsb_exists in E as(t2 & It2 & E).
pose proof(mults2_pos t1 It1);pose proof(mults2_pos t2 It2).
destruct(R R1 I1)as(v1 & E1 & B1);destruct(R R2 I2)as(v2 & E2 & B2).
pose proof(leq0_sound ie s _ _ O E(leval_sub s _ _ _(t2*v2)(leval_sub s L _ v(t1*v1)Ev(leval_scale s t1 R1 v1 E1))(leval_scale s t2 R2 v2 E2)));nia.
Qed.
Lemma leval_const {F}(s:state 64 F) c:leval s(lconst c)=Some c.
Proof. unfold leval,lconst;cbn;f_equal;lia. Qed.
Definition lx(x:varname):lin:=(0%Z,[(x,1%Z)]).
Lemma leval_lx {F}(s:state 64 F) x w:FLOOKUP(locals s)x=Some(ValWord w) ->leval s(lx x)=Some(Z.of_N(w2n w)).
Proof. intro L;unfold leval,lx;cbn[snd fst lterm];rewrite L;cbn[option_map ValWord];f_equal;ring. Qed.
Definition WM:Z:=18446744073709551615%Z.


Definition lbok {F}(s:state 64 F)(p:lin*lin)(w:word 64):=exists a b,leval s(fst p)=Some a /\leval s(snd p)=Some b /\(a<=Z.of_N(w2n w)<=b)%Z.
Definition afb(ie:ienv)(e:exp 64):option(lin*lin):=match aev ie [] e with Some(lo,hi)=>Some(lconst(Z.of_N lo),lconst(Z.of_N hi)) |None=>None end.
Lemma afb_sound {F} ie(s:state 64 F) e p v:iok ie s ->afb ie e=Some p ->eval s e=Some v ->exists w,v=ValWord w /\lbok s p w.
Proof.
intros O A E;unfold afb in A;destruct(aev ie [] e)as[[lo hi]|]eqn:Ae;[|discriminate A];injection A as <-.
destruct(aev_sound ie [] s O(rok_nil s)e lo hi v Ae E)as(w & -> & B);exists w;split;[reflexivity|].
exists(Z.of_N lo),(Z.of_N hi);cbn[fst snd];rewrite !leval_const;split;[reflexivity|split;[reflexivity|lia]].
Qed.
Section LB.
Variable ie:ienv.
Variable R:list lin.
Definition laddc(ra rb:option(lin*lin))(e:exp 64):option(lin*lin):=match ra,rb with
| Some(la,ha),Some(lb0,hb)=>if ent ie R(ladd(ladd ha hb)(lconst(-WM))) then Some(ladd la lb0,ladd ha hb) else afb ie e |_,_=>afb ie e end.
Definition lsubc(ra rb:option(lin*lin))(e:exp 64):option(lin*lin):=match ra,rb with
| Some(la,ha),Some(lb0,hb)=>if ent ie R(lsub hb la) then Some(lsub la hb,lsub ha lb0) else afb ie e |_,_=>afb ie e end.
Definition lmulc(k:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with
| Some(la,ha)=>if ent ie R(ladd(lscale(Z.of_N(w2n k))ha)(lconst(-WM))) then Some(lscale(Z.of_N(w2n k))la,lscale(Z.of_N(w2n k))ha) else afb ie e |None=>afb ie e end.
(* k*(a>>c) <= (k/2^c)*a when 2^c divides k. *)
Definition lmulsh(k c:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with
| Some(_,ha)=>let q:=Z.of_N(w2n k/2^w2n c) in
if(w2n c<?64) &&(w2n k mod 2^w2n c=?0) && ent ie R(ladd(lscale q ha)(lconst(-WM))) then Some(lconst 0,lscale q ha) else afb ie e
|None=>afb ie e end.
Definition lshc(c:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with
| Some(_,ha)=>if w2n c<?64 then Some(lconst 0,ha) else afb ie e |None=>afb ie e end.
Fixpoint lb(e:exp 64):option(lin*lin):=match e with
| Const c=>Some(lconst(Z.of_N(w2n c)),lconst(Z.of_N(w2n c)))
| Var Local x=>match iget ie x with Some _=>Some(lx x,lx x) |None=>None end
| Op asm.Add[a;b]=>laddc(lb a)(lb b)e
| Op asm.Sub[a;b]=>lsubc(lb a)(lb b)e
| Panop Mul[a;Const k]=>match a with panLang.Shift ast.Lsr a0(Const c)=>lmulsh k c(lb a0)e |_=>lmulc k(lb a)e end
| Panop Mul[Const k;b]=>lmulc k(lb b)e
| panLang.Shift ast.Lsr a(Const c)=>lshc c(lb a)e
| _=>afb ie e end.
Lemma lsr_eval {F}(s:state 64 F) a c v:w2n c<64 ->eval s(panLang.Shift ast.Lsr a(Const c))=Some v ->
exists wa,eval s a=Some(ValWord wa) /\v=ValWord(word_lsr wa(w2n c)).
Proof.
intro Lc;cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;intro E;exists wa;split;[reflexivity|].
unfold wordLang.word_sh in E;cbn in E;rewrite(proj2(N.leb_gt 64(w2n c))Lc),andb_false_r in E;cbn in E;injection E as <-;reflexivity.
Qed.
Lemma mulr_eval {F}(s:state 64 F) a k v:eval s(Panop Mul[a;Const k])=Some v ->exists wa,eval s a=Some(ValWord wa) /\v=ValWord(wa*k)%w.
Proof. intro E;destruct(mul_inputs s a k v E)as(wa & Ea & ->);exists wa;split;[exact Ea|reflexivity]. Qed.
Lemma mull_eval {F}(s:state 64 F) k b v:eval s(Panop Mul[Const k;b])=Some v ->exists wa,eval s b=Some(ValWord wa) /\v=ValWord(wa*k)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s b)as[[[wb]| |]|];try discriminate;intros[= <-];exists wb;split;[reflexivity|].
f_equal;apply WORD_MULT_COMM.
Qed.
Section LBS.
Context {F:Type}(s:state 64 F).
Hypothesis Ii:iok ie s.
Hypothesis Rk:rok_lin R s.
Definition lbres(a:exp 64)(r:option(lin*lin)):=forall p v,r=Some p ->eval s a=Some v ->exists w,v=ValWord w /\lbok s p w.
Lemma laddc_sound a b ra rb:lbres a ra ->lbres b rb ->lbres(Op asm.Add[a;b])(laddc ra rb(Op asm.Add[a;b])).
Proof.
intros Ha Hb p v A E;unfold laddc in A.
destruct ra as[[la ha]|];[|exact(afb_sound ie s _ p v Ii A E)];destruct rb as[[lb0 hb]|];[|exact(afb_sound ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(afb_sound ie s _ p v Ii A E)];injection A as <-.
destruct(add_inputs s a b v E)as(wa & wb & Ea & Eb & ->).
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
destruct(Hb _ _ eq_refl Eb)as(xb & Qb & b1 & b2 & Lb & Ub & Bb);injection Qb as <-;cbn[fst snd]in Lb,Ub.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_add s _ _ _ _(leval_add s _ _ _ _ Ua Ub)(leval_const s(-WM))))as W.
exists(wa+wb)%w;split;[reflexivity|];unfold lbok.
rewrite wadd by(unfold WM in W;change(dimword 64)with 18446744073709551616;lia).
exists(a1+b1)%Z,(a2+b2)%Z;cbn[fst snd];split;[exact(leval_add s _ _ _ _ La Lb)|split;[exact(leval_add s _ _ _ _ Ua Ub)|lia]].
Qed.
Lemma lsubc_sound a b ra rb:lbres a ra ->lbres b rb ->lbres(Op asm.Sub[a;b])(lsubc ra rb(Op asm.Sub[a;b])).
Proof.
intros Ha Hb p v A E;unfold lsubc in A.
destruct ra as[[la ha]|];[|exact(afb_sound ie s _ p v Ii A E)];destruct rb as[[lb0 hb]|];[|exact(afb_sound ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(afb_sound ie s _ p v Ii A E)];injection A as <-.
destruct(sub_inputs s a b v E)as(wa & wb & Ea & Eb & ->).
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
destruct(Hb _ _ eq_refl Eb)as(xb & Qb & b1 & b2 & Lb & Ub & Bb);injection Qb as <-;cbn[fst snd]in Lb,Ub.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_sub s _ _ _ _ Ub La))as W.
assert(Le:w2n wb<=w2n wa) by lia.
exists(wa-wb)%w;split;[reflexivity|];unfold lbok.
rewrite word_sub_w2n by(apply WORD_LS;exact Le).
exists(a1-b2)%Z,(a2-b1)%Z;cbn[fst snd];split;[exact(leval_sub s _ _ _ _ La Ub)|split;[exact(leval_sub s _ _ _ _ Ua Lb)|lia]].
Qed.
Lemma lmulc_sound a k e ra:lbres a ra ->(forall v,eval s e=Some v ->exists wa,eval s a=Some(ValWord wa) /\v=ValWord(wa*k)%w) ->lbres e(lmulc k ra e).
Proof.
intros Ha Ev p v A E;unfold lmulc in A.
destruct ra as[[la ha]|];[|exact(afb_sound ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(afb_sound ie s _ p v Ii A E)];injection A as <-.
destruct(Ev v E)as(wa & Ea & ->).
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_add s _ _ _ _(leval_scale s _ _ _ Ua)(leval_const s(-WM))))as W.
exists(wa*k)%w;split;[reflexivity|];unfold lbok.
rewrite wmul_small by(unfold WM in W;change(dimword 64)with 18446744073709551616;nia).
exists(Z.of_N(w2n k)*a1)%Z,(Z.of_N(w2n k)*a2)%Z;cbn[fst snd];split;[exact(leval_scale s _ _ _ La)|split;[exact(leval_scale s _ _ _ Ua)|nia]].
Qed.
Lemma lmulsh_sound a0 k c ra:lbres a0 ra ->lbres(Panop Mul[panLang.Shift ast.Lsr a0(Const c);Const k])(lmulsh k c ra(Panop Mul[panLang.Shift ast.Lsr a0(Const c);Const k])).
Proof.
intros Ha p v A E;unfold lmulsh in A.
destruct ra as[[la ha]|];[|exact(afb_sound ie s _ p v Ii A E)].
destruct((w2n c<?64) &&(w2n k mod 2^w2n c=?0) && ent ie R _)eqn:Cnd;[|exact(afb_sound ie s _ p v Ii A E)];injection A as <-.
repeat rewrite andb_true_iff in Cnd;destruct Cnd as((Lc & Dv) & En);apply N.ltb_lt in Lc;apply N.eqb_eq in Dv.
destruct(mulr_eval s _ k v E)as(x & Ex & ->);destruct(lsr_eval s a0 c _ Lc Ex)as(wa & Ea & Qx);injection Qx as ->.
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
set(q:=w2n k/2^w2n c) in *.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_add s _ _ _ _(leval_scale s _ _ _ Ua)(leval_const s(-WM))))as W.
assert(P2:2^w2n c<>0) by(apply N.pow_nonzero;discriminate).
assert(Kq:w2n k=q*2^w2n c) by(pose proof(N.div_mod(w2n k)(2^w2n c)P2)as D;unfold q;rewrite Dv in D;lia).
assert(Dl:2^w2n c*(w2n wa/2^w2n c)<=w2n wa) by(pose proof(N.div_mod(w2n wa)(2^w2n c)P2);lia).
assert(Bd:w2n wa/2^w2n c*w2n k<=q*w2n wa) by(rewrite Kq;nia).
assert(Wl:w2n(word_lsr wa(w2n c))=w2n wa/2^w2n c) by apply w2n_lsr.
exists(word_lsr wa(w2n c)*k)%w;split;[reflexivity|];unfold lbok.
rewrite wmul_small by(rewrite Wl;unfold WM in W;change(dimword 64)with 18446744073709551616;nia).
exists 0%Z,(Z.of_N q*a2)%Z;cbn[fst snd];rewrite leval_const;split;[reflexivity|split;[exact(leval_scale s _ _ _ Ua)|]].
rewrite Wl;nia.
Qed.
Lemma lshc_sound a c ra:lbres a ra ->lbres(panLang.Shift ast.Lsr a(Const c))(lshc c ra(panLang.Shift ast.Lsr a(Const c))).
Proof.
intros Ha p v A E;unfold lshc in A.
destruct ra as[[la ha]|];[|exact(afb_sound ie s _ p v Ii A E)].
destruct(w2n c<?64)eqn:Lc;[|exact(afb_sound ie s _ p v Ii A E)];injection A as <-;apply N.ltb_lt in Lc.
destruct(lsr_eval s a c v Lc E)as(wa & Ea & ->).
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
assert(P2:2^w2n c<>0) by(apply N.pow_nonzero;discriminate).
assert(Dl:w2n wa/2^w2n c<=w2n wa) by(pose proof(N.div_mod(w2n wa)(2^w2n c)P2);nia).
exists(word_lsr wa(w2n c));split;[reflexivity|];unfold lbok;rewrite w2n_lsr.
exists 0%Z,a2;cbn[fst snd];rewrite leval_const;split;[reflexivity|split;[exact Ua|lia]].
Qed.
Ltac afbt A E:=first[exact(afb_sound ie s _ _ _ Ii A E)|lazymatch type of A with context[match ?x with _=>_ end]=>destruct x;afbt A E end].
Lemma lb_sound:forall e,lbres e(lb e).
Proof.
fix IH 1;intros e p v A E.
destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[lb]in A;try exact(afb_sound ie s _ p v Ii A E).
- injection A as <-;cbn[eval]in E;injection E as <-;exists c;split;[reflexivity|].
exists(Z.of_N(w2n c)),(Z.of_N(w2n c));cbn[fst snd];rewrite leval_const;split;[reflexivity|split;[reflexivity|lia]].
- destruct vk;[|exact(afb_sound ie s _ p v Ii A E)].
destruct(iget ie x)as[[lo hi]|]eqn:G;[|discriminate A];injection A as <-.
destruct(Ii x lo hi(iget_in _ _ _ G))as(w & L & _);cbn[eval]in E;rewrite L in E;injection E as <-.
exists w;split;[reflexivity|];exists(Z.of_N(w2n w)),(Z.of_N(w2n w));cbn[fst snd];rewrite(leval_lx s x w L);split;[reflexivity|split;[reflexivity|lia]].
- destruct bop;try exact(afb_sound ie s _ p v Ii A E);destruct l as[|a[|b[|c rest]]];try exact(afb_sound ie s _ p v Ii A E).
+ exact(laddc_sound a b _ _(IH a)(IH b)p v A E).
+ exact(lsubc_sound a b _ _(IH a)(IH b)p v A E).
- destruct pop;destruct l as[|a[|b[|c rest]]];try exact(afb_sound ie s _ p v Ii A E).
2:{ pose proof(IH a)as IHa;pose proof(IH b)as IHb.
destruct b as[k|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf b0 c0| | |].
1:{ destruct a as[k'|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf a0 c0| | |];
try exact(lmulc_sound _ k _ _ IHa(mulr_eval s _ k)p v A E).
destruct sf;try exact(lmulc_sound _ k _ _ IHa(mulr_eval s _ k)p v A E).
destruct c0 as[c|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf b0 c0| | |];
try exact(lmulc_sound _ k _ _ IHa(mulr_eval s _ k)p v A E).
exact(lmulsh_sound a0 k c _(IH a0)p v A E). }
all:destruct a as[k|vk2 y2|es2|i2 e3|nm2 fl2|fn2 e3|sh2 e3|e3|e3|bop2 l2|pop2 l2|cm2 e3 e4|sf2 a0 c2| | |];
first[exact(afb_sound ie s _ p v Ii A E)|exact(lmulc_sound _ k _ _ IHb(mull_eval s k _)p v A E)]. }
all:afbt A E.
- destruct sf;try exact(afb_sound ie s _ p v Ii A E).
destruct e2 as[c|vk y|es|i e3|nm fl|fn e3|sh e3|e3|e3|bop l|pop l|cm e3 e4|sf e3 e4| | |];try exact(afb_sound ie s _ p v Ii A E).
exact(lshc_sound e1 c _(IH e1)p v A E).
Qed.
End LBS.
End LB.
(* ---------- Relations from guards ---------- *)
Lemma cmp_words {F}(s:state 64 F) c a b w:eval s(Cmp c a b)=Some(ValWord w) ->
exists wa wb,eval s a=Some(ValWord wa) /\eval s b=Some(ValWord wb) /\w=(if asm.word_cmp c wa wb then n2w 1 else n2w 0).
Proof.
cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;destruct(eval s b)as[[[wb]| |]|];try discriminate.
intro E;injection E as <-;exists wa,wb;auto.
Qed.
Lemma one_nz:(n2w 1:word 64)<>n2w 0.
Proof. intro Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q. Qed.
Definition grel(pos:bool)(ie:ienv)(R:list lin)(g:exp 64):list lin:=match g with
| Cmp c a b=>match lb ie R a,lb ie R b with
| Some(la,ha),Some(lb0,hb)=>
let lt:=[ladd(lsub la hb)(lconst 1)] in let ge:=[lsub lb0 ha] in
let nz:=match b with Const k=>if w2n k=?0 then [lsub(lconst 1)ha] else [] |_=>[] end in
match c,pos with
| asm.Lower,true | asm.NotLower,false=>lt
| asm.Lower,false | asm.NotLower,true=>ge
| asm.Equal,true | asm.NotEqual,false=>[lsub la hb;lsub lb0 ha]
| asm.Equal,false | asm.NotEqual,true=>nz
| _,_=>[] end
| _,_=>[] end
| _=>[] end.
Lemma grel_sound {F} ie R(s:state 64 F) pos g w:iok ie s ->rok_lin R s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->
rok_lin(grel pos ie R g)s.
Proof.
intros Ii Rk G P L I;destruct g as[ | | | | | | | | | | |c a b| | | |];try destruct I.
cbn[grel]in I;destruct(cmp_words s c a b w G)as(wa & wb & Ea & Eb & ->).
destruct(lb ie R a)as[[la ha]|]eqn:Aa;[|destruct I];destruct(lb ie R b)as[[lb0 hb]|]eqn:Ab;[|destruct I].
destruct(lb_sound ie R s Ii Rk a _ _ Aa Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
destruct(lb_sound ie R s Ii Rk b _ _ Ab Eb)as(xb & Qb & b1 & b2 & Lb & Ub & Bb);injection Qb as <-;cbn[fst snd]in Lb,Ub.
assert(Cp:pos=asm.word_cmp c wa wb).
{ rewrite P;destruct(asm.word_cmp c wa wb).
- destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Q;[apply bool_decide_spec in Q;exfalso;exact(one_nz Q)|reflexivity].
- rewrite(proj2(bool_decide_spec((n2w 0:word 64)=n2w 0))eq_refl);reflexivity. }
clear P G;subst pos.
assert(LT:asm.word_cmp asm.Lower wa wb=true ->exists v,leval s(ladd(lsub la hb)(lconst 1))=Some v /\(v<=0)%Z).
{ intro T;change(word_lo wa wb=true)in T;apply WORD_LO in T;exists(a1-b2+1)%Z;split;[exact(leval_add s _ _ _ _(leval_sub s _ _ _ _ La Ub)(leval_const s 1))|lia]. }
assert(GE:asm.word_cmp asm.Lower wa wb=false ->exists v,leval s(lsub lb0 ha)=Some v /\(v<=0)%Z).
{ intro T;change(word_lo wa wb=false)in T;assert(N:w2n wb<=w2n wa) by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wa wb)Q)in T;discriminate T).
exists(b1-a2)%Z;split;[exact(leval_sub s _ _ _ _ Lb Ua)|lia]. }
assert(EQ:wa=wb ->forall L,In L [lsub la hb;lsub lb0 ha] ->exists v,leval s L=Some v /\(v<=0)%Z).
{ intros Q L0[<-|[<-|[]]];subst wb;[exists(a1-b2)%Z|exists(b1-a2)%Z];(split;[apply leval_sub;assumption|lia]). }
assert(NZ:wa<>wb ->forall L,In L(match b with Const k=>if w2n k=?0 then [lsub(lconst 1)ha] else [] |_=>[] end) ->exists v,leval s L=Some v /\(v<=0)%Z).
{ intros Q L0 I0;destruct b as[k| | | | | | | | | | | | | | |];try destruct I0;destruct(w2n k=?0)eqn:K;[|destruct I0].
destruct I0 as[<-|[]];apply N.eqb_eq in K;cbn[eval]in Eb;injection Eb as ->.
assert(Ne:w2n wa<>0) by(intro Z0;apply Q;apply w2n_11;rewrite Z0,K;reflexivity).
exists(1-a2)%Z;split;[exact(leval_sub s _ _ _ _(leval_const s 1)Ua)|lia]. }
destruct c;cbn[asm.word_cmp]in I|-*.
- destruct(bool_decide(wa=wb))eqn:Q;cbn in I.
+ exact(EQ(proj1(bool_decide_spec _)Q)L I).
+ exact(NZ(fun E=>ltac:(rewrite(proj2(bool_decide_spec _)E)in Q;discriminate Q))L I).
- destruct(word_lo wa wb)eqn:T;cbn in I;destruct I as[<-|[]];[exact(LT T)|exact(GE T)].
- first[destruct I|destruct(word_lt wa wb);destruct I].
- first[destruct I|destruct(bool_decide((wa && wb)%w=n2w 0));destruct I].
- destruct(bool_decide(wa=wb))eqn:Q;cbn in I.
+ exact(EQ(proj1(bool_decide_spec _)Q)L I).
+ exact(NZ(fun E=>ltac:(rewrite(proj2(bool_decide_spec _)E)in Q;discriminate Q))L I).
- destruct(word_lo wa wb)eqn:T;cbn in I;destruct I as[<-|[]];[exact(LT T)|exact(GE T)].
- first[destruct I|destruct(word_lt wa wb);destruct I].
- first[destruct I|destruct(bool_decide((wa && wb)%w=n2w 0));destruct I].
Qed.
(* ---------- Variables of forms, preservation ---------- *)
Definition memv(y:varname)(L:lin):bool:=existsb(fun t=>bool_decide(fst t=y))(snd L).
Lemma memv_scale y k L:memv y(lscale k L)=memv y L.
Proof. unfold memv,lscale;cbn[snd];induction(snd L)as[|[x a]r IH];cbn;[reflexivity|rewrite IH;reflexivity]. Qed.
Lemma memv_add y A B:memv y(ladd A B)=memv y A || memv y B.
Proof. unfold memv,ladd;cbn[snd];apply existsb_app. Qed.
Lemma memv_sub y A B:memv y A=false ->memv y B=false ->memv y(lsub A B)=false.
Proof. intros MA MB;unfold lsub;rewrite memv_add,memv_scale,MA,MB;reflexivity. Qed.
Lemma lterm_agree {F}(s u:state 64 F) ts:(forall k,In k(map fst ts) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->lterm u ts=lterm s ts.
Proof.
induction ts as[|[x a]r IH];intro K;[reflexivity|];cbn[lterm].
rewrite(K x(or_introl eq_refl)),IH by(intros k I;exact(K k(or_intror I)));reflexivity.
Qed.
Lemma leval_agree {F}(s u:state 64 F) L:(forall k,In k(map fst(snd L)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->leval u L=leval s L.
Proof. intro K;unfold leval;rewrite(lterm_agree s u _ K);reflexivity. Qed.
Lemma memv_false y L k:memv y L=false ->In k(map fst(snd L)) ->y<>k.
Proof.
intros M I Q;subst k;apply in_map_iff in I as([x a] & Eq & I);cbn in Eq;subst x.
assert(T:memv y L=true) by(apply existsb_exists;exists(y,a);split;[exact I|apply bool_decide_spec;reflexivity]).
rewrite T in M;discriminate M.
Qed.
Lemma leval_set {F}(s:state 64 F) y v L:memv y L=false ->leval(set_var y v s)L=leval s L.
Proof. intro M;apply leval_agree;intros k I;apply set_var_key;exact(memv_false y L k M I). Qed.
Definition lkeep(pr:varname->bool)(L:lin):bool:=forallb pr(map fst(snd L)).
Lemma leval_keep {F}(s u:state 64 F) pr L:lkeep pr L=true ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->leval u L=leval s L.
Proof. intros P K;apply leval_agree;intros k I;apply K;unfold lkeep in P;rewrite forallb_forall in P;exact(P k I). Qed.
(* ---------- Rooms: (x,L) means p_x+L<=H ---------- *)
Definition rmE:=list(varname*lin).
Definition okRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\(Z.of_N(w2n px)+v<=Z.of_N H)%Z.
Definition rooms_of(env:renv)(rm:rmE)(x:varname):list lin:=
map(fun e=>lconst(Z.of_N(snd e)))(filter(fun e=>bool_decide(fst e=x))env) ++ map snd(filter(fun e=>bool_decide(fst e=x))rm).
Lemma rooms_of_sound {F} H env rm(s:state 64 F) x L px:okH H env s ->okRm H rm s ->In L(rooms_of env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\(Z.of_N(w2n px)+v<=Z.of_N H)%Z.
Proof.
intros O Om I Lx;unfold rooms_of in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- & I);apply filter_In in I as(I & B);
apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite leval_const;split;[reflexivity|];pose proof(O x c px I Lx);lia.
- exact(Om x c px I Lx).
Qed.
Definition pdec(e:exp 64):option(varname*exp 64):=match e with
| Var Local x=>Some(x,Const(n2w 0)) | Op asm.Add[Var Local x;o]=>Some(x,o) |_=>None end.
Lemma pdec_eval {F}(s:state 64 F) e x o d:pdec e=Some(x,o) ->eval s e=Some(ValWord d) ->
exists px ov,FLOOKUP(locals s)x=Some(ValWord px) /\eval s o=Some(ValWord ov) /\d=(px+ov)%w.
Proof.
intros P E;destruct e as[ |vk y| | | | | | | |bop l| | | | | |];cbn in P;try discriminate P.
- destruct vk;[|discriminate P];injection P as <- <-;cbn[eval]in E;exists d,(n2w 0);split;[exact E|split;[reflexivity|]].
rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct bop;try discriminate P;destruct l as[|a[|b[|c rest]]];try discriminate P;
destruct a as[ |vk y| | | | | | | | | | | | | |];try discriminate P;destruct vk;try discriminate P;injection P as <- <-.
destruct(add_inputs s _ _ _ E)as(px & ov & Ex & Eo & Q);injection Q as ->;cbn[eval]in Ex.
exists px,ov;auto.
Qed.
Lemma fit_add(px ov:word 64)(H:N)(lx uo n:Z):H<dimword 64 ->(Z.of_N(w2n px)+lx<=Z.of_N H)%Z ->(Z.of_N(w2n ov)<=uo)%Z ->(uo+n-lx<=0)%Z ->(0<=n)%Z ->
w2n(px+ov)%w=w2n px+w2n ov /\(Z.of_N(w2n(px+ov)%w)+n<=Z.of_N H)%Z.
Proof. intros Hd A B C D;assert(W:w2n px+w2n ov<dimword 64) by lia;rewrite(wadd px ov W);split;[reflexivity|lia]. Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Definition pokR(de:exp 64)(n:Z):bool:=match pdec de with
| Some(x,o)=>match lb ie R o with Some(_,Uo)=>existsb(fun Lx=>ent ie R(ladd(lsub Uo Lx)(lconst n)))(rooms_of env rm x) |None=>false end |None=>false end.
Lemma pokR_sound {F} H(s:state 64 F) de n d:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->rok_lin R s ->pokR de n=true ->(0<=n)%Z ->
eval s de=Some(ValWord d) ->(Z.of_N(w2n d)+n<=Z.of_N H)%Z.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & En).
destruct(pdec_eval s de x o d Pd E)as(px & ov & Lx' & Eo & ->).
destruct(rooms_of_sound H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_add s _ _ _ _(leval_sub s _ _ _ _ Ub Ex)(leval_const s n)))as W.
exact(proj2(fit_add px ov H vx b n Hd Bx(proj2 Bo)ltac:(lia)Np)).
Qed.
(* Rooms of a declared pointer y=x+o: room(x)-hi(o), when hi(o)<=room(x). *)
Definition drm(y:varname)(e:exp 64):rmE:=match pdec e with
| Some(x,o)=>if bool_decide(x=y) then [] else match lb ie R o with
| Some(_,Uo)=>if memv y Uo then [] else flat_map(fun Lx=>if negb(memv y Lx) && ent ie R(lsub Uo Lx) then[(y,lsub Lx Uo)]else[])(rooms_of env rm x)
| None=>[] end
| None=>[] end.
Lemma drm_sound {F} H(s:state 64 F) y e val:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->rok_lin R s ->eval s e=Some val ->
okRm H(drm y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y) by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0 & I0 & I);destruct(negb(memv y L0) && ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as <- <-;apply andb_true_iff in C as(M0 & En);apply negb_true_iff in M0.
rewrite setv_here in Lx;injection Lx as ->.
destruct(pdec_eval s e x0 o px Pd E)as(p0 & ov & Lx0 & Eo & Qd).
destruct(rooms_of_sound H env rm s x0 L0 p0 O Om I0 Lx0)as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_sub s _ _ _ _ Ub Ex))as W.
destruct(fit_add p0 ov H vx b 0 Hd Bx(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists(vx-b)%Z;split;[|rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false) by exact(memv_sub y L0 Uo M0 My).
rewrite(leval_set s y _ _ Ml);exact(leval_sub s _ _ _ _ Ex Ub).
Qed.
End Rooms.
(* ---------- Relations of a declaration y=e ---------- *)
Definition drel(y:varname)(e:exp 64)(ie:ienv)(R:list lin):list lin:=
(match lb ie R e with Some(L,U)=>if memv y L || memv y U then [] else [lsub(lx y)U;lsub L(lx y)] |None=>[] end) ++
(match e with panLang.Shift ast.Lsr a(Const c)=>match lb ie R a with
| Some(La,Ua)=>if(w2n c<?64) && negb(memv y La || memv y Ua) then
let m:=Z.of_N(2^w2n c) in [lsub(lscale m(lx y))Ua;ladd(lsub La(lscale m(lx y)))(lconst(1-m))] else []
| None=>[] end |_=>[] end).
Lemma drel_sound {F} ie R(s:state 64 F) y e val:iok ie s ->rok_lin R s ->eval s e=Some val ->rok_lin(drel y e ie R)(set_var y val s).
Proof.
intros Ii Rk E L I;unfold drel in I;apply in_app_or in I as[I|I].
- destruct(lb ie R e)as[[Lf Uf]|]eqn:Lb;[|destruct I];destruct(memv y Lf || memv y Uf)eqn:M;[destruct I|];apply orb_false_iff in M as(ML & MU).
destruct(lb_sound ie R s Ii Rk e _ _ Lb E)as(w & -> & a & b & La & Ua & Bw);cbn[fst snd]in La,Ua.
pose proof(leval_lx(set_var y(ValWord w)s)y w(setv_here s y _))as Ly.
rewrite<-(leval_set s y(ValWord w)_ ML)in La;rewrite<-(leval_set s y(ValWord w)_ MU)in Ua.
destruct I as[<-|[<-|[]]];[exists(Z.of_N(w2n w)-b)%Z|exists(a-Z.of_N(w2n w))%Z];(split;[apply leval_sub;assumption|lia]).
- destruct e as[ | | | | | | | | | | | |sf a c0| | |];try destruct I;destruct sf;try destruct I;
destruct c0 as[c| | | | | | | | | | | | | | |];try destruct I.
destruct(lb ie R a)as[[La Ua]|]eqn:Lb;[|destruct I];destruct((w2n c<?64) && negb(memv y La || memv y Ua))eqn:C;[|destruct I].
apply andb_true_iff in C as(Lc & M);apply N.ltb_lt in Lc;apply negb_true_iff,orb_false_iff in M as(ML & MU).
destruct(lsr_eval s a c val Lc E)as(wa & Ea & ->).
destruct(lb_sound ie R s Ii Rk a _ _ Lb Ea)as(x & Q & a1 & b1 & La' & Ua' & Bw);injection Q as <-;cbn[fst snd]in La',Ua'.
set(u:=set_var y(ValWord(word_lsr wa(w2n c)))s).
pose proof(leval_lx u y _(setv_here s y _))as Ly;rewrite w2n_lsr in Ly.
rewrite<-(leval_set s y(ValWord(word_lsr wa(w2n c)))_ ML)in La';rewrite<-(leval_set s y(ValWord(word_lsr wa(w2n c)))_ MU)in Ua';fold u in La',Ua'.
assert(P2:2^w2n c<>0) by(apply N.pow_nonzero;discriminate).
pose proof(N.div_mod(w2n wa)(2^w2n c)P2)as D;pose proof(N.mod_lt(w2n wa)(2^w2n c)P2)as Ml.
set(m:=Z.of_N(2^w2n c)) in *;set(qq:=w2n wa/2^w2n c) in *.
destruct I as[<-|[<-|[]]].
+ exists(m*Z.of_N qq-b1)%Z;split;[exact(leval_sub u _ _ _ _(leval_scale u m _ _ Ly)Ua')|unfold m;lia].
+ exists(a1-m*Z.of_N qq+(1-m))%Z;split;[exact(leval_add u _ _ _ _(leval_sub u _ _ _ _ La'(leval_scale u m _ _ Ly))(leval_const u _))|unfold m;lia].
Qed.
(* ---------- Contracts over argument indices: c + sum a_i*arg_i ---------- *)
Definition plin:=(Z*list(nat*Z))%type.
Fixpoint pvt(vs:list(panSem.v 64))(ts:list(nat*Z)):option Z:=match ts with []=>Some 0%Z
|(i,a)::r=>match nth_error vs i,pvt vs r with Some(Val(Word w)),Some t=>Some(a*Z.of_N(w2n w)+t)%Z |_,_=>None end end.
Definition pval(P:plin)(vs:list(panSem.v 64)):option Z:=option_map(Z.add(fst P))(pvt vs(snd P)).
Section PSub.
Variable ie:ienv.
Variable R:list lin.
Variable args:list(exp 64).
Fixpoint psubt(up:bool)(ts:list(nat*Z)):option lin:=match ts with []=>Some(lconst 0)
|(i,a)::r=>match nth_error args i with
| Some e=>match lb ie R e,psubt up r with Some(L,U),Some T=>Some(ladd(lscale a(if Bool.eqb up(0<=?a)%Z then U else L))T) |_,_=>None end
| None=>None end end.
Definition psub(up:bool)(P:plin):option lin:=option_map(ladd(lconst(fst P)))(psubt up(snd P)).
Lemma psubt_sound {F}(s:state 64 F) vs up ts T:iok ie s ->rok_lin R s ->extra.OPT_MMAP(eval s)args=Some vs ->psubt up ts=Some T ->
exists pv t,pvt vs ts=Some pv /\leval s T=Some t /\(if up then pv<=t else t<=pv)%Z.
Proof.
intros Ii Rk Av;revert T;induction ts as[|[i a]r IH];intros T P;cbn[psubt pvt]in *.
- injection P as <-;exists 0%Z,0%Z;rewrite leval_const;split;[reflexivity|split;[reflexivity|destruct up;lia]].
- destruct(nth_error args i)as[e|]eqn:Ni;[|discriminate P];destruct(lb ie R e)as[[L U]|]eqn:Lb;[|discriminate P].
destruct(psubt up r)as[T0|];[|discriminate P];injection P as <-.
destruct(IH T0 eq_refl)as(pv & t & Pv & Et & Bt).
destruct(mmap_nth _ _ _ i e Av Ni)as(v & Nv & Ev).
destruct(lb_sound ie R s Ii Rk e _ _ Lb Ev)as(w & -> & l & u & El & Eu & Bw);cbn[fst snd]in El,Eu.
rewrite Nv,Pv;exists(a*Z.of_N(w2n w)+pv)%Z.
destruct up,(0<=?a)%Z eqn:Sa;cbn[Bool.eqb];
[exists(a*u+t)%Z|exists(a*l+t)%Z|exists(a*l+t)%Z|exists(a*u+t)%Z];
(split;[reflexivity|split;[apply leval_add;[apply leval_scale|];assumption|]]);
[apply Z.leb_le in Sa|apply Z.leb_gt in Sa|apply Z.leb_le in Sa|apply Z.leb_gt in Sa];nia.
Qed.
Lemma psub_sound {F}(s:state 64 F) vs up P T:iok ie s ->rok_lin R s ->extra.OPT_MMAP(eval s)args=Some vs ->psub up P=Some T ->
exists pv t,pval P vs=Some pv /\leval s T=Some t /\(if up then pv<=t else t<=pv)%Z.
Proof.
intros Ii Rk Av P0;unfold psub in P0;destruct(psubt up(snd P))as[T0|]eqn:Ps;[|discriminate P0];injection P0 as <-.
destruct(psubt_sound s vs up _ T0 Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
exists(fst P+pv)%Z,(fst P+t)%Z;unfold pval;rewrite Pv;split;[reflexivity|split;[|destruct up;lia]].
exact(leval_add s _ _ _ _(leval_const s _)Et).
Qed.
End PSub.
Definition prel_holds(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->
exists pv,pval(snd jp)vs=Some pv /\(Z.of_N(w2n p)+pv<=Z.of_N H)%Z.
Definition prr_holds(P:plin)(vs:list(panSem.v 64)):=exists pv,pval P vs=Some pv /\(pv<=0)%Z.
Definition prelok(env:renv)(rm:rmE)(ie:ienv)(R:list lin)(args:list(exp 64))(jp:nat*plin):bool:=match nth_error args(fst jp)with
| Some e=>match pdec e,psub ie R args true(snd jp)with
| Some(x,o),Some U=>match lb ie R o with
| Some(_,Uo)=>existsb(fun Lx=>ent ie R(lsub Uo Lx) && ent ie R(lsub(ladd Uo U)Lx))(rooms_of env rm x) |None=>false end
| _,_=>false end
| None=>false end.
Definition prrok(ie:ienv)(R:list lin)(args:list(exp 64))(P:plin):bool:=match psub ie R args true P with Some U=>ent ie R U |None=>false end.
Lemma prelok_sound {F} H env rm ie R(s:state 64 F) args vs jp:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->rok_lin R s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->prel_holds H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & C);apply andb_true_iff in C as(E1 & E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
destruct(pdec_eval s e x o p Pd Ev)as(px & ov & Lx' & Eo & ->).
destruct(rooms_of_sound H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
destruct(psub_sound ie R args s vs true _ U Ii Rk Av Ps)as(pv & u & Pv & Eu & Bu).
pose proof(ent_sound ie R s _ _ Ii Rk E1(leval_sub s _ _ _ _ Ub Ex))as W1.
pose proof(ent_sound ie R s _ _ Ii Rk E2(leval_sub s _ _ _ _(leval_add s _ _ _ _ Ub Eu)Ex))as W2.
destruct(fit_add px ov H vx b 0 Hd Bx(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists pv;split;[exact Pv|rewrite Ad;lia].
Qed.
Lemma prrok_sound {F} ie R(s:state 64 F) args vs P:iok ie s ->rok_lin R s ->extra.OPT_MMAP(eval s)args=Some vs ->prrok ie R args P=true ->prr_holds P vs.
Proof.
intros Ii Rk Av C;unfold prrok in C;destruct(psub ie R args true P)as[U|]eqn:Ps;[|discriminate C].
destruct(psub_sound ie R args s vs true P U Ii Rk Av Ps)as(pv & u & Pv & Eu & Bu).
pose proof(ent_sound ie R s U u Ii Rk C Eu);exists pv;split;[exact Pv|lia].
Qed.
(* Return relations: (P,b) means P(args)+b*ret<=0. *)
Definition rrel_lins(y:varname)(ie:ienv)(R:list lin)(args:list(exp 64))(rr:list(plin*Z)):list lin:=
flat_map(fun pb=>match psub ie R args false(fst pb)with Some Lp=>if memv y Lp then [] else [ladd Lp(lscale(snd pb)(lx y))] |None=>[] end)rr.
Lemma rrel_sound {F} ie R(s:state 64 F) args vs y rr(u:state 64 F):iok ie s ->rok_lin R s ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall pb,In pb rr ->exists w pv,FLOOKUP(locals u)y=Some(ValWord w) /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z) ->
(forall k,k<>y ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->rok_lin(rrel_lins y ie R args rr)u.
Proof.
intros Ii Rk Av Hr K L I;apply in_flat_map in I as(pb & Ipb & I).
destruct(psub ie R args false(fst pb))as[Lp|]eqn:Ps;[|destruct I];destruct(memv y Lp)eqn:M;[destruct I|];destruct I as[<-|[]].
destruct(psub_sound ie R args s vs false _ Lp Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
destruct(Hr pb Ipb)as(w & pv' & Ly & Pv' & B);rewrite Pv in Pv';injection Pv' as <-.
assert(Et':leval u Lp=Some t) by(rewrite(leval_agree s u Lp(fun k I=>K k(fun Q=>memv_false y Lp k M I(eq_sym Q))));exact Et).
exists(t+snd pb*Z.of_N(w2n w))%Z;split;[exact(leval_add u _ _ _ _ Et'(leval_scale u _ _ _(leval_lx u y w Ly)))|nia].
Qed.
End LinRel.

Module Qz16be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz2ef Qz8a Qz3b1 Qz22 Qz1028 Qz1038.
Local Opaque guest_table guestAst evaluate.
(* ProvCheckA/S with linear rooms and relations (LinRel): rooms (x,L) mean p_x+L<=H, relations L<=0.
   Rooms come from alloc(a) (a's lower bound), declared pointers x+o, and parameter-relative contracts prel
   (c+sum a_i*arg_i over argument indices); relations come from guards, declarations (including >> by constants),
   parameter contracts prr and relational return contracts rrel. Summarized calls export prel/prr for their arguments. *)
Definition lrE:=(rmE*list lin)%type.
Definition okR {F} H(lr:lrE)(s:state 64 F):=okRm H(fst lr)s /\rok_lin(snd lr)s.
Definition ckR(pr:varname->bool)(lr:lrE):lrE:=(filter(fun e=>pr(fst e) && lkeep pr(snd e))(fst lr),filter(lkeep pr)(snd lr)).
Lemma okR_keep {F} H lr pr(s u:state 64 F):okR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okR H(ckR pr lr)u.
Proof.
intros(Om & Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(Px & PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(leval_keep s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I & P);destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(leval_keep s u pr L P K);exact Ev|exact B].
Qed.
Lemma filter_idem {A}(f:A->bool) l:filter f(filter f l)=filter f l.
Proof. induction l as[|a r IH];cbn;[reflexivity|];destruct(f a)eqn:E;cbn;[rewrite E,IH|rewrite IH];reflexivity. Qed.
Lemma ckR_idem pr lr:ckR pr(ckR pr lr)=ckR pr lr.
Proof. unfold ckR;cbn[fst snd];rewrite !filter_idem;reflexivity. Qed.
Lemma okR_same {F} H lr(s u:state 64 F):locals u=locals s ->okR H lr s ->okR H lr u.
Proof.
intros Q(Om & Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(leval_agree s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(leval_agree s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma okR_nil {F} H(s:state 64 F):okR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma rok_app {F} A B(s:state 64 F):rok_lin A s ->rok_lin B s ->rok_lin(A++B)s.
Proof. intros RA RB L I;apply in_app_or in I as[I|I];[exact(RA L I)|exact(RB L I)]. Qed.
Definition gaddR(pos:bool)(ie:ienv)(g:exp 64)(lr:lrE):lrE:=(fst lr,grel pos ie(snd lr)g++snd lr).
Lemma gaddR_ok {F} H ie lr(s:state 64 F) pos g w:iok ie s ->okR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->okR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om & Rk)G P;split;[exact Om|exact(rok_app _ _ s(grel_sound ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Definition decR(y:varname)(e:exp 64)(env:renv)(ie:ienv)(lr:lrE):lrE:=
let b:=ckR(neqv y)lr in(drm env(fst lr)ie(snd lr)y e++fst b,drel y e ie(snd lr)++snd b).
Lemma okRm_app {F} H A B(s:state 64 F):okRm H A s ->okRm H B s ->okRm H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma decR_ok {F} H env ie lr(s:state 64 F) y e val:H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->eval s e=Some val ->
okR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om & Rk)E;pose proof(okR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>set_var_key s y val k(neqv_true y k K)))as(Om' & Rk').
split;[exact(okRm_app H _ _ _(drm_sound env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(rok_app _ _ _(drel_sound ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
(* Interval of a declared value from its linear bounds, when the interval evaluator has none. *)
Definition lbi(ie:ienv)(R:list lin)(e:exp 64):option(N*N):=match lb ie R e with
| Some(L,U)=>match lmin ie L,lmax ie U with Some lo,Some hi=>Some(Z.to_N lo,Z.to_N hi) |_,_=>None end |None=>None end.
Lemma lbi_sound {F} ie R(s:state 64 F) e lo hi v:iok ie s ->rok_lin R s ->lbi ie R e=Some(lo,hi) ->eval s e=Some v ->exists w,v=ValWord w /\lo<=w2n w<=hi.
Proof.
intros Ii Rk B E;unfold lbi in B;destruct(lb ie R e)as[[L U]|]eqn:Lb;[|discriminate B].
destruct(lmin ie L)as[l|]eqn:Ml;[|discriminate B];destruct(lmax ie U)as[h|]eqn:Mh;[|discriminate B];injection B as <- <-.
destruct(lb_sound ie R s Ii Rk e _ _ Lb E)as(w & -> & a & b & La & Ub & Bw);cbn[fst snd]in La,Ub.
destruct(lmin_sound ie s L l Ii Ml)as(a' & La' & Ba);rewrite La in La';injection La' as <-.
destruct(lmax_sound ie s U h Ii Mh)as(b' & Ub' & Bb);rewrite Ub in Ub';injection Ub' as <-.
exists w;split;[reflexivity|lia].
Qed.
Definition iassignR(ie:ienv)(R:list lin)(y:varname)(e:exp 64):ienv:=match xval ie e,aev ie [] e with
| None,None=>match lbi ie R e with Some b=>iset ie y b |None=>iassignA ie y e end |_,_=>iassignA ie y e end.
Lemma iassignR_ok {F}(s:state 64 F) y e val ie R:iok ie s ->rok_lin R s ->eval s e=Some val ->iok(iassignR ie R y e)(set_var y val s).
Proof.
intros Ii Rk E;unfold iassignR.
destruct(xval ie e),(aev ie [] e);try exact(iassignA_ok(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)s y e val ie Ii E).
destruct(lbi ie R e)as[[lo hi]|]eqn:B;[|exact(iassignA_ok(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)s y e val ie Ii E)].
destruct(lbi_sound ie R s e lo hi val Ii Rk B E)as(w & -> & Bw);exact(iok_set y(lo,hi)ie s w Ii Bw).
Qed.
(* After an If whose then-branch exits, the else-guard relations survive (restricted to kept variables). *)
Definition postR(ie:ienv)(p:prog 64)(lr:lrE):lrE:=let K:=fun k=>keeps_local k p in let b:=ckR K lr in match p with
| If g a _=>if exitsS(refT [] g ie)a then(fst b,filter(lkeep K)(grel false ie(snd lr)g)++snd b) else b
| _=>b end.
Lemma postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->okR H lr s ->evaluate(p,s)=(None,t) ->okR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) by(intros k K;exact(keeps_local_sound k(p,s)K None t E(or_introl eq_refl))).
pose proof(okR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT [] e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok [] e ie s w Ii(rok_nil s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om & Rk);destruct Df as(Om' & Rk');split;[exact Om'|].
apply rok_app;[|exact Rk'].
pose proof(grel_sound ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I & Pk);destruct(Gr L I)as(v & Ev & B);exists v;split;[rewrite(leval_keep s t _ L Pk Kp);exact Ev|exact B].
Qed.
Definition ptrans(f:funname)(P:plin):lin:=(fst P,map(fun t=>(pname f(fst t),snd t))(snd P)).
Section ProvR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Definition iargR(ie:ienv)(R:list lin)(args:list(exp 64))(jb:nat*(N*N)):bool:=match nth_error args(fst jb)with
| Some x=>match lbi ie R x with Some(l,h)=>(fst(snd jb)<=?l) &&(h<=?snd(snd jb)) |None=>false end |None=>false end.
Definition altokR(env ix:renv)(ie:ienv)(R:list lin)(args:list(exp 64))(al:list(nat*N)*list(nat*(N*N))):bool:=
forallb(fun jr=>match nth_error args(fst jr)with Some e=>ptr_ok2 stat env(ixi ie++ix)(csub ie e)(snd jr) |None=>false end)(fst al) &&
forallb(iargR ie R args)(snd al).
Definition prelokS(env ix:renv)(ie:ienv)(R:list lin)(args:list(exp 64))(jp:nat*plin):bool:=match nth_error args(fst jp),psub ie R args true(snd jp)with
| Some e,Some U=>match lmax ie U with Some c=>ptr_ok2 stat env(ixi ie++ix)(csub ie e)(Z.to_N c) |None=>false end |_,_=>false end.
Definition cokR(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=
(if isW f then true else inS f && existsb(altokR env ix ie(snd lr)args)(alts f)) &&
forallb(fun jp=>prelok env(fst lr)ie(snd lr)args jp || prelokS env ix ie(snd lr)args jp)(prel f) && forallb(prrok ie(snd lr)args)(prr f).
Definition cbdcR(y f:funname)(args:list(exp 64))(env:renv)(ie:ienv)(lr:lrE):lrE:=
let b:=ckR(neqv y)lr in
let am:=if bool_decide(f=strlit "alloc") then match args with
| [a]=>match lb ie(snd lr)a with Some(La,_)=>if memv y La then [] else [(y,La)] |None=>[] end |_=>[] end else [] in
(am++fst b,rrel_lins y ie(snd lr)args(rrel f)++snd b).
Fixpoint chkR(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkR se env lr ix ie a &&(exitsS ie a ||
chkR se(ck(fun k=>keeps_local k a)env)(postR ie a lr)(ck(fun k=>keeps_local k a)ix)(postS ie a)b)
| If g a b=>match gdec ie g with Some true=>chkR se env(gaddR true ie g lr)ix(refT [] g ie)a |Some false=>chkR se env(gaddR false ie g lr)ix(refFS g ie)b
|None=>chkR se env(gaddR true ie g lr)ix(refT [] g ie)a && chkR se env(gaddR false ie g lr)ix(refFS g ie)b end
| While g b=>match ifix(fun J0=>post [] b(refT [] g J0))8 ie with
| Some J=>chkR se(ck(fun k=>keeps_local k b)env)(gaddR true J g(ckR(fun k=>keeps_local k b)lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT [] g J)b |None=>false end
| Dec y sh e b=>chkR((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b
| DecCall y sh f args b=>cokR env lr ix ie f args && chkR((y,sh)::se)(cbdcA y f args env ie)(cbdcR y f args env ie lr)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd |None=>ikill y ie end)b
| panLang.Call o f args=>cokR env lr ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkR(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>pokA stat env ix ie de(8*n) || pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end
| StoreByte de _=>pokA stat env ix ie de 1 || pokR env(fst lr)ie(snd lr)de 1
| _=>true end.
Definition lr0(f:funname):lrE:=(map(fun jp=>(pname f(fst jp),ptrans f(snd jp)))(prel f),map(ptrans f)(prr f)).
Definition fcheckR(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jp=>Nat.ltb(fst jp)(length ps) && forallb(fun t=>Nat.ltb(fst t)(length ps))(snd(snd jp)))(prel f) &&
forallb(fun P=>forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P))(prr f) &&
forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) && forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&
chkR ps(env0(fun _=>fst al)f)(lr0 f)[] (ie0A al f)bd)(alts f) |None=>false end.
End ProvR.
Section ProvR2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma cokR_of se env lr ix ie q f args:chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true ->calls_here q f args ->cokR isW alts inS stat prel prr env lr ix ie f args=true.
Proof. intros A Here;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[chkR]in A;apply andb_true_iff in A;tauto. Qed.
Lemma prelokS_sound {F} H env ix ie R(s:state 64 F) args vs jp:H<dimword 64 ->okH H env s ->okIx ix s ->iok ie s ->rok_lin R s ->okG H stat s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->prel_holds H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
pose proof(ptr2_sound(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)stat H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O
(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(csub_eval ie s e _ Ii Ev))as B.
destruct(psub_sound ie R args s vs true _ U Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
destruct(lmax_sound ie s U c Ii Mx)as(t' & Et' & Bc);rewrite Et in Et';injection Et' as <-.
exists pv;split;[exact Pv|lia].
Qed.
Lemma cokR_req {F} H env lr ix ie(s:state 64 F) f args vs:H<dimword 64 ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->
cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->prel_holds H jp vs) /\(forall P,In P(prr f) ->prr_holds P vs).
Proof.
intros Hd O(Om & Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C & Cr);apply andb_true_iff in C as(_ & Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+ exact(prelok_sound H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+ exact(prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(prrok_sound ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma chkR_step se env lr ix ie p(s:state 64 F) q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\okH H env' u /\okR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(decI_ok isW(fun _ _=>None)(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postR_ok H ie lr p s u Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postS_sound ie p s u Ii H0).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0))) by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(okR_same H _ s(dec_clock s)eq_refl(gaddR_ok H J _ s true g w(Mono s Ii)(okR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkR];rewrite(ifix_closed _ 7 J Cl),!ck_idem,ckR_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okR_keep H lr _ s u OR);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okR_keep H lr _ s _ OR);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(okR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>neqv_true key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply okRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(lb_sound ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(alloc_dest s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-.
exists l0;split;[rewrite(leval_agree s _ La(fun k I=>Kk k(fun Q=>memv_false key La k M I(eq_sym Q))));exact El|lia].
* apply rok_app;[|exact Rk'].
refine(rrel_sound ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply setv_here|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw) end.
assert(Ii':iok ie(set_locals(locals s)u)) by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(iok_set key(lo,hi)ie _ w Ii' Bw).
* apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end.
Qed.
Theorem chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->okH H env e ->okR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\okH H env' u /\okR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma storeR_site {F} H se env lr ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(ptr2_sound isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(iptr_sound [] stat H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia) D);lia.
Qed.
Lemma byteR_site {F} H se env lr ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros Hd A O(Om & Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(ptr2_sound isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(iptr_sound [] stat H env ie s de 1 dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia) D);lia.
Qed.
Lemma lterm_ptrans {F}(x:state 64 F) f ts vs:(forall i,In i(map fst ts) ->FLOOKUP(locals x)(pname f i)=nth_error vs i) ->
lterm x(map(fun t=>(pname f(fst t),snd t))ts)=pvt vs ts.
Proof.
induction ts as[|[i a]r IH];intro K;[reflexivity|];cbn[map lterm pvt fst snd].
rewrite(K i(or_introl eq_refl)),IH by(intros j I;exact(K j(or_intror I)));reflexivity.
Qed.
Lemma leval_ptrans {F}(x:state 64 F) f P vs:(forall i,In i(map fst(snd P)) ->FLOOKUP(locals x)(pname f i)=nth_error vs i) ->leval x(ptrans f P)=pval P vs.
Proof. intro K;unfold leval,ptrans,pval;cbn[fst snd];rewrite(lterm_ptrans x f _ vs K);reflexivity. Qed.
Lemma entry_okR {F} H(s:state 64 F) f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
(forall jp,In jp(prel f) ->prel_holds H jp vs) ->(forall P,In P(prr f) ->prr_holds P vs) ->
chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true /\okH H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\okR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:okR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
set(x0:=set_locals(FEMPTY |++ ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- & I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc & _);apply andb_true_iff in Fc as(Fp & Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] & Eq & I);injection Eq as <- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj & Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv & Pv & B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(leval_ptrans x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P & <- & I).
destruct(Pq _ I)as(pv & Pv & B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(leval_ptrans x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_ & Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
End ProvR2.
Section GlobalR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv)(lrs:lrE).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->
exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true /\okH H env u /\okR H lr u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs [] [] q u Root Ro Rl(okIx_nil _)(iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs & Av & _).
pose proof(HGall p s(act_reached isW rb start _ _ _ _ A))as Og.
destruct(cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr & Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok & _);apply andb_true_iff in Cok as(Cok & _).
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(ptr2_sound isW(fun _ _=>None)(fun _=>[])inS stat H env _ s _ r a Hd Op Oix Og P(csub_eval ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v & _ & Ev).
destruct(lbi_sound ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w & -> & Bw);exists w;split;[exact Ev|lia]. }
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(entry_okR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab & Ob & Sb & Ib & Rb).
refine(chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ HRall HRRall _ _ _ [] _ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actR_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actR_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
(* Summarized calls: the argument-relative rooms prel and relations prr hold for the evaluated arguments. *)
Theorem actR_wcall b0 e0 q(s:state 64 F) f args vs:act isW rb start b0 e0 q s ->calls_here q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->prel_holds H jp vs) /\(forall P,In P(prr f) ->prr_holds P vs).
Proof.
intros A Here Av;destruct(actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.


End GlobalR.
End Qz16be.

Module Qz16bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz2ef Qz8a Qz3b1 Qz22 Qz1028 Qz1038 Qz8e Qz123 Qz17 Qzfe9.
Local Opaque guest_table guestAst evaluate.
(* ProvCheckR with two loop-relational rules for bn_divmnu-style code:
   - assignments: y:=y-c substitutes y+c for y in rooms and relations (when c<=y), other y:=e re-derive facts like a declaration;
   - countdown loops while(0<+j){j:=j-1;rest} or while(0<+j){rest;j:=j-1} with rest framing j: rooms and relations whose
     other variables are kept and whose coefficient on j is nonnegative stay valid at the loop head. *)
Fixpoint coeft(y:varname)(ts:list(varname*Z)):Z:=match ts with []=>0%Z |(x,a)::r=>if bool_decide(x=y) then(a+coeft y r)%Z else coeft y r end.
Lemma lterm_j {F}(s u:state 64 F) j wj wj' ts v:(forall k,In k(map fst ts) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->lterm s ts=Some v ->
lterm u ts=Some(v+coeft j ts*(Z.of_N(w2n wj')-Z.of_N(w2n wj)))%Z.
Proof.
intros K Ls Lu;revert v;induction ts as[|[x a]r IH];intros v E;cbn[lterm coeft]in *;[injection E as <-;f_equal;lia|].
destruct(lterm s r)as[t|]eqn:Er;[|destruct(FLOOKUP(locals s)x)as[[[?]| |]|];discriminate E].
rewrite(IH(fun k I N=>K k(or_intror I)N)t eq_refl).
destruct(bool_decide(x=j))eqn:Xj.
- apply bool_decide_spec in Xj;subst x;rewrite Ls in E;rewrite Lu;injection E as <-;cbn;f_equal;ring.
- assert(N:x<>j) by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xj;discriminate Xj).
rewrite(K x(or_introl eq_refl)N);destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E;injection E as <-;f_equal;lia.
Qed.
Definition coefv(y:varname)(L:lin):Z:=coeft y(snd L).
Lemma leval_j {F}(s u:state 64 F) j wj wj' L v:(forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->leval s L=Some v ->
leval u L=Some(v+coefv j L*(Z.of_N(w2n wj')-Z.of_N(w2n wj)))%Z.
Proof.
intros K Ls Lu E;unfold leval in *;destruct(lterm s(snd L))as[t|]eqn:T;[|discriminate E];injection E as <-.
rewrite(lterm_j s u j wj wj' _ t K Ls Lu T);cbn;unfold coefv;f_equal;lia.
Qed.
(* y:=y-c *)
Definition subpat(y:varname)(e:exp 64):option(word 64):=match e with Op asm.Sub[Var Local z;Const c]=>if bool_decide(z=y) then Some c else None |_=>None end.
Lemma subpat_sound y e c:subpat y e=Some c ->e=Op asm.Sub[Var Local y;Const c].
Proof.
unfold subpat;intro P;destruct e;try discriminate P.
all:repeat(match type of P with context[match ?zz with _=>_ end]=>lazymatch zz with bool_decide _=>fail |_=>destruct zz;try discriminate P end end).
all:destruct(bool_decide _)eqn:B in P;[|discriminate P];apply bool_decide_spec in B;subst;injection P as <-;reflexivity.
Qed.
Definition shiftL(y:varname)(c:Z)(L:lin):lin:=ladd L(lconst(coefv y L*c)).
Definition asgR(y:varname)(e:exp 64)(env:renv)(ie:ienv)(lr:lrE):lrE:=match subpat y e with
| Some c=>if ent ie(snd lr)(lsub(lconst(Z.of_N(w2n c)))(lx y)) then
(map(fun p=>(fst p,shiftL y(Z.of_N(w2n c))(snd p)))(filter(fun p=>negb(bool_decide(fst p=y)))(fst lr)),map(shiftL y(Z.of_N(w2n c)))(snd lr))
else ckR(neqv y)lr
| None=>decR y e env ie lr end.
Lemma leval_shift {F}(s:state 64 F) y(w c:word 64)(L:lin)(v:Z):FLOOKUP(locals s)y=Some(ValWord w) ->(Z.of_N(w2n c)<=Z.of_N(w2n w))%Z ->
leval s L=Some v ->leval(set_var y(ValWord(w-c)%w)s)(shiftL y(Z.of_N(w2n c))L)=Some v.
Proof.
intros Ly Le E;assert(Wc:w2n(w-c)%w=w2n w-w2n c) by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;lia]).
pose proof(leval_j s(set_var y(ValWord(w-c)%w)s)y w(w-c)%w L v(fun k _ N=>set_var_key s y _ k(fun Q=>N(eq_sym Q)))Ly(setv_here s y _)E)as E'.
unfold shiftL;rewrite(leval_add _ _ _ _ _ E'(leval_const _ _));f_equal;rewrite Wc,N2Z.inj_sub by lia;ring.
Qed.
Lemma asgR_ok {F} H env ie lr(s:state 64 F) y e val:H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->eval s e=Some val ->
okR H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(decR_ok H env ie lr s y e val Hd O Ii OR E)].
pose proof(subpat_sound y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(okR_keep H lr(neqv y)s _ OR(fun k K=>set_var_key s y val k(neqv_true y k K)))].
destruct(sub_inputs s _ _ _ E)as(w & c' & Ew & Ec & ->);cbn[eval]in Ew,Ec;injection Ec as <-.
destruct OR as(Om & Rk).
pose proof(ent_sound ie(snd lr)s _ _ Ii Rk En(leval_sub s _ _ _ _(leval_const s _)(leval_lx s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] & Eq & I);injection Eq as <- <-;apply filter_In in I as(I & Nx);cbn[fst snd]in *.
apply negb_true_iff in Nx;assert(Nxy:x0<>y) by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite set_var_key in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v & Ev & B);exists v;split;[exact(leval_shift s y w c L0 v Ew ltac:(lia) Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0 & <- & I);destruct(Rk L0 I)as(v & Ev & B).
exists v;split;[exact(leval_shift s y w c L0 v Ew ltac:(lia) Ev)|exact B].
Qed.
Definition postL(env:renv)(ie:ienv)(p:prog 64)(lr:lrE):lrE:=match p with Assign Local y e=>asgR y e env ie lr |_=>postR ie p lr end.
Lemma postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->evaluate(p,s)=(None,t) ->okR H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(postR_ok H ie lr _ s t Ii OR E).
destruct v;[|exact(postR_ok H ie lr _ s t Ii OR E)].
destruct(assign_none _ _ _ _ E)as(val & Ev & ->);exact(asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
(* Interval transfer through a local assignment, from linear bounds under the relations. *)
Definition postSL(ie:ienv)(R:list lin)(p:prog 64):ienv:=match p with Assign Local y e=>iassignR ie R y e |_=>postS ie p end.
Lemma postSL_ok {F} ie R p(s t:state 64 F):iok ie s ->rok_lin R s ->evaluate(p,s)=(None,t) ->iok(postSL ie R p)t.
Proof.
intros Ii Rk E;destruct p;try exact(postS_sound ie _ s t Ii E).
destruct v;[|exact(postS_sound ie _ s t Ii E)].
destruct(assign_none _ _ _ _ E)as(val & Ev & ->);exact(iassignR_ok s _ _ val ie R Ii Rk Ev).
Qed.
(* Countdown loops. *)
Definition is_dec1(j:varname)(a:prog 64):bool:=match a with
| Assign Local k(Op asm.Sub[Var Local k';Const o])=>bool_decide(k=j) && bool_decide(k'=j) &&(w2n o=?1) |_=>false end.
Lemma is_dec1_sound j a:is_dec1 j a=true ->a=subtract_one j.
Proof.
unfold is_dec1;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end).
repeat rewrite andb_true_iff in P;destruct P as((P1 & P2) & P3);apply bool_decide_spec in P1,P2;apply N.eqb_eq in P3;subst.
assert(Q:w=n2w 1) by(apply w2n_11;rewrite P3;reflexivity);subst w;reflexivity.
Qed.
Definition gpos(g:exp 64):option varname:=match g with Cmp asm.Lower(Const z)(Var Local j)=>if w2n z=?0 then Some j else None |_=>None end.
Lemma gpos_sound g j:gpos g=Some j ->g=positive_guard j.
Proof.
unfold gpos;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>lazymatch zz with N.eqb _ _=>fail |_=>destruct zz;try discriminate P end end).
match type of P with context[N.eqb(w2n ?z)0]=>destruct(N.eqb(w2n z)0)eqn:Z0;[|discriminate P];injection P as <-;apply N.eqb_eq in Z0;
assert(Q:z=n2w 0) by(apply w2n_11;rewrite Z0;reflexivity);subst z;reflexivity end.
Qed.
Definition cdpat(g:exp 64)(b:prog 64):option varname:=match gpos g,b with
| Some j,Seq a c=>if(is_dec1 j a && framed j c) ||(is_dec1 j c && framed j a) then Some j else None |_,_=>None end.
Lemma cd_step {F} g b j(s u:state 64 F) w r:cdpat g b=Some j ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(b,dec_clock s)=(r,u) ->
(r=None \/r=Some panSem.Continue) ->exists wj wj',FLOOKUP(locals s)j=Some(ValWord wj) /\FLOOKUP(locals u)j=Some(ValWord wj') /\w2n wj'<=w2n wj.
Proof.
intros P G Nz Ev Nr;unfold cdpat in P;destruct(gpos g)as[j0|]eqn:Gp;[|discriminate P].
assert(Hb:exists a c,b=Seq a c) by(destruct b;try discriminate P;eauto);destruct Hb as(a & c & ->).
destruct((is_dec1 j0 a && framed j0 c) ||(is_dec1 j0 c && framed j0 a))eqn:B;[|discriminate P];injection P as <-.
pose proof(gpos_sound g j0 Gp)as ->.
destruct(positive_guard_taken j0 s w G Nz)as(wj & Lj & Pos).
assert(Res:resumes r) by(destruct Nr as[-> | ->];exact Logic.I).
exists wj;apply orb_true_iff in B as[B|B];apply andb_true_iff in B as(D & Fr);pose proof(is_dec1_sound j0 _ D)as ->.
- pose proof(decrement_then_frame j0 c(dec_clock s)u wj r Lj Fr Ev Res)as Hw;unfold has_word in Hw.
exists(wj-n2w 1)%w;split;[exact Lj|split;[exact Hw|]];rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n wj);lia].
- destruct(seq_cases _ _ _ _ _ Ev)as[(r' & -> & Ea)|(m & Ea & Eb)].
+ exists wj;split;[exact Lj|split;[|lia]];rewrite(framed_sound j0 a Fr _ _ _ Ea Res);exact Lj.
+ pose proof(framed_sound j0 a Fr _ _ _ Ea Logic.I)as Km.
unfold subtract_one in Eb;destruct r as[r0|].
* exfalso;destruct Nr as[Q|Q];[discriminate Q|injection Q as ->].
rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval m _);[destruct(is_valid_value _ _ _ _)|];discriminate Eb.
* destruct(assign_none _ _ _ _ Eb)as(val & Ev2 & ->).
cbn[eval extra.OPT_MMAP]in Ev2;rewrite Km in Ev2;change(FLOOKUP(locals(dec_clock s))j0)with(FLOOKUP(locals s)j0)in Ev2;rewrite Lj in Ev2;cbn in Ev2;injection Ev2 as <-.
exists(wj-n2w 1)%w;split;[exact Lj|split;[apply setv_here|]];rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n wj);lia].
Qed.
Definition cdkeep(j:varname)(b:prog 64)(lr:lrE):lrE:=
let K:=fun k=>keeps_local k b in let KJ:=fun k=>K k || bool_decide(k=j) in
(filter(fun e=>K(fst e) && lkeep KJ(snd e) &&(0<=?coefv j(snd e))%Z)(fst lr),filter(fun L=>lkeep KJ L &&(0<=?coefv j L)%Z)(snd lr)).
Lemma cdkeep_idem j b lr:cdkeep j b(cdkeep j b lr)=cdkeep j b lr.
Proof. unfold cdkeep;cbn[fst snd];rewrite !filter_idem;reflexivity. Qed.
Lemma cdkeep_ok {F} H j b lr(s u:state 64 F) wj wj':okR H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->okR H(cdkeep j b lr)u.
Proof.
intros(Om & Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b || bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->
exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P];
[exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(leval_j s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & P);repeat rewrite andb_true_iff in P;destruct P as((Px & PL) & Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(PL & Pc).
destruct(Rk L I)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|lia].
Qed.
Definition lkeepW(g:exp 64)(b:prog 64)(lr:lrE):lrE:=match cdpat g b with Some j=>cdkeep j b lr |None=>ckR(fun k=>keeps_local k b)lr end.
Lemma lkeepW_idem g b lr:lkeepW g b(lkeepW g b lr)=lkeepW g b lr.
Proof. unfold lkeepW;destruct(cdpat g b);[apply cdkeep_idem|apply ckR_idem]. Qed.
Lemma lkeepW_same {F} H g b lr(s:state 64 F):okR H lr s ->okR H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(okR_keep H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(cdkeep_ok H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
Qed.
Section ProvL.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Fixpoint chkL(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkL se env lr ix ie a &&(exitsS ie a ||
chkL se(ck(fun k=>keeps_local k a)env)(postL env ie a lr)(ck(fun k=>keeps_local k a)ix)(postSL ie(snd lr)a)b)
| If g a b=>match gdec ie g with Some true=>chkL se env(gaddR true ie g lr)ix(refT [] g ie)a |Some false=>chkL se env(gaddR false ie g lr)ix(refFS g ie)b
|None=>chkL se env(gaddR true ie g lr)ix(refT [] g ie)a && chkL se env(gaddR false ie g lr)ix(refFS g ie)b end
| While g b=>match ifix(fun J0=>post [] b(refT [] g J0))8 ie with
| Some J=>chkL se(ck(fun k=>keeps_local k b)env)(gaddR true J g(lkeepW g b lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT [] g J)b |None=>false end
| Dec y sh e b=>chkL((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b
| DecCall y sh f args b=>cokR isW alts inS stat prel prr env lr ix ie f args && chkL((y,sh)::se)(cbdcA y f args env ie)(cbdcR rrel y f args env ie lr)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd |None=>ikill y ie end)b
| panLang.Call o f args=>cokR isW alts inS stat prel prr env lr ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkL(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsz se dv with Some n=>pokA stat env ix ie de(8*n) || pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end
| StoreByte de _=>pokA stat env ix ie de 1 || pokR env(fst lr)ie(snd lr)de 1
| _=>true end.
End ProvL.
Section ProvL2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
scratchStart<=H /\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma chkL_step se env lr ix ie p(s:state 64 F) q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\okH H env' u /\okR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(decI_ok isW(fun _ _=>None)(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postL_ok H env ie lr p s u Hd O Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0))) by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(okR_same H _ s(dec_clock s)eq_refl(gaddR_ok H J _ s true g w(Mono s Ii)(lkeepW_same H g p lr s OR)H0 Pw)).
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkL];rewrite(ifix_closed _ 7 J Cl),!ck_idem,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp;
[destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj & wj' & Lj & Lj' & Le);
exact(cdkeep_ok H j p lr s u wj wj' OR(fun k K=>keeps_local_sound k(p,dec_clock s)K r u Ev NE)Lj Lj' Le)
|apply(okR_keep H lr _ s u OR);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)]
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okR_keep H lr _ s _ OR);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(okR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>neqv_true key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply okRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(lb_sound ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(alloc_dest s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd) end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-.
exists l0;split;[rewrite(leval_agree s _ La(fun k I=>Kk k(fun Q=>memv_false key La k M I(eq_sym Q))));exact El|lia].
* apply rok_app;[|exact Rk'].
refine(rrel_sound ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply setv_here|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw) end.
assert(Ii':iok ie(set_locals(locals s)u)) by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(iok_set key(lo,hi)ie _ w Ii' Bw).
* apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end.
Qed.
Theorem chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->okH H env e ->okR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\okH H env' u /\okR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma storeL_site {F} H se env lr ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsz_sound se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(ptr2_sound isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(iptr_sound [] stat H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia) D);lia.
Qed.
End ProvL2.
End Qz16bf.

Module Qz16c0.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz125c Qz1257 Qz256 Qz1d0 Qza0 Qz255 Qz1029 Qzfe8 SiteEm Qzf Qzd.

Open Scope N_scope.

Definition bn_division_body:=function_body guestFn_bn_divmnu.

Local Example bn_division_sites_checked:
(forallb(fun f=>memb f dvC)(callees bn_division_body)=true) /\
(forallb(fun p=>match p with StoreByte _ _=>false |_=>true end)(subs bn_division_body)=true) /\
checked_writes bn_division_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Definition bn_division_store_bounds {F}(en:state 64 F)(H:N):Prop:=
forall de dv s dst v,
lreach bn_division_body en (panLang.Store de dv) s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.

Theorem bn_division_keeps_separated_cell {F}(en t:state 64 F)a r:
code en=guest_table ->bn_division_store_bounds en(w2n a) ->
evaluate(bn_division_body,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Bound Run.
destruct bn_division_sites_checked as(Root & NoBytes & Checked).
destruct dvC_ok as(_ & Closed & Stores).
assert(Scope:forall p(s:state 64 F),reached bn_division_body en p s ->
lreach bn_division_body en p s \/exists g,In g dvC /\In p(subs(bodyof g))).
{ intros p s R;exact(reached_closure bn_division_body en dvC Code
(fun f I=>memb_in f dvC(proj1(forallb_forall _ _)Root f I))
(fun g f Ig I=>memb_in f dvC(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:table_writes_separate bn_division_body en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ apply misses_below;exact(Bound _ _ _ _ _ L D V).
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(run_memory_cell bn_division_body en a Code Layout(bn_division_body,en)
(reached_root _ _)Checked r t Run).
Qed.
End Qz16c0.

Module Qz16c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz2ef Qz8a Qz3b1 Qz22 Qz1028 Qz1038 Qz8e Qz123 Qz17 Qzfe9.
Import Qz16bf Qz125c Qz16c0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
(* bn_divmnu(q,r,u,m,v,n,un,vn): every lexical word store is below H, from the summarized contract
   q+8m, r+8n, un+8m+8, vn+8n <= H, n<=m, 1<=n, m<=4096 (closed7_divmnu), by ProvCheckL with countdown invariants. *)
Definition dvL(f:funname):list(nat*plin):=[].
Definition dvP(f:funname):list plin:=[].
Definition dvRR(f:funname):list(plin*Z):=[].
Definition dvA(f:funname):list(list(nat*N)*list(nat*(N*N))):=[].
Definition dvRets(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=None.
Definition vq:=strlit "q". Definition vr:=strlit "r". Definition vm:=strlit "m". Definition vn':=strlit "n".
Definition vun:=strlit "un". Definition vvn:=strlit "vn".
Definition dv_lr:lrE:=([(vq,(0%Z,[(vm,8%Z)]));(vr,(0%Z,[(vn',8%Z)]));(vun,(8%Z,[(vm,8%Z)]));(vvn,(0%Z,[(vn',8%Z)]))],
[(0%Z,[(vn',1%Z);(vm,(-1)%Z)]);(1%Z,[(vn',(-1)%Z)])]).
Definition dv_ie:ienv:=[(vm,(0,4096));(vn',(1,4096))].
Definition dv_chk:=chkL(fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR [] [] dv_lr [] dv_ie bn_division_body.
Definition dv_noalloc(p:prog 64):bool:=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "alloc")) |_=>true end.
Definition dv_nooff(p:prog 64):bool:=match p with panLang.Store de _=>match ev_offset de with None=>true |Some _=>false end |_=>true end.
Example dv_ok:dv_chk=true /\forallb dv_noalloc(subs bn_division_body)=true /\forallb dv_nooff(subs bn_division_body)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* bn_divmnu's lexical word stores all lie below H under the summarized contract on its entry locals. *)
End Qz16c1.

Module Qz16c2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qz16bf Qz16c1 LinRel Qz16be.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3 Qze74.
Import Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0.
Import Qz4c7 Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef.
Import Qz160 Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b.
Import Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb.
Import Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468.
Import Qz46c Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6.
Import Qzefa Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9.
Import Qz1028 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0.
Import Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99.
Import Qz2c1 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz1257 Qz1258 Qz125a Qz16b9.
Import Qz16ba Qz16bb LinDom Qz8a Qz3b1 Qz22 Qz8e Qz123 Qz17 Qzfe9 Qz125c Qz16c0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Lower bounds for lexical stores: chkLlo is chkL with word and byte stores accepted only by the
   room check pokR. A pokR store x+o has w2n(x+o)=w2n x+w2n o (no wrap), so it lies at or above
   its base pointer x. *)
Section ProvLlo.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Fixpoint chkLlo(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkLlo se env lr ix ie a &&(exitsS ie a ||
chkLlo se(ck(fun k=>keeps_local k a)env)(postL env ie a lr)(ck(fun k=>keeps_local k a)ix)(postSL ie(snd lr)a)b)
| If g a b=>match gdec ie g with Some true=>chkLlo se env(gaddR true ie g lr)ix(refT [] g ie)a |Some false=>chkLlo se env(gaddR false ie g lr)ix(refFS g ie)b
|None=>chkLlo se env(gaddR true ie g lr)ix(refT [] g ie)a && chkLlo se env(gaddR false ie g lr)ix(refFS g ie)b end
| While g b=>match ifix(fun J0=>post [] b(refT [] g J0))8 ie with
| Some J=>chkLlo se(ck(fun k=>keeps_local k b)env)(gaddR true J g(lkeepW g b lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT [] g J)b |None=>false end
| Dec y sh e b=>chkLlo((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b
| DecCall y sh f args b=>cokR isW alts inS stat prel prr env lr ix ie f args && chkLlo((y,sh)::se)(cbdcA y f args env ie)(cbdcR rrel y f args env ie lr)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd |None=>ikill y ie end)b
| panLang.Call o f args=>cokR isW alts inS stat prel prr env lr ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkLlo(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsz se dv with Some n=>pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end
| StoreByte de _=>pokR env(fst lr)ie(snd lr)de 1
| _=>true end.
End ProvLlo.
Section ProvL2lo.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
scratchStart<=H /\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.




End ActL.
End ProvL2lo.









(* bn_divmnu's stores lie at or above one of its entry arrays q, r, un, vn (and below H). *)
End Qz16c2.

Module Qz16c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz5d5 Qz9b Qz16c2 Qz16c1.
Import Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom Qz3b1.
Import Qz123 Qz16c0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Lower provenance of the bn_divmnu arrays: lbk K tracks locals known to hold an alloc result
   (bound by DecCall y=alloc(e), y<>out, e arithmetic) and requires them at the array positions of
   bn_mod and bn_divmnu calls. Every alloc result is the heap pointer at the call, which is above
   the floor (wrapper_observed_heap_floor with the alloc-call observer). *)




Definition kmem(K:list varname)(x:varname):bool:=existsb(fun k=>bool_decide(k=x))K.
Definition krm(y:varname)(K:list varname):=List.filter(fun k=>negb(bool_decide(k=y)))K.
Definition kkeep(p:prog 64)(K:list varname):=List.filter(fun k=>keeps_local k p)K.
Definition wexp(e:exp 64):bool:=match e with Op _ _|Panop _ _|panLang.Const _=>true |_=>false end.
Definition lreq(f:funname):list nat:=if bool_decide(f=strlit "bn_mod") then[4;5;6;7]%nat else if bool_decide(f=strlit "bn_divmnu") then[0;1;6;7]%nat else [].
Definition argsK(K:list varname)(args:list(exp 64))(ix:list nat):bool:=
forallb(fun i=>match nth_error args i with Some(Var Local x)=>kmem K x |_=>false end)ix.
Definition alloc_ok(y:varname)(args:list(exp 64)):bool:=negb(bool_decide(y=strlit "out")) && match args with[e]=>wexp e |_=>false end.
Fixpoint lbk(K:list varname)(p:prog 64):bool:=match p with
| Seq a b=>lbk K a && lbk(kkeep a K)b
| If _ a b=>lbk K a && lbk K b
| While _ b=>lbk(kkeep b K)b
| Dec y _ _ b=>lbk(krm y K)b
| DecCall y _ f args b=>argsK K args(lreq f) &&
(if bool_decide(f=strlit "alloc") then alloc_ok y args && lbk(y::krm y K)b else lbk(krm y K)b)
| panLang.Call o f args=>argsK K args(lreq f) && match o with Some(_,Some(_,(key,h)))=>lbk(krm key K)h |_=>true end
| _=>true end.








Lemma alloc_lookup:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.




Section LBK.
Context {F:Type}(low:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->alloc_ok y args=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp.




End LBK.


Lemma mmap_nth {F}(s:state 64 F) l vs i a:extra.OPT_MMAP(eval s)l=Some vs ->nth_error l i=Some a ->exists b,eval s a=Some b /\nth_error vs i=Some b.
Proof.
revert vs i;induction l as[|x l IH];intros vs i M N;[destruct i;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(eval s x)as[bx|]eqn:Ex;[|discriminate M].
destruct(extra.OPT_MMAP(eval s)l)as[vl|]eqn:Ml;[|discriminate M];injection M as <-.
destruct i as[|i];cbn in N|-*;[injection N as <-;exists bx;auto|exact(IH vl i eq_refl N)].
Qed.


















Lemma enter_child {F}(p:prog 64)(s:state 64 F) f args body ls rt:calls_here p f args ->Qz1d0.entry_call s f args body ls rt ->
child_run p s body(set_locals ls(dec_clock s)).
Proof. intros H En;destruct p;cbn[calls_here]in H;try contradiction;destruct H as[-> ->];first[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
(* The bn_divmnu arrays q, r, un, vn of the chain message_wrapper -> modexp -> bn_mod -> bn_divmnu
   are at least the wrapper entry heap pointer + 96. *)
End Qz16c3.

Module Qz16c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* The bn_divmnu class of the first-beacon slab: a store in a bn_divmnu activation reached
   through message_wrapper -> modexp -> bn_mod lies at or above one of its arrays (bn_division_lower),
   and those arrays are heap allocations above the wrapper entry heap pointer (bn_chain_entry),
   which is at or above floor. The one premise is bn_ready: the summarized bn_divmnu contract
   (closed7_divmnu) at each such entry. *)
Definition bn_contract {F}(e3:state 64 F):=exists H q r m n un vn,H<dimword 64 /\
FLOOKUP(locals e3)vq=Some(ValWord q) /\FLOOKUP(locals e3)vr=Some(ValWord r) /\FLOOKUP(locals e3)vm=Some(ValWord m) /\
FLOOKUP(locals e3)vn'=Some(ValWord n) /\FLOOKUP(locals e3)vun=Some(ValWord un) /\FLOOKUP(locals e3)vvn=Some(ValWord vn) /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
w2n q+8*w2n m<=H /\w2n r+8*w2n n<=H /\w2n un+8*w2n m+8<=H /\w2n vn+8*w2n n<=H.
End Qz16c4.

Module Qz16c5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz13c0.
(* Third batch: pre_sha256, pre_kzg_point_evaluation and pre_ripemd160, with sha256 and ripemd160 added to the summarized
   set (sha256_finish is only called from sha256). Their call-site destination requirements (out+32, out+20) are checked
   here; the call effects are discharged separately (sha256: ShaEffect via the lead's sha256_frame; ripemd160: residual):
     sha256    writes within out[0,32), sha_st[0,64), sha_pad[0,128)
     ripemd160 writes within out[0,20), rmd_h[0,40), rmd_x[0,128), rmd_pad[0,128)
   Startup span beyond statT: global sha_st, 64 bytes, installed by sha256_init (sha_pad 128 is already in statT). *)
Definition hashW:=map strlit["sha256";"ripemd160"].
Definition isW3 f:=isW1 f || memb f hashW.
Definition wreq3(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "sha256") then match args with [_;_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "ripemd160") then match args with [_;_;d]=>Some[(d,20)] |_=>None end
else wreq1 f args.
Fixpoint reach3(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with []=>seen
| f::rest=>if memb f seen then reach3 n seen rest else if isW3 f then reach3 n seen rest else reach3 n(f::seen)(callees(bodyof f)++rest) end end.
Definition rootS3 r:=filter(fun f=>negb(isW3 f))(reach3 5000 [] [r]).
(* Untrusted inference, as in PrecompileBatch, for the extended summarized set. *)
Section Inf3.
Variable sp:funname->list(nat*N).
Definition callreq3 al ix f args:=if isW3 f then match wreq3 f args with Some rs=>flat_map(fun r=>onei al ix(fst r)(snd r))rs |None=>[] end
else flat_map(fun jr=>match nth_error args(fst jr)with Some e=>onei al ix e(snd jr) |None=>[] end)(sp f).
Fixpoint ireq3 al ix(se:senv)(p:prog 64):list(varname*N):=match p with
| Seq a b|If _ a b=>ireq3 al ix se a++ireq3 al ix se b
| While g b=>ireq3 al(ixadd g ix)se b
| Dec y sh e b=>ireq3((y,resolve al e)::al)ix((y,sh)::se)b
| DecCall y sh f args b=>callreq3 al ix f args++ireq3((y,None)::al)ix((y,sh)::se)b
| panLang.Call o f args=>callreq3 al ix f args++match o with Some(_,Some(_,(key,h)))=>ireq3((key,None)::al)ix se h |_=>[] end
| panLang.Store de dv=>match ev_offset de with Some _=>[] |None=>match vsize se dv with Some n=>onei al ix de(8*n) |None=>[] end end
| StoreByte de _=>onei al ix de 1
| _=>[] end.
End Inf3.
Definition spec_of3(sp:funname->list(nat*N))(f:funname):list(nat*N):=
let ps:=params f in let rs:=ireq3 sp(map(fun p=>(fst p,Some(fst p,0)))ps)[] ps(bodyof f) in
filter(fun jr=>negb(N.eqb(snd jr)0))(map(fun jp=>(fst jp,maxreq rs(fst(snd jp))))(idx ps 0)).
Fixpoint iter3(n:nat)(fs:list funname)(t:list(funname*list(nat*N))):list(funname*list(nat*N)):=match n with O=>t |S n=>iter3 n fs(map(fun f=>(f,spec_of3(tlook t)f))fs) end.
Definition closed3:=map strlit["pre_sha256";"pre_kzg_point_evaluation";"pre_ripemd160"].
Definition allS3:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootS3 r))closed3 [].
Definition T3:=iter3 30 allS3 [].
Definition spT3:=tlook T3.
Definition rootok3(r:funname):bool:=
let calleesHere:=rootS3 r in
chk isW3 wreq3 spT3(fun g=>memb g calleesHere)statT [] [] [] (bodyof r) &&
forallb(fcheck isW3 wreq3 spT3(fun g=>memb g calleesHere)statT) calleesHere && root_keeps(bodyof r).
Example closed3_ok:forallb rootok3 closed3=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed3.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
(* Startup obligation: every static of statT holds an address with its room below H. *)
Hypothesis Start:okG H statT start.
Lemma c3_root:rootok3 r=true.
Proof. pose proof closed3_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma c3_fall f:memb f(rootS3 r)=true ->fcheck isW3 wreq3 spT3(fun g=>memb g(rootS3 r))statT f=true.
Proof. intro M;pose proof c3_root as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A as(_ & A);rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma c3_chk:chk isW3 wreq3 spT3(fun g=>memb g(rootS3 r))statT [] [] [] (bodyof r)=true.
Proof. pose proof c3_root as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A;tauto. Qed.
Lemma c3_keeps:root_keeps(bodyof r)=true.
Proof. pose proof c3_root as A;apply andb_true_iff in A;tauto. Qed.
Lemma c3_HG q(u:state 64 F):reached(bodyof r)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof r)start C c3_keeps Start q u). Qed.
Lemma okH3:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok3:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed3_byte b0 e0 de dv(s:state 64 F) dst:act isW3(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(act_byte isW3 wreq3 spT3 _ statT H(bodyof r)start [] [] C Hd HS HAall c3_chk c3_HG okH3 sok3 c3_fall b0 e0 de dv s dst). Qed.
Theorem closed3_wcall b0 e0 q(s:state 64 F) f args:act isW3(bodyof r)start b0 e0 q s ->calls_here q f args ->isW3 f=true ->
exists rs,wreq3 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(act_wcall isW3 wreq3 spT3 _ statT H(bodyof r)start [] [] C Hd HS HAall c3_chk c3_HG okH3 sok3 c3_fall b0 e0 q s f args). Qed.


End Closed3.
End Qz16c5.

Module Qz16c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz16c5 Qz125a Qz16b9 Qz16ba Qz16bb Qz3d4 Qzcc5.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Sixth batch, first checkpoint: pre_modexp's root with symbolic rooms (ProvCheckS).
   - bp/ep/mp/out = alloc(len+8) after the len<=1024 guards give symbolic rooms len+8, which cover the root's
     buffer_read(...,len,buf) calls and the modexp(...,mlen,out) requirement;
   - hlen=min(32,elen) gets the interval [0,32] from the return contract of min (min_ret_sound), covering
     buffer_read(...,hlen,hdr) into the 96-byte static pre_hdr_buf;
   - modexp is summarized (requirement out+mlen); its footprint is the next checkpoint. *)
Definition isWM f:=isW3 f || bool_decide(f=strlit "modexp").


Definition retsM(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=if bool_decide(f=strlit "min") then match args with
| [x;y]=>match aev ie [] x,aev ie [] y with Some(lx,hx),Some(ly,hy)=>Some(N.min lx ly,N.min hx hy) |_,_=>None end |_=>None end else None.
Fixpoint reachM(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with []=>seen
| f::rest=>if memb f seen then reachM n seen rest else if isWM f then reachM n seen rest else reachM n(f::seen)(callees(bodyof f)++rest) end end.
Definition mR:=strlit "pre_modexp".
Definition mS:=filter(fun f=>negb(isWM f))(reachM 5000 [] [mR]).
Definition mT:=iter3 30 mS [].
Definition malts(f:funname):list(list(nat*N)*list(nat*(N*N))):=[(tlook mT f,[])].


Strategy opaque [mS mT malts].
Example min_decl:FLOOKUP guest_table(strlit "min")=Some([(strlit "a",One);(strlit "b",One)],
(Seq(If(Cmp asm.Lower(Var Local(strlit "a"))(Var Local(strlit "b")))(panLang.Return(Var Local(strlit "a")))panLang.Skip)(panLang.Return(Var Local(strlit "b"))),One)).
Proof. vm_compute;reflexivity. Qed.
(* Return contract of min: the result is one of the arguments, at most both. *)
Lemma min_ret_sound {F}(s:state 64 F) f args body ls rt val u ie lo hi:code s=guest_table ->iok ie s ->retsM f args ie=Some(lo,hi) ->
Qz1d0.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Proof.
intros C Ii R En Ev;unfold retsM in R;destruct(bool_decide(f=strlit "min"))eqn:Fm;[|discriminate R];apply bool_decide_spec in Fm;subst f.
destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(aev ie [] x)as[[lx hx]|]eqn:Ax;[|discriminate R];destruct(aev ie [] y)as[[ly hy]|]eqn:Ay;[|discriminate R];injection R as <- <-.
destruct En as(vs & Args & L & Cl);cbn[extra.OPT_MMAP]in Args.
destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Args];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Args];injection Args as <-.
destruct(aev_sound ie [] s Ii(rok_nil s)x lx hx vx Ax Ex)as(wx & -> & Bx).
destruct(aev_sound ie [] s Ii(rok_nil s)y ly hy vy Ay Ey)as(wy & -> & By).
rewrite C in L;destruct(point_dispatch _ _ _ _ min_decl _ _ _ _ L)as(-> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(La:FLOOKUP(locals en)(strlit "a")=Some(ValWord wx)) by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lb:FLOOKUP(locals en)(strlit "b")=Some(ValWord wy)) by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev;rewrite ?fix_clock_evaluate in Ev.
destruct(evaluate(If(Cmp asm.Lower(Var Local(strlit "a"))(Var Local(strlit "b")))(panLang.Return(Var Local(strlit "a")))panLang.Skip,en))as[[r|]m]eqn:Ei.
- injection Ev as -> _.
rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wx wy)eqn:Lo;cbn in Ei.
+ destruct(encoding_return en m(Var Local(strlit "a"))wx val La Ei)as(-> & _).
apply WORD_LO in Lo;exists wx;split;[reflexivity|lia].
+ rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;discriminate Ei.
- rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wx wy)eqn:Lo;cbn in Ei.
+ exfalso;rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La in Ei;destruct(_<=?_)in Ei;discriminate Ei.
+ rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;injection Ei as <-.
destruct(encoding_return en u(Var Local(strlit "b"))wy val Lb Ev)as(-> & _).
assert(N:w2n wy<=w2n wx) by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wx wy)Q)in Lo;discriminate Lo).
exists wy;split;[reflexivity|lia].
Qed.
Section Closed6.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
















End Closed6.
End Qz16c6.

Module Qz16c7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz255 Qz8ee Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029 Qz125c Qz327 Qz1252.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* One unfolding of a While loop. *)
Lemma while_step {F} g b(s t:state 64 F) r:evaluate(While g b,s)=(r,t) ->
(exists w,eval s g=Some(ValWord w) /\w=n2w 0 /\r=None /\t=s) \/
(exists w,eval s g=Some(ValWord w) /\w<>n2w 0 /\clock s<>0 /\exists r1 u1,evaluate(b,dec_clock s)=(r1,u1) /\
(((r1=None \/r1=Some Continue) /\evaluate(While g b,u1)=(r,t)) \/(r1=Some Break /\r=None /\t=u1) \/
(r1<>None /\r1<>Some Continue /\r1<>Some Break /\r=r1 /\t=u1))) \/
(r<>None /\forall v,r<>Some(Return v)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try(right;right;injection E as <- <-;split;[discriminate|intros v D;discriminate D]).
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
2:{ left;apply negb_false_iff,bool_decide_spec in Z;injection E as <- <-;exists w;auto. }
apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
destruct(clock s=?0)eqn:C;[right;right;injection E as <- <-;split;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in C].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(b,dec_clock s))as[r1 u1]eqn:B.
right;left;exists w;split;[reflexivity|split;[exact Nz|split;[exact C|exists r1,u1;split;[reflexivity|]]]].
destruct r1 as[[| | | |v|tag exn|ev']|];
try(right;right;injection E as <- <-;repeat split;discriminate);
[right;left;injection E as <- <-;auto|left;split;[right;reflexivity|exact E]|left;split;[left;reflexivity|exact E]].
Qed.
Definition dl_addr:exp 64:=Op asm.Add[Var Local(strlit "p");Panop Mul[Op asm.Sub[Var Local(strlit "n");Const(n2w 1)];Const(n2w 8)]].
Definition dl_g:exp 64:=Cmp asm.Lower(Const(n2w 0))(Var Local(strlit "n")).
Definition dl_B:prog 64:=Seq(If(Cmp asm.NotEqual(panLang.Load One dl_addr)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))panLang.Skip)
(Assign Local(strlit "n")(Op asm.Sub[Var Local(strlit "n");Const(n2w 1)])).
Example dl_shape:function_body guestFn_digits_len=Seq(While dl_g dl_B)(panLang.Return(Const(n2w 0))).
Proof. reflexivity. Qed.
Lemma return_var {F}(x y:state 64 F) k v r:FLOOKUP(locals x)k=Some v ->evaluate(panLang.Return(Var Local k),x)=(r,y) ->r=Some(Return v) \/r=Some Error.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite L in E.
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);injection E as <- _;auto.
Qed.
Lemma if_cases {F} g a b(x y:state 64 F) r:evaluate(If g a b,x)=(r,y) ->
(exists w,eval x g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then a else b),x)=(r,y)) \/(r=Some Error /\y=x).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x g)as[[[w]| |]|]eqn:G;try(right;injection E as <- <-;auto;fail);left;exists w;split;[reflexivity|destruct(negb _);exact E].
Qed.
Lemma cmp_eq {F}(x:state 64 F) c a b:eval x(Cmp c a b)=match eval x a,eval x b with
| Some(Val(Word wa)),Some(Val(Word wb))=>Some(ValWord(if asm.word_cmp c wa wb then n2w 1 else n2w 0)) |_,_=>None end.
Proof. reflexivity. Qed.
Lemma skip_eval {F}(x y:state 64 F) r:evaluate(panLang.Skip,x)=(r,y) ->r=None /\y=x.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intro E;injection E as <- <-;auto. Qed.
Lemma sub1_n2w(k:N):1<=k ->k<dimword 64 ->((n2w k:word 64)-n2w 1)%w=n2w(k-1).
Proof.
intros H1 Hk;apply w2n_11;rewrite word_sub_w2n;[rewrite !w2n_n2w,!N.mod_small;lia|apply WORD_LS;rewrite !w2n_n2w,!N.mod_small;lia].
Qed.
Lemma dl_loop {F}:forall k(s t:state 64 F) r w0 pv,w2n w0=N.of_nat k ->FLOOKUP(locals s)(strlit "n")=Some(ValWord w0) ->
FLOOKUP(locals s)(strlit "p")=Some(ValWord pv) ->evaluate(While dl_g dl_B,s)=(r,t) ->
(forall v,r=Some(Return v) ->exists w,v=ValWord w /\1<=w2n w<=w2n w0) /\
(r=None ->forall j,j<w2n w0 ->memory s(pv+n2w(8*j))%w=panSem.Word(n2w 0)).
Proof.
induction k as[|k IH];intros s t r w0 pv Wk Ln Lp E;
(destruct(while_step _ _ _ _ _ E)as[(w & G & -> & -> & ->)|[(w & G & Nz & C & r1 & u1 & B & Cases)|(Nn & Nr)]];
[split;[intros v D;discriminate D|intros _ j Lj;cbn[dl_g eval]in G;rewrite Ln in G;injection G as G;cbn[asm.word_cmp]in G;
destruct(word_lo(n2w 0)w0)eqn:Lo;[vm_compute in G;discriminate G|];
destruct(N.eq_dec(w2n w0)0)as[Z|Z];[lia|exfalso;assert(Q:word_lo(n2w 0)w0=true)by(apply(proj2(WORD_LO _ _));change(w2n(n2w 0:word 64))with 0;lia);rewrite Q in Lo;discriminate Lo]]
| |split;[intros v D;exfalso;exact(Nr v D)|intros D;contradiction]]).
- exfalso;cbn[dl_g eval]in G;rewrite Ln in G;injection G as G;cbn[asm.word_cmp]in G.
assert(Z:w0=n2w 0)by(apply w2n_11;rewrite Wk;reflexivity);subst w0.
destruct(word_lo(n2w 0)(n2w 0))eqn:Lo;[apply WORD_LO in Lo;lia|subst w;exact(Nz eq_refl)].
- (* body: If(cell<>0) Return n else Skip; n:=n-1 *)
assert(Hk:N.of_nat(S k)<dimword 64)by(rewrite<-Wk;apply w2n_lt).
assert(W0:w0=n2w(N.of_nat(S k)))by(rewrite<-Wk,n2w_w2n;reflexivity).
set(x:=dec_clock s)in B.
assert(Lnx:FLOOKUP(locals x)(strlit "n")=Some(ValWord w0))by exact Ln.
assert(Lpx:FLOOKUP(locals x)(strlit "p")=Some(ValWord pv))by exact Lp.
assert(Ea:eval x dl_addr=Some(ValWord(pv+n2w(8*N.of_nat k))%w)).
{ cbn[dl_addr eval extra.OPT_MMAP];rewrite Lnx,Lpx;cbn.
rewrite W0,sub1_n2w by lia;rewrite !(proj1 WORD_ADD_0),word_mul_n2w;replace((N.of_nat(S k)-1)*8)with(8*N.of_nat k)by lia;reflexivity. }
destruct(eval x(panLang.Load One dl_addr))as[lv|]eqn:Ev.
2:{ (* load fails: the guard errors *)
unfold dl_B in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite ?fix_clock_evaluate in B.
destruct(evaluate(If _ _ _,x))as[rI uI]eqn:BI;destruct(if_cases _ _ _ _ _ _ BI)as[(gw & Gw & _)|(-> & ->)].
- rewrite cmp_eq,Ev in Gw;discriminate Gw.
- injection B as <- <-;destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D]. }
destruct(load_scalar_word x dl_addr _ lv Ea Ev)as(cv & -> & Mc).
assert(Gc:eval x(Cmp asm.NotEqual(panLang.Load One dl_addr)(Const(n2w 0)))=Some(ValWord(if negb(bool_decide(cv=n2w 0)) then n2w 1 else n2w 0))).
{ rewrite cmp_eq,Ev;reflexivity. }
unfold dl_B in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite ?fix_clock_evaluate in B.
destruct(evaluate(If _ _ _,x))as[rI uI]eqn:BI;destruct(if_cases _ _ _ _ _ _ BI)as[(gw & Gw & BI')|(-> & ->)].
2:{ injection B as <- <-;destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D]. }
rewrite Gc in Gw;injection Gw as <-.
destruct(bool_decide(cv=n2w 0))eqn:Zc;cbn[negb]in BI'.
+ (* cell zero: else Skip, then n:=n-1 and loop again *)
apply bool_decide_spec in Zc;subst cv.
assert(Ng:negb(bool_decide((n2w 0:word 64)=n2w 0))=false)by(rewrite bool_decide_eq_true_2 by reflexivity;reflexivity).
rewrite Ng in BI';destruct(skip_eval _ _ _ BI')as(-> & ->).
assert(Es:eval x(Op asm.Sub[Var Local(strlit "n");Const(n2w 1)])=Some(ValWord(w0-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lnx;reflexivity).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite Es in B.
destruct(is_valid_value _ _ _ _);[injection B as <- <-|injection B as <- <-;
destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D;split;[intros v D;discriminate D|intros D;discriminate D]].
destruct Cases as[(_ & Ew)|[(D & _)|(D & _)]];[|discriminate D|contradiction(D eq_refl)].
set(x':=set_var _ _ x)in Ew.
assert(Wk':w2n(w0-n2w 1)%w=N.of_nat k)by(rewrite W0,sub1_n2w,w2n_n2w,N.mod_small by lia;lia).
assert(Lnx':FLOOKUP(locals x')(strlit "n")=Some(ValWord(w0-n2w 1)%w)).
{ unfold x';rewrite setv_here;reflexivity. }
assert(Lpx':FLOOKUP(locals x')(strlit "p")=Some(ValWord pv))by(unfold x';rewrite setv_other by discriminate;exact Lpx).
destruct(IH x' t r _ pv Wk' Lnx' Lpx' Ew)as(Ir & In).
split.
* intros v D;destruct(Ir v D)as(wr & -> & Bw);exists wr;split;[reflexivity|lia].
* intros D j Lj;destruct(N.eq_dec j(N.of_nat k))as[->|Nj];[exact Mc|].
change(memory s)with(memory x');apply In;[exact D|lia].
+ (* cell nonzero: Return n *)
assert(Ng:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by(rewrite bool_decide_eq_false_2;[reflexivity|intro Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q]).
cbn in BI';rewrite ?Ng in BI';destruct(return_var _ _ _ _ _ Lnx BI')as[->| ->].
* injection B as <- <-;destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D.
split;[intros v D;injection D as <-;exists w0;split;[reflexivity|lia]|intros D;discriminate D].
* injection B as <- <-;destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D].
Qed.
Lemma return_const {F}(x y:state 64 F) c r:evaluate(panLang.Return(Const c),x)=(r,y) ->r=Some(Return(ValWord c)) \/r=Some Error.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);injection E as <- _;auto.
Qed.
(* digits_len(p,n): the result is at most n, and a zero result means all n scanned cells p+8j hold zero. *)
Theorem digits_len_result {F}(s t:state 64 F) n0 pv v:FLOOKUP(locals s)(strlit "n")=Some(ValWord n0) ->
FLOOKUP(locals s)(strlit "p")=Some(ValWord pv) ->evaluate(function_body guestFn_digits_len,s)=(Some(Return v),t) ->
exists w,v=ValWord w /\w2n w<=w2n n0 /\(w2n w=0 ->forall j,j<w2n n0 ->memory s(pv+n2w(8*j))%w=panSem.Word(n2w 0)).
Proof.
intros Ln Lp E;rewrite dl_shape in E.
assert(Wk:w2n n0=N.of_nat(N.to_nat(w2n n0)))by lia.
destruct(seq_some _ _ _ _ _ E)as[El|(m & El & Er)].
- destruct(dl_loop _ s t _ n0 pv Wk Ln Lp El)as(R & _).
destruct(R v eq_refl)as(w & -> & Bw);exists w;split;[reflexivity|split;[lia|intro Z;lia]].
- destruct(dl_loop _ s m _ n0 pv Wk Ln Lp El)as(_ & Z).
destruct(return_const _ _ _ _ Er)as[Q|Q];[injection Q as ->|discriminate Q].
exists(n2w 0);split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|intros _;exact(Z eq_refl)]].
Qed.
End Qz16c7.

Module Qz16c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz16c5 Qz16c6 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz3d4 Qzcc5 Qz16c7.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Seventh batch: pre_modexp with modexp and its bn_* callees checked by ProvCheckR; bn_divmnu summarized.
   Contracts (argument indices, c + sum a_i*arg_i):
   - modexp(bp,blen,ep,elen,mp,mlen,out): out+mlen; blen,mlen in [0,1024];
   - bn_from_be(p,nbytes,d): d+2*nbytes+6 (8*((nbytes+3)>>2) <= 2*nbytes+6);
   - bn_to_be(d,nd,out,nbytes): out+nbytes;
   - bn_mul(a,na,b,nb,out): out+8*na+8*nb;
   - bn_mod(u,m,v,n,r,q,un,vn): r+8n, q+8m, un+8m+8, vn+8n; n>=1;
   - bn_divmnu(q,r,u,m,v,n,un,vn) (summarized): q+8m, r+8n, un+8m+8, vn+8n; n<=m, 1<=n, m<=4096.
   Return contracts: digits_len(p,n)<=n, max(a,b)>=a,b. *)
Definition isWR f:=isW3 f || bool_decide(f=strlit "bn_divmnu").
Definition nm(f:string)(g:funname):bool:=bool_decide(g=strlit f).
Definition prelR(f:funname):list(nat*plin):=
if nm "memzero" f then [(0%nat,(0%Z,[(1%nat,1%Z)]))]
else if nm "memcpy" f then [(0%nat,(0%Z,[(2%nat,1%Z)]))]
else if nm "buffer_read" f then [(4%nat,(0%Z,[(3%nat,1%Z)]))]
else if nm "st_be64" f then [(0%nat,(8%Z,[]))]
else if nm "st_be32" f then [(0%nat,(4%Z,[]))]
else if nm "u256_to_be32" f then [(1%nat,(32%Z,[]))]
else if nm "keccak256" f then [(2%nat,(32%Z,[]))]
else if nm "divmnu" f then [(0%nat,(128%Z,[]));(1%nat,(64%Z,[]))]
else if nm "sha256" f then [(2%nat,(32%Z,[]))]
else if nm "ripemd160" f then [(2%nat,(20%Z,[]))]
else if nm "bn_divmnu" f then [(0%nat,(0%Z,[(3%nat,8%Z)]));(1%nat,(0%Z,[(5%nat,8%Z)]));(6%nat,(8%Z,[(3%nat,8%Z)]));(7%nat,(0%Z,[(5%nat,8%Z)]))]
else if nm "bn_mod" f then [(4%nat,(0%Z,[(3%nat,8%Z)]));(5%nat,(0%Z,[(1%nat,8%Z)]));(6%nat,(8%Z,[(1%nat,8%Z)]));(7%nat,(0%Z,[(3%nat,8%Z)]))]
else if nm "bn_mul" f then [(4%nat,(0%Z,[(1%nat,8%Z);(3%nat,8%Z)]))]
else if nm "bn_from_be" f then [(2%nat,(6%Z,[(1%nat,2%Z)]))]
else if nm "bn_to_be" f then [(2%nat,(0%Z,[(3%nat,1%Z)]))]
else if nm "modexp" f then [(6%nat,(0%Z,[(5%nat,1%Z)]))]
else [].
Definition prrR(f:funname):list plin:=
if nm "bn_divmnu" f then [(0%Z,[(5%nat,1%Z);(3%nat,(-1)%Z)]);(1%Z,[(5%nat,(-1)%Z)]);((-4096)%Z,[(3%nat,1%Z)])] else [].
Definition rrelR(f:funname):list(plin*Z):=
if nm "digits_len" f then [((0%Z,[(1%nat,(-1)%Z)]),1%Z)]
else if nm "max" f then [((0%Z,[(0%nat,1%Z)]),(-1)%Z);((0%Z,[(1%nat,1%Z)]),(-1)%Z)] else [].
Definition retsR(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=
if nm "min" f then retsM f args ie
else if nm "max" f then match args with [x;y]=>match lbi ie [] x,lbi ie [] y with Some(lx,hx),Some(ly,hy)=>Some(N.max lx ly,N.max hx hy) |_,_=>None end |_=>None end
else if nm "digits_len" f then match args with [_;n]=>match lbi ie [] n with Some(_,hn)=>Some(0,hn) |None=>None end |_=>None end
else None.
Definition ivR(f:funname):list(nat*(N*N)):=
if nm "modexp" f then [(1%nat,(0,1024));(5%nat,(0,1024))]
else if nm "bn_from_be" f then [(1%nat,(0,4096))]
else if nm "bn_to_be" f then [(3%nat,(0,4096))]
else if nm "bn_mul" f then [(1%nat,(0,4096));(3%nat,(0,4096))]
else if nm "bn_mod" f then [(1%nat,(0,4096));(3%nat,(1,4096))]
else [].
Fixpoint reachR(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with []=>seen
| f::rest=>if memb f seen then reachR n seen rest else if isWR f then reachR n seen rest else reachR n(f::seen)(callees(bodyof f)++rest) end end.
Definition rS:=filter(fun f=>negb(isWR f))(reachR 5000 [] [mR]).
Definition rT:=iter3 30 rS [].
Definition ralts(f:funname):list(list(nat*N)*list(nat*(N*N))):=[(tlook rT f,ivR f)].
Example b7_ok:chkR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR [] [] ([],[]) [] [] (bodyof mR)=true /\
forallb(fcheckR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR)rS=true /\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque [rS rT ralts].
Example prelR_divmnu:prelR(strlit "bn_divmnu")=[(0%nat,(0%Z,[(3%nat,8%Z)]));(1%nat,(0%Z,[(5%nat,8%Z)]));(6%nat,(8%Z,[(3%nat,8%Z)]));(7%nat,(0%Z,[(5%nat,8%Z)]))].
Proof. vm_compute;reflexivity. Qed.
Example prrR_divmnu:prrR(strlit "bn_divmnu")=[(0%Z,[(5%nat,1%Z);(3%nat,(-1)%Z)]);(1%Z,[(5%nat,(-1)%Z)]);((-4096)%Z,[(3%nat,1%Z)])].
Proof. vm_compute;reflexivity. Qed.
Lemma shape_word(v:panSem.v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. intro Q;destruct v as[wl|xs|nm xs];[destruct wl as[w];exists w;reflexivity|cbn in Q;discriminate Q|cbn in Q;discriminate Q]. Qed.
Lemma rok_lin_nil {F}(s:state 64 F):rok_lin [] s.
Proof. intros L[]. Qed.
Example max_decl:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],
(Seq(If(Cmp asm.Lower(Var Local(strlit "b"))(Var Local(strlit "a")))(panLang.Return(Var Local(strlit "a")))panLang.Skip)(panLang.Return(Var Local(strlit "b"))),One)).
Proof. vm_compute;reflexivity. Qed.
Example dl_decl:FLOOKUP guest_table(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One)).
Proof. vm_compute;reflexivity. Qed.
(* Entry of a two-word-parameter function: the arguments are two words bound to the parameter names. *)
Lemma entry2 {F}(s:state 64 F) f x y b0 args vs body ls rt:code s=guest_table ->FLOOKUP guest_table f=Some([(x,One);(y,One)],(b0,One)) ->
extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
exists wa wb,vs=[ValWord wa;ValWord wb] /\body=b0 /\ls=(FEMPTY |++ list.ZIP([x;y],[ValWord wa;ValWord wb])).
Proof.
intros C D Av(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C,D in L.
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Rel);apply bool_decide_spec in Rel.
pose proof(rel_len _ _ Rel)as RL;destruct vs as[|va[|vb[|vc r]]];cbn in RL;try discriminate RL.
pose proof(rel_nth _ _ 0 _ _ Rel eq_refl eq_refl)as Sa;pose proof(rel_nth _ _ 1 _ _ Rel eq_refl eq_refl)as Sb;cbn in Sa,Sb.
destruct(shape_word va(eq_sym Sa))as(wa & ->);destruct(shape_word vb(eq_sym Sb))as(wb & ->).
exists wa,wb;split;[reflexivity|split;reflexivity].
Qed.
Lemma max_spec {F}(s:state 64 F) args vs body ls rt val u:code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->
entry_call s(strlit "max")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
exists wa wb w,vs=[ValWord wa;ValWord wb] /\val=ValWord w /\w2n wa<=w2n w /\w2n wb<=w2n w /\(w=wa \/w=wb).
Proof.
intros C Av En Ev;destruct(entry2 s _ _ _ _ args vs body ls rt C max_decl Av En)as(wa & wb & -> & -> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(La:FLOOKUP(locals en)(strlit "a")=Some(ValWord wa)) by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lb:FLOOKUP(locals en)(strlit "b")=Some(ValWord wb)) by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev;rewrite ?fix_clock_evaluate in Ev.
destruct(evaluate(If(Cmp asm.Lower(Var Local(strlit "b"))(Var Local(strlit "a")))(panLang.Return(Var Local(strlit "a")))panLang.Skip,en))as[[r|]m]eqn:Ei.
- injection Ev as -> _.
rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wb wa)eqn:Lo;cbn in Ei.
+ destruct(encoding_return en m(Var Local(strlit "a"))wa val La Ei)as(-> & _).
apply WORD_LO in Lo;exists wa,wb,wa;repeat split;[lia|lia|left;reflexivity].
+ rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;discriminate Ei.
- rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wb wa)eqn:Lo;cbn in Ei.
+ exfalso;rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La in Ei;destruct(_<=?_)in Ei;discriminate Ei.
+ rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;injection Ei as <-.
destruct(encoding_return en u(Var Local(strlit "b"))wb val Lb Ev)as(-> & _).
assert(N:w2n wa<=w2n wb) by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wb wa)Q)in Lo;discriminate Lo).
exists wa,wb,wb;repeat split;[lia|lia|right;reflexivity].
Qed.
Lemma dl_spec {F}(s:state 64 F) args vs body ls rt val u:code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->
entry_call s(strlit "digits_len")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
exists wp wn w,vs=[ValWord wp;ValWord wn] /\val=ValWord w /\w2n w<=w2n wn.
Proof.
intros C Av En Ev;destruct(entry2 s _ _ _ _ args vs body ls rt C dl_decl Av En)as(wp & wn & -> & -> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(Lp:FLOOKUP(locals en)(strlit "p")=Some(ValWord wp)) by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals en)(strlit "n")=Some(ValWord wn)) by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(digits_len_result en u wn wp val Ln Lp Ev)as(w & -> & B & _).
exists wp,wn,w;auto.
Qed.
Lemma retsR_sound {F}(s:state 64 F) f args body ls rt val u ie lo hi:code s=guest_table ->iok ie s ->retsR f args ie=Some(lo,hi) ->
Qz1d0.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Proof.
intros C Ii R En Ev;unfold retsR in R.
destruct(nm "min" f)eqn:Fm;[exact(min_ret_sound s f args body ls rt val u ie lo hi C Ii R En Ev)|].
pose proof En as(vs & Av & _).
destruct(nm "max" f)eqn:Fx.
- apply bool_decide_spec in Fx;subst f;destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(lbi ie [] x)as[[lx hx]|]eqn:Bx;[|discriminate R];destruct(lbi ie [] y)as[[ly hy]|]eqn:By;[|discriminate R];injection R as <- <-.
destruct(max_spec s _ vs body ls rt val u C Av En Ev)as(wa & wb & w & -> & -> & Ba & Bb & Ew).
cbn in Av;destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Av];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Av];injection Av as -> ->.
destruct(lbi_sound ie [] s x lx hx _ Ii(rok_lin_nil s)Bx Ex)as(xa & Qx & Bxa);injection Qx as <-.
destruct(lbi_sound ie [] s y ly hy _ Ii(rok_lin_nil s)By Ey)as(xb & Qy & Byb);injection Qy as <-.
exists w;split;[reflexivity|];destruct Ew as[->| ->];lia.
- destruct(nm "digits_len" f)eqn:Fd;[|discriminate R].
apply bool_decide_spec in Fd;subst f;destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(lbi ie [] y)as[[ly hy]|]eqn:By;[|discriminate R];injection R as <- <-.
destruct(dl_spec s _ vs body ls rt val u C Av En Ev)as(wp & wn & w & -> & -> & Bw).
cbn in Av;destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Av];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Av];injection Av as -> ->.
destruct(lbi_sound ie [] s y ly hy _ Ii(rok_lin_nil s)By Ey)as(xb & Qy & Byb);injection Qy as <-.
exists w;split;[reflexivity|lia].
Qed.
Lemma rrelR_sound {F}(s:state 64 F) f args vs body ls rt val u:code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->Qz1d0.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrelR f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Proof.
intros C Av En Ev pb I;unfold rrelR in I.
destruct(nm "digits_len" f)eqn:Fd.
- apply bool_decide_spec in Fd;subst f.
destruct(dl_spec s args vs body ls rt val u C Av En Ev)as(wp & wn & w & -> & -> & B).
destruct I as[<-|[]];exists w;eexists;split;[reflexivity|split;[reflexivity|cbn[fst snd];lia]].
- destruct(nm "max" f)eqn:Fx;[|destruct I].
apply bool_decide_spec in Fx;subst f.
destruct(max_spec s args vs body ls rt val u C Av En Ev)as(wa & wb & w & -> & -> & Ba & Bb & _).
destruct I as[<-|[<-|[]]];exists w;eexists;(split;[reflexivity|split;[reflexivity|cbn[fst snd];lia]]).
Qed.
Section Closed7.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma b7_fall f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 b7_ok))as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma b7_HG q(u:state 64 F):reached(bodyof mR)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof mR)start C(proj2(proj2 b7_ok))Start q u). Qed.
Lemma okH7:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok7:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed7_byte b0 e0 de dv(s:state 64 F) dst:act isWR(bodyof mR)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
exact(actR_byte isWR ralts _ statT retsR prelR prrR rrelR H(bodyof mR)start [] [] ([],[])C Hd HS HAall(proj1 b7_ok)b7_HG okH7(okR_nil H start)sok7
b7_fall(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 de dv s dst).
Qed.
Theorem closed7_wcall b0 e0 q(s:state 64 F) f args vs:act isWR(bodyof mR)start b0 e0 q s ->calls_here q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prelR f) ->prel_holds H jp vs) /\(forall P,In P(prrR f) ->prr_holds P vs).
Proof.
exact(actR_wcall isWR ralts _ statT retsR prelR prrR rrelR H(bodyof mR)start [] [] ([],[])C Hd HS HAall(proj1 b7_ok)b7_HG okH7(okR_nil H start)sok7
b7_fall(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Lemma pvt_nil vs:pvt vs []=Some 0%Z.
Proof. reflexivity. Qed.
Lemma pvt_cons vs i a r w:nth_error vs i=Some(ValWord w) ->pvt vs((i,a)::r)=option_map(fun t=>a*Z.of_N(w2n w)+t)%Z(pvt vs r).
Proof. intro N;cbn[pvt];rewrite N;destruct(pvt vs r);reflexivity. Qed.
Lemma zm1 x:match x with Z0=>Z0 |Z.pos y=>Z.pos y |Z.neg y=>Z.neg y end=x.
Proof. destruct x;reflexivity. Qed.


Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite pvt_cons in Q by reflexivity);rewrite pvt_nil in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z |None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in *.
(* The summarized bn_divmnu(q,r,u,m,v,n,un,vn) contract at every reached call under pre_modexp. *)
Theorem closed7_divmnu b0 e0 q(s:state 64 F) args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->calls_here q(strlit "bn_divmnu")args ->
extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->
exists m n,vm=ValWord m /\vn=ValWord n /\w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,vq=ValWord p ->w2n p+8*w2n m<=H) /\(forall p,vr=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,vun=ValWord p ->w2n p+8*w2n m+8<=H) /\(forall p,vvn=ValWord p ->w2n p+8*w2n n<=H).
Proof.
intros A Here Av;destruct(closed7_wcall b0 e0 q s _ args _ A Here Av)as(Pr & Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv & Pv & B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1 & Pv1 & B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2 & Pv2 & B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3 & Pw & Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;lia.
Qed.


End Closed7.
End Qz16c8.

Module Qz16c9.
Import Base Classical.
Import words.
Import list.
Import panLang.
Import panSem.
Import Qz1257 Qz1255 Qz1029 Qzef6 Qz953.

Open Scope N_scope.

(* Track the shape environment of a single activation. The bound includes all
   words of an aggregate value, even if its expression is a local variable. *)
Fixpoint ev_stores_fit (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_fit se a && ev_stores_fit se b
|While _ b=>ev_stores_fit se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_fit((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_fit(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>w2n offset+8*count<=?280
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_fit_step {F} p(s:state 64 F) q u se:
ev_stores_fit se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_fit se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_fit]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_fit_at {F} root(start s:state 64 F) se p:
ev_stores_fit se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_fit se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_fit_step a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_fits {F} root(start s:state 64 F) se dst value offset v:
ev_stores_fit se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=280.
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_fit_at root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_fit]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
apply N.leb_le;exact Test.
Qed.
End Qz16c9.

Module Qz16ca.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz256 Qz255 Qz1de Qz1dd Qz483 Qz1d0 Qz30f Qz1029 Qzf Qzd.

Open Scope N_scope.
Local Opaque evaluate.

(* Statements can resume their enclosing phrase on loop control. Callees can
   resume a calling phrase on a return or on its supported exception. *)
Definition resumable (r:option(result 64)):Prop:=
match r with None|Some panSem.Break|Some panSem.Continue=>True
|_=>finish_or_error r end.

Definition handler_resumes (p:prog 64):bool:=
match p with
| Call(Some(_,Some(tag,_))) _ _=>bool_decide(tag=strlit "EvmErr")
|_=>true
end.

Definition local_store_frame {F}(a:word 64)(p:prog 64)(s:state 64 F):Prop:=
match p with
| Store e v=>forall dst value,eval s e=Some(ValWord dst) ->
eval s v=Some value ->misses_words a dst(flatten value)
| StoreByte e _=>forall dst,eval s e=Some(ValWord dst) ->a<>byte_align dst
|_=>True
end.

Local Lemma word_store_cell {F}(s t:state 64 F) e v r a:
local_store_frame a (Store e v) s ->evaluate(Store e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as <- <-;reflexivity].
destruct(eval s v)as[value|]eqn:Val;[|injection Run as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Store;injection Run as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Frame dst value Dst Val) Store).
Qed.

Local Lemma byte_store_cell {F}(s t:state 64 F) e v r a:
local_store_frame a (StoreByte e v) s ->evaluate(StoreByte e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as <- <-;reflexivity].
destruct(eval s v)as[[[w]| | ]|];try solve[injection Run as <- <-;reflexivity].
pose proof(Frame dst Dst)as Apart.
unfold mem_store_byte in Run;destruct(memory s _)as[old];destruct(classical_dec _)in Run;
injection Run as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Definition cell_post {F} a p(s:state 64 F):Prop:=
forall r t,evaluate(p,s)=(r,t) ->resumable r ->memory t a=memory s a.
Definition invocation_cell_post {F} a(s:state 64 F) body ls:Prop:=
forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->
finish_or_error r ->memory t a=memory s a.

Theorem resumable_memory_step {F} a p(s:state 64 F):
checked_writes p=true ->handler_resumes p=true ->local_store_frame a p s ->
(forall q u,lchild p s q u ->cell_post a q u) ->
(forall f args body ls rt,calls_here p f args ->Qz1d0.entry_call s f args body ls rt ->
invocation_cell_post a s body ls) ->
cell_post a p s.
Proof.
intros Checked Handler Stores Lexical Invoke r t E Flow.
destruct p;try solve[exact(f_equal(fun m=>m a)(shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal(fun m=>m a)(shared_read_memory _ _ _ _ _ _ _ E))|
exact(word_store_cell s t _ _ _ a Stores E)|exact(byte_store_cell s t _ _ _ a Stores E)|
discriminate Checked].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>
destruct len;try discriminate Checked;apply bool_decide_spec in Checked;subst;
exact(f_equal(fun m=>m a)(zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as <- <-;reflexivity]|
match type of E with context[match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval s e)as[val|]eqn:V;[|injection E as <- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as <- <-.
exact(Lexical _ _ (l_dec _ _ _ _ _ _ V S) _ _ Run Flow).
- destruct(evaluate(p1,s))as[[o|]u]eqn:Left.
+ injection E as <- <-;exact(Lexical _ _ (l_seql _ _ _) _ _ Left Flow).
+ rewrite(Lexical _ _ (l_seqr _ _ _ _ Left) _ _ E Flow).
exact(Lexical _ _ (l_seql _ _ _) _ _ Left Logic.I).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(Lexical _ _ (l_branch _ _ _ _ _ G))as Branch.
destruct(negb _);exact(Branch _ _ E Flow).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[o u]eqn:Run.
pose proof(Lexical _ _ (l_wbody _ _ _ _ G Nz C) _ _ Run)as Body.
destruct o as[[]|];try solve[injection E as <- <-;exact(Body Flow)|
injection E as <- <-;exact(Body Logic.I)].
all:rewrite(Lexical _ _ (l_wnext _ _ _ _ _ _ G Nz C Run ltac:(auto)) _ _ E Flow);
exact(Body Logic.I).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:Qz1d0.entry_call s m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as <- <-;contradiction].
pose proof(Invoke _ _ _ _ _ (conj eq_refl eq_refl) Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as <- <-;contradiction].
+ destruct(negb _)in E;[injection E as <- <-;contradiction|].
destruct o as[[[[kind key]|] caught]|];try solve[injection E as <- <-;exact(Body Logic.I)].
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;
[destruct kind;exact(Body Logic.I)|contradiction].
+ destruct o as[[dst[[label[key handler]]|]]|];try solve[injection E as <- <-;exact(Body Flow)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|
injection E as <- <-;exact(Body Flow)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_&&_)%bool eqn:OK in E;[|injection E as <- <-;contradiction].
cbn[handler_resumes]in Handler;apply bool_decide_spec in Handler.
apply andb_true_iff in OK as[T V];apply bool_decide_spec in T.
exact(eq_trans(Lexical _ _ (l_handler _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh T V) _ _ E Flow)
(Body Handler)).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:Qz1d0.entry_call s m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as <- <-;contradiction].
pose proof(Invoke _ _ _ _ _ (conj eq_refl eq_refl) Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body Flow)].
destruct(_&&_)%bool eqn:OK in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in OK as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(eq_trans(Lexical _ _ (l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T) _ _ Tail Flow)(Body Logic.I)).
Qed.
End Qz16ca.

Module Qz16cb.
Import Base Classical.
Import words.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz16ca Qz1257 Qz256 Qz255 Qz16af Qz125c Qz1038 Qzfe8 Qzf Qzd Qz248 Qz1029 Qz1d0 Qz1dd Qz30f.

Open Scope N_scope.
Local Opaque evaluate.

Section ActivationFrame.
Context {F:Type}(summary:funname->bool)(root:prog 64)(start:state 64 F)(a:word 64).
Hypothesis code_fixed:code start=guest_table.
Hypothesis checked:checked_writes root=true.
Hypothesis handlers:forall p s,reached root start p s ->handler_resumes p=true.
Hypothesis stores:forall b en p s,act summary root start b en p s ->local_store_frame a p s.
Hypothesis calls:forall b en p s f args body ls rt,
act summary root start b en p s ->calls_here p f args ->summary f=true ->
Qz1d0.entry_call s f args body ls rt ->invocation_cell_post a s body ls.

Local Lemma activation_cell_post (x:prog 64*state 64 F):
forall b en,act summary root start b en(fst x)(snd x) ->cell_post a(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros b en At.
pose proof(act_reached summary _ _ _ _ _ _ At)as Visit.
refine(resumable_memory_step a p s(reached_checked _ _ _ _ code_fixed checked Visit)
(handlers p s Visit)(stores b en p s At) _ _).
- intros q t Step.
exact(IH(q,t)(child_decreases _ _ _ _(lchild_child _ _ _ _ Step))
b en(act_step summary _ _ _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
destruct(summary f)eqn:Kind;[exact(calls b en p s f args body ls rt At Here Kind Entry)|].
set(entry:=set_locals ls(dec_clock s)).
assert(Callee:act summary root start body entry body entry).
{ exact(act1 summary root start b en p s f args body ls rt body entry
At Here Kind Entry(lr0 _ _)). }
pose proof(call_child p s f args body ls rt Here Entry)as Step.
pose proof(IH(body,entry)(child_decreases _ _ _ _ Step)body entry Callee)as Post.
intros r t Run Flow;apply(Post r t Run).
destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Theorem activation_keeps_cell:cell_post a root start.
Proof. exact(activation_cell_post(root,start)root start(act0 _ _ _ _ _ (lr0 _ _))). Qed.
End ActivationFrame.

(* The inferred graph is checked for closure and allowed handler labels. *)
Local Fixpoint precompile_closure (fuel:nat)(seen pending:list funname):list funname:=
match fuel,pending with
|S rest,f::tail=>
if memb f seen then precompile_closure rest seen tail
else precompile_closure rest (f::seen) (callees(Qz125c.bodyof f)++tail)
|_,_=>seen
end.
Definition precompile_reachable :=
let names:=precompile_closure 5000 [] portable_precompile_names in
fun f=>memb f names.
Local Definition unsupported_site p:=negb(handler_resumes p).
Local Example precompile_sites_checked:
forallb(excluded_entry unsupported_site precompile_reachable)(functions guestAst)=true /\
forallb precompile_reachable portable_precompile_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Strategy opaque [precompile_reachable].
Local Opaque guest_table.

Lemma portable_precompile_reachable f:
portable_precompile f=true ->precompile_reachable f=true.
Proof.
intro Name;unfold portable_precompile in Name;apply existsb_exists in Name as(g & In & Same).
apply bool_decide_spec in Same;subst g.
exact(proj1(forallb_forall _ _)(proj2 precompile_sites_checked)f In).
Qed.

Theorem portable_precompile_callees {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->portable_precompile f=true ->Qz1d0.entry_call s f args body ls rt ->
forall p u g actual,reached body(set_locals ls(dec_clock s))p u ->calls_here p g actual ->
precompile_reachable g=true.
Proof.
intros Code Name Entry p u g actual Visit Here.
pose proof(proj1 precompile_sites_checked)as Closed.
pose proof(portable_precompile_reachable f Name)as Allowed.
assert(Ce:code(set_locals ls(dec_clock s))=guest_table)by exact Code.
assert(Safe:excludes_site unsupported_site precompile_reachable p=true).
{ clear Here;induction Visit.
- exact(excluded_body _ _ Closed _ _ _ _ _ _ Code Entry Allowed).
- exact(exclusion_step _ _ Closed _ _ _ _ (path_code _ _ Ce _ _ Visit)H IHVisit). }
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
all:cbn[excludes_site]in Safe;apply andb_true_iff in Safe as[_ Safe].
- destruct o as[[dst[[tag[key handler]]|]]|];try exact Safe;apply andb_true_iff in Safe;tauto.
- apply andb_true_iff in Safe;tauto.
Qed.

Theorem portable_precompile_handlers {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->portable_precompile f=true ->Qz1d0.entry_call s f args body ls rt ->
forall p u,reached body(set_locals ls(dec_clock s))p u ->handler_resumes p=true.
Proof.
intros Code Name Entry p u Visit.
destruct precompile_sites_checked as(Closed & Known).
assert(Allowed:precompile_reachable f=true).
{ unfold portable_precompile in Name;apply existsb_exists in Name as(g & In & Same).
apply bool_decide_spec in Same;subst g;exact(proj1(forallb_forall _ _)Known f In). }
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ Code Entry Allowed)as Checked.
apply Bool.negb_false_iff.
exact(excluded_reach _ _ Closed body(set_locals ls(dec_clock s))p u Code Checked Visit).
Qed.
End Qz16cb.

Module Qz16cc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz16c9 Qz16cb Qz16af Qz37d Qz257 Qz136 Qzef6 Qz957 Qz1d0 Qz1dd Qzf Qzd Qz1257 Qz13c1 Qz1029 Qz255 Qz958 Qzef9 Qz16ca Qz256 Qz30f.

Open Scope N_scope.

Local Example precompile_field_table:
forallb(fun item=>negb(precompile_reachable(fst item)) ||
ev_stores_fit(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example precompile_active_table:
forallb leaves_active portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].

Local Lemma entered_precompile_fields {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->
Qz1d0.entry_call s f args body ls rt ->ev_stores_fit(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_field_table _
(Qz958.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Theorem portable_precompile_keeps_active {F}(caller:state 64 F) f args body ls rt ev:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
forall p u,reached body(set_locals ls(dec_clock caller))p u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Name Entry Active p u Visit.
assert(Allowed:leaves_active f=true).
{ unfold portable_precompile in Name;apply existsb_exists in Name as(g & In & Same).
apply bool_decide_spec in Same;subst g;exact(proj1(forallb_forall _ _)precompile_active_table f In). }
pose proof(proj1 active_writer_table)as Closed.
pose proof(allowed_callee _ _ Closed _ _ _ _ _ _ Code Entry Allowed)as Keep.
pose proof(proj2(reached_keeps_key _ _ Closed body(set_locals ls(dec_clock caller))
p u Code Keep Visit))as Same.
rewrite Same;exact Active.
Qed.

Theorem portable_precompile_ev_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
apply(frame_words_miss ev a (w2n offset)(flatten v)Record);[|exact Outside].
rewrite <-LENGTH_length.
destruct(activation_split body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(lexical_ev_store_fits body(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_precompile_fields caller f args body ls rt Code(portable_precompile_reachable f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=guest_table).
{ exact(path_code body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(lexical_ev_store_fits b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_precompile_fields s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value).
Qed.

Theorem portable_precompile_protected_cell {F}
summary (caller:state 64 F) f args body ls rt ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
Qz1d0.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
invocation_cell_post a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(activation_keeps_cell summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(portable_precompile_ev_store caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active (act_reached _ _ _ _ _ _ _ At)
Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qz16cc.

Module Qz16cd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz96 Qz1255 Qz953 Qz16cb Qz16af Qz37d Qz257 Qz136 Qzef6 Qz957 Qz1d0 Qz1dd Qzf Qzd Qz1257 Qz13c1 Qz1029 Qz255 Qz958 Qzef9 Qz16ca Qz256 Qz30f.

Open Scope N_scope.

(* Check the entire width of each ev-relative store against the access handles
   and the operand-stack base, height and capacity. Local declarations determine aggregate widths. *)
Fixpoint ev_stores_avoid_handles (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles se a && ev_stores_avoid_handles se b
|While _ b=>ev_stores_avoid_handles se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((24<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_handles_step {F} p(s:state 64 F) q u se:
ev_stores_avoid_handles se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_handles_at {F} root(start s:state 64 F) se p:
ev_stores_avoid_handles se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_handles_step a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids_handles {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid_handles se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_handles_at root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test; tauto.
Qed.
Local Example precompile_handle_table:
forallb(fun item=>negb(precompile_reachable(fst item)) ||
ev_stores_avoid_handles(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].
Local Lemma entered_handle_check {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->
Qz1d0.entry_call s f args body ls rt ->ev_stores_avoid_handles(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table _
(Qz958.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qz16cc Qzfd9.
Theorem precompile_handle_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->((off=168 \/ off=176) \/ off=8 \/ off=16 \/ off=232) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words (ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
assert (Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(activation_split body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(lexical_ev_store_avoids_handles body(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_handle_check caller f args body ls rt Code(portable_precompile_reachable f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=guest_table).
{ exact(path_code body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(lexical_ev_store_avoids_handles b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_handle_check s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof (proj1 (proj2 Record)) as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply outside_misses; rewrite !frame_slot_offset by
(change (dimword 64) with 18446744073709551616; lia).
- change (dimword 64) with 18446744073709551616; lia.
- lia.
Qed.
End Qz16cd.

Module Qz16ce.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz248 Qz1d0 Qzf Qz255 Qz256 Qz1e2 Qzd Qz1e6 Qz48a Qz483 Qza1.

Open Scope N_scope.
Local Opaque evaluate.

Definition heap_helper f:bool:=List.existsb(fun n=>bool_decide(f=strlit n))
["alloc";"heap_mark";"heap_release";"trap_with"].
Local Definition ordinary_store (p:prog 64):bool:=
match p with Store _ _|StoreByte _ _=>true|_=>false end.
Local Example heap_helper_store_check:
forallb(excluded_entry ordinary_store heap_helper)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem heap_helper_stores {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->heap_helper f=true ->Qz1d0.entry_call s f args body ls rt ->
forall a,table_writes_separate body(set_locals ls(dec_clock s))a.
Proof.
intros Code Helper Entry a.
pose proof(excluded_body _ _ heap_helper_store_check _ _ _ _ _ _ Code Entry Helper)as Safe.
split.
- intros e value u dst v Visit _ _.
pose proof(excluded_reach _ _ heap_helper_store_check body(set_locals ls(dec_clock s)) _ _ Code Safe Visit)as NotStore.
discriminate NotStore.
- intros e value u dst Visit _.
pose proof(excluded_reach _ _ heap_helper_store_check body(set_locals ls(dec_clock s)) _ _ Code Safe Visit)as NotByte.
discriminate NotByte.
Qed.

Theorem heap_helper_keeps_cell {F}(s t:state 64 F) f args body ls rt r:
code s=guest_table ->heap_helper f=true ->Qz1d0.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->
forall a,memory t a=memory s a.
Proof.
intros Code Helper Entry Run a.
exact(run_memory_cell body(set_locals ls(dec_clock s))a Code
(heap_helper_stores s f args body ls rt Code Helper Entry a)
(body,set_locals ls(dec_clock s))(reached_root _ _)
(checked_callee _ _ _ _ _ _ Code Entry)r t Run).
Qed.

Theorem charge_gas_keeps_cell {F}(s t:state 64 F) args body ls rt r ev:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Qz1d0.entry_call s(strlit "charge_gas")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory t a=memory s a.
Proof.
intros Code Active (vs & Args & Lookup & Tick) Run Flow a Gas Used.
assert(Decl:FLOOKUP guest_table(strlit "charge_gas")=
Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))).
{ vm_compute;reflexivity. }
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Decl Lookup)as ->.
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
- exact(proj2(charge_gas_frame (set_locals ls(dec_clock s))t ev ret Active Run)a Gas Used).
- exact(f_equal(fun x=>fst x a)
(charge_exception_unchanged (set_locals ls(dec_clock s))t tag payload Code Run)).
Qed.
End Qz16ce.

Module Qz16cf.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz13ba Qz1264 Qz1257 Qz1d0 Qz30f Qz1dd Qz248 Qzf Qzd Qzfe8 SiteEm Qz255 Qz2da Qzef6 Qz125c.
Import alignment.

Open Scope N_scope.
Local Opaque evaluate.

Definition scalar_writer_names:=map strlit["st_be32";"st_be64";"u256_to_be32"].
Local Definition scalar_helpers:=strlit "bswap64"::scalar_writer_names.
Local Definition scalar_allowed f:=memb f scalar_helpers.
Local Definition scalar_spec f: list(nat*N):=
if bool_decide(f=strlit "st_be32") then [(0%nat,4)]
else if bool_decide(f=strlit "st_be64") then [(0%nat,8)]
else if bool_decide(f=strlit "u256_to_be32") then [(1%nat,32)]
else [].
Local Definition no_summary(_:funname):bool:=false.
Local Definition no_requirement(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.

Local Definition needs_non_scalar_store(p:prog 64):bool:=
match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")
|Store dst _=>match ev_offset dst with Some _=>true|None=>false end
|_=>false
end.

Local Example scalar_check:
forallb(fcheck no_summary no_requirement scalar_spec scalar_allowed [])scalar_helpers=true /\
forallb(excluded_entry needs_non_scalar_store scalar_allowed)(functions guestAst)=true /\
forallb(fun f=>excludes_site needs_non_scalar_store scalar_allowed(Qz13ba.bodyof f))scalar_helpers=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table guestAst.

Local Lemma scalar_needed_positions f args rs:
In f scalar_writer_names ->wreq1 f args=Some rs ->
forall j size e,In(j,size)(scalar_spec f) ->nth_error args j=Some e ->In(e,size)rs.
Proof.
cbn[scalar_writer_names map In];intros[<-|[<-|[<-|[]]]] Need j size e Item Operand.
all:destruct args as[|a[|b[|extra more]]];try discriminate Need.
- change(Some[(a,4)]=Some rs)in Need;injection Need as <-.
change((0%nat,4)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as <-;left;reflexivity.
- change(Some[(a,8)]=Some rs)in Need;injection Need as <-.
change((0%nat,8)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as <-;left;reflexivity.
- change(Some[(b,32)]=Some rs)in Need;injection Need as <-.
change((1%nat,32)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as <-;left;reflexivity.
Qed.

Theorem checked_scalar_writer_stores {F}(s:state 64 F) f args body ls rt H rs:
In f scalar_writer_names ->code s=guest_table ->entry_call s f args body ls rt ->
wreq1 f args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
scratchStart<=H ->H<dimword 64 ->
forall a,H<=w2n a ->table_writes_separate body(set_locals ls(dec_clock s))a.
Proof.
intros Writer Code Enter Need Fits Scratch Word a Above.
set(en:=set_locals ls(dec_clock s)).
assert(CodeEn:code en=guest_table)by exact Code.
assert(Member:In f scalar_helpers)by(right;exact Writer).
destruct scalar_check as(Checked & Closure & Roots).
assert(Contracts:forall g,scalar_allowed g=true ->
fcheck no_summary no_requirement scalar_spec scalar_allowed [] g=true).
{ intros g Allowed;apply(proj1(forallb_forall _ _)Checked).
exact(memb_in _ _ Allowed). }
pose proof(proj1(forallb_forall _ _)Checked f Member)as Fn.
assert(Span:forall j k e addr,In(j,k)(scalar_spec f) ->
nth_error args j=Some e ->eval s e=Some(ValWord addr) ->w2n addr+k<=H).
{ intros j k e addr Item Arg Read;exact(Fits e k addr
(scalar_needed_positions f args rs Writer Need j k e Item Arg)Read). }
destruct(Qz1257.entry_ok no_summary no_requirement scalar_spec scalar_allowed [] H
s f args body ls rt Word Code Enter Fn Span)as(CheckedBody & Room & Shape).
pose proof(Qz125c.entry_body s f args body ls rt Code Enter)as ExactBody;subst body.
pose proof(proj1(forallb_forall _ _)Roots f Member)as Exclusion.
assert(NoSpecial:forall p u,reached(Qz13ba.bodyof f)en p u ->
needs_non_scalar_store p=false).
{ intros p u At;exact(excluded_reach _ _ Closure _ _ _ _ CodeEn Exclusion At). }
assert(NoAllocation:forall y sh arguments tail u,
reached(Qz13ba.bodyof f)en(DecCall y sh(strlit "alloc")arguments tail)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh arguments tail u At.
pose proof(NoSpecial _ _ At)as Excluded.
cbn[needs_non_scalar_store]in Excluded;discriminate Excluded. }
assert(NoStatics:forall p u,reached(Qz13ba.bodyof f)en p u ->okG H [] u).
{ intros p u _ key k addr Item;contradiction. }
assert(Ordinary:forall p u,reached(Qz13ba.bodyof f)en p u ->
exists b entry,act no_summary(Qz13ba.bodyof f)en b entry p u).
{ intros p u At.
destruct(reached_split no_summary _ _ _ _ At)
as[Plain|(b & entry & q & x & g & actual & bd & ls0 & sh & _ & _ & No & _)];
[exact Plain|discriminate No]. }
split.
- intros de dv u dst v At Address Value.
destruct(Ordinary _ _ At)as(b & entry & Active).
assert(Raw:ev_offset de=None).
{ pose proof(NoSpecial _ _ At)as Excluded;cbn[needs_non_scalar_store]in Excluded.
destruct(ev_offset de);[discriminate Excluded|reflexivity]. }
pose proof(act_store no_summary no_requirement scalar_spec scalar_allowed [] H
(Qz13ba.bodyof f)en(params f)(env0 scalar_spec f)CodeEn Word Scratch NoAllocation
CheckedBody NoStatics Room Shape Contracts b entry de dv u dst v Active Raw Address Value)as Bound.
apply misses_below;lia.
- intros de dv u dst At Address.
destruct(Ordinary _ _ At)as(b & entry & Active).
pose proof(act_byte no_summary no_requirement scalar_spec scalar_allowed [] H
(Qz13ba.bodyof f)en(params f)(env0 scalar_spec f)CodeEn Word Scratch NoAllocation
CheckedBody NoStatics Room Shape Contracts b entry de dv u dst Active Address)as Bound.
intro Same;apply(f_equal w2n)in Same;unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same;lia.
Qed.
End Qz16cf.

Module Qz16d0.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz16ca Qz16ce Qz1264 Qz16cf Qz1265 Qz95a Qz959 Qz2e6 Qz136 Qz256 Qz255 Qzfe8 SiteEm Qz1d0 Qzf Qzd.

Open Scope N_scope.

Lemma invocation_cell_from_stores {F}(s:state 64 F) f args body ls rt a:
code s=guest_table ->Qz1d0.entry_call s f args body ls rt ->
table_writes_separate body(set_locals ls(dec_clock s))a ->
invocation_cell_post a s body ls.
Proof.
intros Code Entry Writes r t Run _.
exact(run_memory_cell body(set_locals ls(dec_clock s))a Code Writes
(body,set_locals ls(dec_clock s))(reached_root _ _)
(checked_callee _ _ _ _ _ _ Code Entry)r t Run).
Qed.

Definition standard_precompile_helper f:bool:=
heap_helper f || memb f scalar_writer_names ||
memb f(map strlit["memzero";"memcpy";"buffer_read";"charge_gas"]).

Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_precompile_helper_frame {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz1d0.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(charge_gas_keeps_cell s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq
by (destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz16d0.

Module Qz16d1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz16c9 Qz16cb Qz16af Qz37d Qz257 Qz136 Qzef6 Qz957 Qz1d0 Qz1dd Qzf Qzd Qz1257 Qz13c1 Qz1029 Qz255 Qz958 Qzef9 Qz16ca Qz256 Qz30f.

Open Scope N_scope.

Import Qz16cd Qz16cc Qz96.
(* An observed word may be an access handle or an operand-stack field, or it
   may lie outside the active frame as in the original precompile summaries. *)
Definition precompile_observed_cell (ev a:word 64) :=
(w2n a < w2n ev \/ w2n ev+280 <= w2n a) \/
(exists off, ((off=168 \/ off=176) \/ off=8 \/ off=16 \/ off=232) /\ a=(ev+n2w off)%w).

Theorem precompile_observed_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->precompile_observed_cell ev a ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr [Away|(i & Off & ->)] Offset Address Value.
- exact (portable_precompile_ev_store caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Away Offset Address Value).
- exact (precompile_handle_store caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem portable_precompile_observed_cell {F}
summary (caller:state 64 F) f args body ls rt ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
Qz1d0.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
invocation_cell_post a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(activation_keeps_cell summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(precompile_observed_store caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active (act_reached _ _ _ _ _ _ _ At) Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import Qz16ca Qz16ce Qz1264 Qz16cf Qz1265 Qz95a Qz959 Qz2e6 Qz136 Qz256 Qz255 Qzfe8 SiteEm Qz1d0 Qzf Qzd.

Import Qz16d0.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_observed_cell {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz1d0.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as [Beyond|(off & Handle & ->)].
{ exact (standard_precompile_helper_frame s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set (a := (ev+n2w off)%w) in *.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(charge_gas_keeps_cell s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !frame_address in Eq
by (destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz16d1.

Module Qz16d2.
Import Base Classical.
Import list.
Import panLang.
Import panSem.
Import Qz1257 Qz125c Qz1038 Qz1029 Qz1d0 Qz30f Qz1dd Qzf Qzfe8 SiteEm.

Definition checked_activation_arguments
(summary:funname->bool)(root:prog 64)(helpers:list funname)
(target:funname)(accept:list(exp 64)->bool):bool:=
let bodies:=root::map Qz125c.bodyof helpers in
forallb(fun b=>forallb(fun f=>summary f || memb f helpers)(callees b))bodies &&
forallb(fun b=>forallb accept(allcalls target b))bodies.

Local Lemma activation_in_checked_bodies {F}
summary root(start:state 64 F) helpers b entry p s:
code start=guest_table ->
(forall bd f,In bd(root::map Qz125c.bodyof helpers) ->
In f(callees bd) ->summary f=false ->In f helpers) ->
act summary root start b entry p s ->
In b(root::map Qz125c.bodyof helpers) /\ lreach b entry p s.
Proof.
intros Code Closed.
induction 1 as[q u Local|b0 en site x f args bd ls rt q u At IH Here Ordinary Enter Path].
- exact(conj(or_introl eq_refl)Local).
- destruct IH as(InBody & Local).
pose proof(path_code _ _ Code _ _ (act_reached summary _ _ _ _ _ _ At))as SiteCode.
pose proof(entry_body x f args bd ls rt SiteCode Enter)as ->.
split;[right;apply in_map|exact Path].
apply(Closed b0 f InBody);[|exact Ordinary].
exact(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Local) Here).
Qed.

Theorem activation_arguments_sound {F}
summary root(start:state 64 F) helpers target accept b entry p s args:
code start=guest_table ->
checked_activation_arguments summary root helpers target accept=true ->
act summary root start b entry p s ->
calls_here p target args ->accept args=true.
Proof.
intros Code Check Active Here.
unfold checked_activation_arguments in Check.
apply andb_true_iff in Check as(Edges & Sites).
assert(Closed:forall bd f,In bd(root::map Qz125c.bodyof helpers) ->
In f(callees bd) ->summary f=false ->In f helpers).
{ intros bd f Member Occurs Ordinary.
pose proof(proj1(forallb_forall _ _)Edges bd Member)as Body.
pose proof(proj1(forallb_forall _ _)Body f Occurs)as Allowed.
change(((summary f)||memb f helpers)=true)in Allowed.
rewrite Ordinary in Allowed;apply(memb_in _ _ Allowed). }
destruct(activation_in_checked_bodies summary root start helpers b entry p s Code Closed Active)
as(Checked & Local).
exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Sites b Checked)
args(allcalls_reach _ _ _ _ _ _ Local Here)).
Qed.

Definition checked_activation_calls
(summary:funname->bool)(root:prog 64)(helpers:list funname)
(allowed:funname->bool):bool:=
let bodies:=root::map Qz125c.bodyof helpers in
forallb(fun b=>forallb(fun f=>if summary f then allowed f else memb f helpers)(callees b))bodies.

Theorem activation_calls_sound {F}
summary root(start:state 64 F) helpers allowed b entry p s f args:
code start=guest_table ->
checked_activation_calls summary root helpers allowed=true ->
act summary root start b entry p s ->calls_here p f args ->summary f=true ->
allowed f=true.
Proof.
intros Code Check Active Here Summarized.
unfold checked_activation_calls in Check.
assert(Closed:forall bd g,In bd(root::map Qz125c.bodyof helpers) ->
In g(callees bd) ->summary g=false ->In g helpers).
{ intros bd g Member Occurs Ordinary.
pose proof(proj1(forallb_forall _ _)Check bd Member)as Body.
pose proof(proj1(forallb_forall _ _)Body g Occurs)as Allowed.
change((if summary g then allowed g else memb g helpers)=true)in Allowed.
rewrite Ordinary in Allowed;apply(memb_in _ _ Allowed). }
destruct(activation_in_checked_bodies summary root start helpers b entry p s Code Closed Active)
as(Checked & Local).
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Check b Checked)f
(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Local)Here))as Allowed.
change((if summary f then allowed f else memb f helpers)=true)in Allowed.
rewrite Summarized in Allowed;exact Allowed.
Qed.
End Qz16d2.

Module Qz16d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029 Qz125c Qz256 Qz255.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13bb.
Local Opaque guest_table guestAst evaluate dispatcher.
(* ripemd160_block(hp,blk) only writes rmd_x[0,128) (static, indexed by i<16 under the signed guard) and hp[0,40):
   every cell at or above both regions is kept. Same scheme as DivmnuKeep: reflected interval tracker for the
   activation, store-free closure (rmd_f, rmd_k, rmd_kp) for the callees. *)
Definition rb_body:=function_body guestFn_ripemd160_block.
Definition rb_stat:renv:=[(strlit "rmd_x",128)].
Definition rb_env:renv:=[(strlit "hp",40)].
Definition rbC:=map strlit["rmd_f";"rmd_k";"rmd_kp"].
Example rb_checked:itrk [] rb_stat [] rb_env [] rb_body=true /\
forallb(fun q=>match q with panLang.Store de _=>match ev_offset de with None=>true |_=>false end |StoreByte _ _=>false |_=>true end)(subs rb_body)=true /\
checked_writes rb_body=true /\keeps_key(strlit "rmd_x")(sallow(strlit "rmd_x"))rb_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rbC_ok:forallb(fun f=>memb f rbC)(callees rb_body)=true /\
forallb(fun g=>forallb(fun f=>memb f rbC)(callees(bodyof g)))rbC=true /\
forallb(fun g=>forallb nostore(subs(bodyof g)))rbC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem rmd_block_keeps {F}(en out:state 64 F) rv(h x addr:word 64):code en=guest_table ->
has_word en(strlit "hp")h ->FLOOKUP(globals en)(strlit "rmd_x")=Some(ValWord x) ->
w2n h+40<=w2n addr ->w2n x+128<=w2n addr ->
evaluate(rb_body,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr.
Proof.
intros C Hh Gx Bh Bx E.
pose proof(w2n_lt addr)as Ha;set(H:=w2n addr).
destruct rb_checked as(A & Syn & Chk & Kw).
assert(O:okH H rb_env en).
{ intros y c p[Eq|[]]L;injection Eq as <- <-;unfold has_word in Hh;rewrite Hh in L;injection L as <-;unfold H;lia. }
assert(Oi:iok [] en) by(intros y lo hi[]).
assert(Cl:forallb(entry_ok(strlit "rmd_x")(sallow(strlit "rmd_x")))(functions guestAst)=true)
by exact(stat_closed_g _ 128(or_intror(or_intror(or_intror(or_introl eq_refl))))).
assert(HG:forall p(y:state 64 F),lreach rb_body en p y ->okG H rb_stat y).
{ intros p y Ry g c p0[Eq|[]]L;injection Eq as <- <-.
rewrite(proj2(reached_keeps_key _ _ Cl rb_body en p y C Kw(lreach_reached _ _ _ _ Ry)))in L;rewrite Gx in L;injection L as <-;unfold H;lia. }
assert(RK:forall p(y:state 64 F),lreach rb_body en p y ->rok [] y) by(intros p y _ a b wa wb[]).
assert(So:sok [] en)by(intros y sh G;discriminate G).
destruct rbC_ok as(A1 & A2 & A3).
assert(Split:forall q0(u:state 64 F),reached rb_body en q0 u ->lreach rb_body en q0 u \/exists g,In g rbC /\In q0(subs(bodyof g))).
{ intros q0 u Ru;exact(reached_closure rb_body en rbC C
(fun f I=>memb_in f rbC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>memb_in f rbC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))q0 u Ru). }
assert(Lay:table_writes_separate rb_body en addr).
{ split.
- intros de dv0 s dst v Rs D V;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;cbn in K.
destruct(ev_offset de)eqn:Ko;[discriminate K|].
pose proof(itrk_store [] rb_stat H rb_body en ltac:(unfold H;change(dimword 64)with 18446744073709551616 in Ha|-*;lia)HG RK [] rb_env [] de dv0 s dst v A O Oi So L Ko D V)as Bd.
apply misses_below;unfold H in Bd;lia.
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
- intros de dv0 s dst Rs D;exfalso;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;discriminate K.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS. }
exact(run_memory_cell rb_body en addr C Lay(rb_body,en)(reached_root _ _)Chk _ out E).
Qed.
End Qz16d3.

Module Qz16d4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz22 Qzb1 Qz5cd Qz11.

Open Scope N_scope.
Local Opaque evaluate.

Definition hash_block_iteration f (args:list(exp 64)):prog 64:=
Seq(Call(Some(None,None))f args)
(Assign Local(strlit "i")(increment(strlit "i")(n2w 64))).

Definition hash_block_loop length_key f args:prog 64:=
While(Cmp NotLower(Var Local length_key)(increment(strlit "i")(n2w 64)))
(hash_block_iteration f args).

(* A block cursor stays a multiple of 64 even when the machine word wraps.
   If a length reaches the largest such word, the guard never becomes false. *)
Local Lemma hash_cursor_room j:
w2n(n2w(j*64):word 64)+64<=dimword 64.
Proof.
rewrite w2n_n2w.
change ((j*64)mod(288230376151711744*64)+64<=18446744073709551616).
rewrite N.Div0.mul_mod_distr_r.
pose proof(N.mod_lt j 288230376151711744 ltac:(discriminate));lia.
Qed.

Local Lemma hash_oversize_guard {F}(s:state 64 F) length_key len block:
has_word s length_key len ->has_word s(strlit "i")(n2w(block*64)) ->
dimword 64<=w2n len+64 ->
eval s(Cmp asm.NotLower(Var Local length_key)(increment(strlit "i")(n2w 64)))=Some(ValWord(n2w 1)).
Proof.
intros Len Cursor Big.
cbn[eval];rewrite(increment_eval _ _ _ _ Cursor),Len,word_add_n2w.
replace(block*64+64)with((block+1)*64)by lia.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n.
pose proof(hash_cursor_room(block+1))as CursorRange.
destruct(N.ltb_spec (w2n len) (w2n(n2w((block+1)*64):word 64)));[lia|reflexivity].
Qed.

Local Lemma hash_normal_iteration_indices {F}(s t:state 64 F) length_key f args len block:
length_key<>strlit "i" ->has_word s length_key len ->has_word s(strlit "i")(n2w(block*64)) ->
evaluate(hash_block_iteration f args,s)=(None,t) ->
has_word t length_key len /\has_word t(strlit "i")(n2w((block+1)*64)).
Proof.
intros Distinct Len Cursor Run.
destruct(seq_done _ _ _ _ Run)as(mid & Compression & Advance).
pose proof(discard_call_locals _ _ _ _ Compression)as Keep.
assert(AtCursor:has_word mid(strlit "i")(n2w(block*64))).
{ unfold has_word in *;rewrite Keep;exact Cursor. }
destruct(assignment_state _ _ _ _ Advance)as(index & Add & ->).
rewrite(increment_eval mid _ _ _ AtCursor),word_add_n2w in Add.
injection Add as <-.
replace(block*64+64)with((block+1)*64)by lia.
split;[|reflexivity].
unfold has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;destruct(decide _);congruence.
Qed.

Theorem returning_hash_blocks_length {F}(s t:state 64 F)length_key f args len block:
length_key<>strlit "i" ->has_word s length_key len ->has_word s(strlit "i")(n2w(block*64)) ->
evaluate(hash_block_loop length_key f args,s)=(None,t) ->w2n len+64<dimword 64.
Proof.
intros Distinct Len Cursor Run.
destruct(N.lt_ge_cases (w2n len+64) (dimword 64))as[Bound|Big];[exact Bound|exfalso].
remember(clock s)as fuel eqn:Rank;revert s Rank block Len Cursor Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros entry -> j Nw Iw Exit.
unfold hash_block_loop in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite(hash_oversize_guard entry length_key len j Nw Iw Big)in Exit;cbn [ValWord] in Exit.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Exit.
destruct(clock entry=?0)eqn:Tick in Exit;[discriminate Exit|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Exit.
destruct(evaluate((hash_block_iteration f args),dec_clock entry))as[[flow|]next]eqn:Step in Exit.
- pose proof(byte_flow_sound (hash_block_iteration f args) eq_refl _ _ _ Step)as Bad.
destruct flow;try discriminate Exit;contradiction.
- assert(Smaller:clock next<clock entry).
{ pose proof(evaluate_clock _ _ _ _ Step);cbn[clock dec_clock set_clock]in *;lia. }
destruct(hash_normal_iteration_indices (dec_clock entry) next length_key f args len j Distinct Nw Iw Step)
as(NextLength & NextCursor).
exact(IH (clock next) Smaller next eq_refl (j+1) NextLength NextCursor Exit).
Qed.
End Qz16d4.

Module Qz16d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz16d3 Qz665 Qz1d5 Qzb Qz11 Qzb42 Qz2c1 Qz99 Qz22 Qzc7 Qz5cd Qzfe5 Qzb1 Qz3b0 Qzd5 Qz355 Qz3d4 Qzfc9 Qz1256 Qz96 Qz257 Qz1259 Qz422.
Import Qz16d4.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Call effect of ripemd160 (protected Ast): every cell at or above rmd_h+40, rmd_x+128, rmd_pad+128 and out+20 is kept. *)
Definition rg k:exp 64:=Var Global(strlit k).
Definition rmd_step:=Seq(discard "ripemd160_block"[rg "rmd_h";Op asm.Add[loc "p";loc "i"]])(Assign Local(strlit "i")(increment(strlit "i")(n2w 64))).
Definition rmd_blocks:=While(Cmp asm.NotLower(loc "n")(increment(strlit "i")(n2w 64)))rmd_step.
Definition rmd_out_step:=Seq(discard "st_le32"[Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]];panLang.Load One(Op asm.Add[rg "rmd_h";Panop Mul[loc "i";Const(n2w 8)]])])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition rmd_out:=While(Cmp asm.Less(loc "i")(Const(n2w 5)))rmd_out_step.
Definition rmd_compress src:=discard "ripemd160_block"[rg "rmd_h";src].
Definition rmd_final:=Seq(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])
(Seq(rmd_compress(rg "rmd_pad"))(Seq(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(rmd_compress(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)
(Seq(Assign Local(strlit "i")(Const(n2w 0)))(Seq rmd_out(panLang.Return(Const(n2w 0))))))).
Definition rmd_tail:=Seq(discard "memzero"[rg "rmd_pad";Const(n2w 128)])(Seq(discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"])
(Seq(StoreByte(Op asm.Add[rg "rmd_pad";loc "rem"])(Const(n2w 128)))
(Dec(strlit "total")One(Const(n2w 64))(Seq(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)rmd_final)))).
Definition rmd_main:=Dec(strlit "i")One(Const(n2w 0))(Seq rmd_blocks(Dec(strlit "rem")One(Op asm.Sub[loc "n";loc "i"])rmd_tail)).
Example rmd_shape:exists c0 c1 c2 c3 c4,function_body guestFn_ripemd160=Seq(Store(rg "rmd_h")(Const c0))(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 8)])(Const c1))
(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 16)])(Const c2))(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 24)])(Const c3))
(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 32)])(Const c4))rmd_main)))).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.

Definition rmd_globals {F}(s:state 64 F)(h x pad:word 64):=
FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h) /\FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x) /\FLOOKUP(globals s)(strlit "rmd_pad")=Some(ValWord pad).
Definition keeps3(p:prog 64):bool:=keeps_key(strlit "rmd_h")(sallow(strlit "rmd_h"))p &&keeps_key(strlit "rmd_x")(sallow(strlit "rmd_x"))p &&
keeps_key(strlit "rmd_pad")(sallow(strlit "rmd_pad"))p.
Lemma keep3 {F} p(s t:state 64 F) r h x pad:code s=guest_table ->keeps3 p=true ->evaluate(p,s)=(r,t) ->rmd_globals s h x pad ->rmd_globals t h x pad.
Proof.
intros C K E(Gh & Gx & Gp);unfold keeps3 in K;repeat rewrite andb_true_iff in K;destruct K as((Kh & Kx) & Kp).
split;[|split].
- rewrite(run_keeps_key _ _(stat_closed_g _ 40(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))))(p,s)C Kh r t E);exact Gh.
- rewrite(run_keeps_key _ _(stat_closed_g _ 128(or_intror(or_intror(or_intror(or_introl eq_refl)))))(p,s)C Kx r t E);exact Gx.
- rewrite(run_keeps_key _ _(stat_closed_g _ 128(or_intror(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))))(p,s)C Kp r t E);exact Gp.
Qed.
Lemma init_store {F}(s t:state 64 F) e c rest ret p B:code s=guest_table ->eval s e=Some(ValWord p) ->w2n p+8<=B ->
evaluate(Seq(panLang.Store e(Const c))rest,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(rest,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\globals u=globals s /\code u=guest_table /\
forall a,B<=w2n a ->memory u a=memory s a.
Proof.
intros C Ev Fit E;destruct(returning_sequence(panLang.Store e(Const c))rest s t ret eq_refl E)as(u & St & R).
destruct(store_cell s u e(Const c)p St Ev ltac:(intros v V;cbn[eval]in V;injection V as <-;eauto))as(G & L & Cu & w & _ & _ & Other).
exists u;split;[exact R|split;[exact L|split;[exact G|split;[rewrite Cu;exact C|]]]].
intros a Ba;apply Other;intro Q;subst a;lia.
Qed.
Lemma add_const_eval {F}(s:state 64 F) g h c:eval s g=Some(ValWord h) ->eval s(Op asm.Add[g;Const c])=Some(ValWord(h+c)%w).
Proof. intro G;cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(h+(c+n2w 0))%w)=Some(ValWord(h+c)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Example rb_decl:FLOOKUP guest_table(strlit "ripemd160_block")=Some([(strlit "hp",One);(strlit "blk",One)],(rb_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rmd_compress_call {F}(s t:state 64 F)src h x:
code s=guest_table ->FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h) ->FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x) ->
evaluate(rmd_compress src,s)=(None,t) ->
locals t=locals s /\forall a:word 64,w2n h+40<=w2n a ->w2n x+128<=w2n a ->memory t a=memory s a.
Proof.
intros C Ph Px Run;split;[exact(discard_call_locals _ _ _ _ Run)|].
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
cbn[extra.OPT_MMAP eval rg]in Args;rewrite Ph in Args;destruct(eval s src)as[w|] in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,rb_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros a Bh Bx.
lazymatch type of B with evaluate(_,?en)=_=>exact(rmd_block_keeps en z val h x a C eq_refl Px Bh Bx B)end.
Qed.
Lemma rmd_guard_value {F}(s:state 64 F)n i:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
eval s(Cmp asm.NotLower(loc "n")(increment(strlit "i")(n2w 64)))=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;cbn[eval loc];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem rmd_completed_blocks {F}(s t:state 64 F)h x pad n i:
code s=guest_table ->rmd_globals s h x pad ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
evaluate(rmd_blocks,s)=(None,t) ->
exists j,has_word t(strlit "i")(n2w j) /\j<=n /\n-j<64 /\rmd_globals t h x pad /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\(forall a:word 64,w2n h+40<=w2n a ->w2n x+128<=w2n a ->memory t a=memory s a).
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C RG N I Le Bound E;unfold rmd_blocks in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(rmd_guard_value s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[exact RG|split;[auto|intros a _ _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(rmd_step,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(byte_flow_sound rmd_step eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(seq_done _ _ _ _ Row)as(v & Call & Inc).
destruct RG as(Gh & Gx & Gp).
destruct(rmd_compress_call(dec_clock s)v _ h x C Gh Gx Call)as(L & W).
assert(RGv:rmd_globals v h x pad) by exact(keep3(rmd_compress(Op asm.Add[loc "p";loc "i"]))(dec_clock s)v None h x pad C ltac:(vm_compute;reflexivity) Call(conj Gh(conj Gx Gp))).
assert(Iv:has_word v(strlit "i")(n2w i))by(unfold has_word;rewrite L;exact I).
destruct(assignment_state _ _ _ _ Inc)as(y & Add & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence || reflexivity).
assert(Iz:has_word next(strlit "i")(n2w(i+64)))by reflexivity.
destruct(IH(n-(i+64))ltac:(lia)next(i+64)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)RGv
ltac:(unfold has_word;rewrite Names by discriminate;exact N)Iz More Bound E)as(j & J & B & R & Gt & Keys & Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact Gt|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Bh Bx;exact(eq_trans(Wt a Bh Bx)(W a Bh Bx)).
Qed.
Lemma small_lt i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Theorem rmd_out_frame {F}(s t:state 64 F)o i:
code s=guest_table ->has_word s(strlit "out")o ->has_word s(strlit "i")(n2w i) ->i<=5 ->w2n o+20<=dimword 64 ->
evaluate(rmd_out,s)=(None,t) ->forall a:word 64,w2n o+20<=w2n a ->memory t a=memory s a.
Proof.
remember(5-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C O I Le Fit E.
assert(G:eval s(Cmp asm.Less(loc "i")(Const(n2w 5)))=Some(ValWord(if i<?5 then n2w 1 else n2w 0))).
{ cbn[eval loc];unfold has_word in I;rewrite I;cbn[asm.word_cmp ValWord];rewrite small_lt by lia;destruct(i<?5);reflexivity. }
unfold rmd_out in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(N.ltb_spec i 5)as[More|Done].
2:{ injection E as <-;intros a _;reflexivity. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(rmd_out_step,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(byte_flow_sound rmd_out_step eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(seq_done _ _ _ _ Row)as(v & Call & Inc).
assert(D:eval s(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)).
{ unfold has_word in O,I;cbn[eval loc extra.OPT_MMAP];rewrite O,I;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(W4:w2n(o+(n2w i*n2w 4))%w=w2n o+4*i).
{ assert(Mi:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd;rewrite wmul_small;rewrite ?Mi;change(w2n(n2w 4:word 64))with 4;try lia. }
destruct(scalar_writer_range _ _ _ _ _ little_word_decl ltac:(discriminate) st_le32_range F(dec_clock s)v _ _ _ C(D:eval(dec_clock s)(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)) ltac:(rewrite W4;lia) Call)as(L & Wv).
assert(Iv:has_word v(strlit "i")(n2w i))by(unfold has_word;rewrite L;exact I).
destruct(assignment_state _ _ _ _ Inc)as(y & Add & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))v)in *.
assert(On:has_word next(strlit "out")o) by(unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _) as[Q|_];[discriminate Q|exact O]).
pose proof(IH(5-(i+1))ltac:(lia)next(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)On eq_refl ltac:(lia)Fit E)as Wt.
intros a Ba;change(memory t a=memory s a);rewrite(Wt a Ba);change(memory v a=memory(dec_clock s)a);apply Wv;rewrite W4;lia.
Qed.
Definition rmd_above(a h x pad o:word 64):=w2n h+40<=w2n a /\w2n x+128<=w2n a /\w2n pad+128<=w2n a /\w2n o+20<=w2n a.
Example st64_decl:FLOOKUP guest_table(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le64,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rmd_final_frame {F}(s t:state 64 F)h x pad o total ret:
code s=guest_table ->rmd_globals s h x pad ->has_word s(strlit "total")(n2w total) ->has_word s(strlit "out")o ->
(total=64 \/total=128) ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(rmd_final,s)=(Some(panSem.Return ret),t) ->forall a,rmd_above a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Tot O Size PadFit OutFit Run a(Ah & Ax & Ap & Ao).
pose proof RG as(Gh & Gx & Gp).
destruct(returning_sequence(discard "st_le64" _)_ s t ret eq_refl Run)as(u & St & R).
assert(D:eval s(Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)])=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold has_word in Tot;cbn[eval extra.OPT_MMAP loc rg];rewrite Gp,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply frame_slot_offset;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(scalar_writer_range _ _ _ _ _ st64_decl ltac:(discriminate) st_le64_range F s u _ _ _ C D ltac:(rewrite P;lia) St)as(Lu & Wu).
assert(RGu:rmd_globals u h x pad) by exact(keep3(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])
s u None h x pad C ltac:(vm_compute;reflexivity) St RG).
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
destruct(returning_sequence(rmd_compress(rg "rmd_pad"))_ u t ret eq_refl R)as(v & First & More).
destruct(rmd_compress_call u v _ h x Cu(proj1 RGu)(proj1(proj2 RGu))First)as(Lv & Wv).
assert(RGv:rmd_globals v h x pad) by exact(keep3(rmd_compress(rg "rmd_pad"))u v None h x pad Cu ltac:(vm_compute;reflexivity) First RGu).
assert(Cv:code v=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
destruct(returning_sequence(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(rmd_compress(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)_ v t ret eq_refl More)
as(z & Second & Tail).
assert(SF:locals z=locals v /\code z=guest_table /\memory z a=memory v a).
{ destruct(if_or_skip _ _ _ _ Second)as[(w & _ & _ & Call)| ->];[|split;[reflexivity|split;[exact Cv|reflexivity]]].
destruct(rmd_compress_call v z _ h x Cv(proj1 RGv)(proj1(proj2 RGv))Call)as(Lz & Wz).
split;[exact Lz|split;[rewrite(evaluate_code_invariant _ _ _ _ Call);exact Cv|exact(Wz a Ah Ax)]]. }
destruct SF as(Lz & Cz & Wz).
destruct(returning_sequence(Assign Local(strlit "i")(Const(n2w 0)))_ z t ret eq_refl Tail)as(y & As & Tail2).
destruct(assignment_state _ _ _ _ As)as(val & Ev & ->);cbn[eval]in Ev;injection Ev as <-.
destruct(Qzc7.seq_return_after rmd_out _ _ t ret(fun x0 y0 v0 X=>byte_flow_sound rmd_out eq_refl x0 y0 _ X)Tail2)as(w & Out & Ret).
assert(Oy:has_word(set_var(strlit "i")(ValWord(n2w 0))z)(strlit "out")o).
{ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Q|_];[discriminate Q|].
rewrite Lz,Lv,Lu;exact O. }
pose proof(rmd_out_frame(set_var(strlit "i")(ValWord(n2w 0))z)w o 0 Cz Oy eq_refl ltac:(lia) OutFit Out a Ao)as Ww.
rewrite(return_zero_state _ _ _ Ret);change(memory w a=memory s a);rewrite Ww;change(memory z a=memory s a);rewrite Wz,(Wv a Ah Ax).
apply Wu;rewrite P;lia.
Qed.
Lemma rmd_tail_frame {F}(s t:state 64 F)h x pad o r ret:
code s=guest_table ->rmd_globals s h x pad ->has_word s(strlit "rem")(n2w r) ->r<64 ->has_word s(strlit "out")o ->
w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(rmd_tail,s)=(Some(panSem.Return ret),t) ->forall a,rmd_above a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Rem Small O PadFit OutFit E a Ab.
pose proof RG as(Gh & Gx & Gp).
destruct(returning_sequence(discard "memzero" _)_ s t ret eq_refl E)as(u & Zero & R).
destruct(dynamic_clear_range s u(rg "rmd_pad")(Const(n2w 128))pad 128 C Gp eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Zero)as(Lu & Gu & Wu).
set(copy:=discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(returning_sequence copy _ u t ret eq_refl R)as(v & Copy & R2).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact C).
assert(RGu:rmd_globals u h x pad)by(unfold rmd_globals;rewrite Gu;exact RG).
assert(Pu:eval u(rg "rmd_pad")=Some(ValWord pad))by exact(proj2(proj2 RGu)).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w r)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w r)));rewrite Lu;exact Rem).
pose proof(Qz422.copy_call_range u v(rg "rmd_pad")(Op asm.Add[loc "p";loc "i"])(loc "rem")pad r Cu Pu Ru ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy)as Wv.
assert(RGv:rmd_globals v h x pad) by exact(keep3 copy u v None h x pad Cu ltac:(vm_compute;reflexivity) Copy RGu).
pose proof(discard_call_locals _ _ _ _ Copy)as Lv.
assert(Cv:code v=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
destruct(after_byte_store _ _ _ _ _ _ R2)as(z & Tag & R3).
assert(TagAddr:eval v(Op asm.Add[rg "rmd_pad";loc "rem"])=Some(ValWord(pad+n2w r)%w)).
{ cbn[eval extra.OPT_MMAP rg loc];rewrite(proj2(proj2 RGv));change(FLOOKUP(locals v)(strlit "rem"))with(FLOOKUP(locals v)(strlit "rem"));rewrite Lv,Lu,Rem.
change(Some(ValWord(pad+(n2w r+n2w 0))%w)=Some(ValWord(pad+n2w r)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w r)%w=w2n pad+r)by(apply frame_slot_offset;lia).
destruct(byte_write_range _(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia) Tag)as(Lz & Gz & Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value & fin & [= <-] & R4 & ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(returning_sequence(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)rmd_final head fin ret eq_refl R4)as(q & Test & End).
assert(Tested:exists total,(total=64 \/total=128) /\has_word q(strlit "total")(n2w total) /\globals q=globals z /\memory q=memory z /\has_word q(strlit "out")o).
{ destruct(if_or_skip _ _ _ _ Test)as[(w & _ & _ & A)| ->].
- destruct(assignment_state _ _ _ _ A)as(y & [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total & Sz & Tq & Gq & Mq & Oq).
assert(Cq:code q=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Tag);exact Cv).
assert(RGq:rmd_globals q h x pad)by(unfold rmd_globals;rewrite Gq,Gz;exact RGv).
pose proof(rmd_final_frame q fin h x pad o total ret Cq RGq Tq Oq Sz PadFit OutFit End a Ab)as Wf.
destruct Ab as(_ & _ & Ap & _).
change(memory fin a=memory s a);rewrite Wf,Mq.
rewrite Wz by lia;rewrite Wv by lia;apply Wu;lia.
Qed.
Theorem ripemd160_frame {F}(s t:state 64 F)h x pad o n ret:
code s=guest_table ->rmd_globals s h x pad ->has_word s(strlit "out")o ->has_word s(strlit "n")(n2w n) ->n<dimword 64 ->
w2n h+40<=dimword 64 ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(function_body guestFn_ripemd160,s)=(Some(panSem.Return ret),t) ->forall a,rmd_above a h x pad o ->memory t a=memory s a.
Proof.
intros C RG O N Width HFit PadFit OutFit E a Ab.
pose proof RG as(Gh & Gx & Gp).
destruct rmd_shape as(c0 & c1 & c2 & c3 & c4 & Sh);rewrite Sh in E.
pose proof Ab as(Ah & _ & _ & _).
assert(Wk:forall k,k+8<=40 ->w2n(h+n2w k)%w=w2n h+k) by(intros k K;apply frame_slot_offset;lia).
destruct(init_store s _(rg "rmd_h")_ _ _ h(w2n h+40)C(Gh:eval s(rg "rmd_h")=Some(ValWord h))ltac:(lia) E)as(u1 & E1 & L1 & G1 & C1 & W1).
destruct(init_store u1 _ _ _ _ _ _(w2n h+40)C1(add_const_eval u1(rg "rmd_h")h(n2w 8)ltac:(change(FLOOKUP(globals u1)(strlit "rmd_h")=Some(ValWord h));rewrite G1;exact Gh))
ltac:(rewrite(Wk 8)by lia;lia) E1)as(u2 & E2 & L2 & G2 & C2 & W2).
destruct(init_store u2 _ _ _ _ _ _(w2n h+40)C2(add_const_eval u2(rg "rmd_h")h(n2w 16)ltac:(change(FLOOKUP(globals u2)(strlit "rmd_h")=Some(ValWord h));rewrite G2,G1;exact Gh))
ltac:(rewrite(Wk 16)by lia;lia) E2)as(u3 & E3 & L3 & G3 & C3 & W3).
destruct(init_store u3 _ _ _ _ _ _(w2n h+40)C3(add_const_eval u3(rg "rmd_h")h(n2w 24)ltac:(change(FLOOKUP(globals u3)(strlit "rmd_h")=Some(ValWord h));rewrite G3,G2,G1;exact Gh))
ltac:(rewrite(Wk 24)by lia;lia) E3)as(u4 & E4 & L4 & G4 & C4 & W4).
destruct(init_store u4 _ _ _ _ _ _(w2n h+40)C4(add_const_eval u4(rg "rmd_h")h(n2w 32)ltac:(change(FLOOKUP(globals u4)(strlit "rmd_h")=Some(ValWord h));rewrite G4,G3,G2,G1;exact Gh))
ltac:(rewrite(Wk 32)by lia;lia) E4)as(u5 & E5 & L5 & G5 & C5 & W5).
assert(RG5:rmd_globals u5 h x pad) by(unfold rmd_globals;rewrite G5,G4,G3,G2,G1;exact RG).
assert(Lk:forall k,FLOOKUP(locals u5)k=FLOOKUP(locals s)k) by(intro k;rewrite L5,L4,L3,L2,L1;reflexivity).
assert(M5:memory u5 a=memory s a) by(rewrite W5,W4,W3,W2,W1 by lia;reflexivity).
unfold rmd_main in E5.
destruct(returned_decl _ _ _ _ _ _ _ E5)as(v0 & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qzc7.seq_return_after rmd_blocks _ head fin ret(fun x0 y v X=>byte_flow_sound rmd_blocks eq_refl x0 y _ X)Phase)as(z & Blocks & After).
assert(Nh:has_word head(strlit "n")(n2w n))by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Q|_];[discriminate Q|];rewrite Lk;exact N).
pose proof(returning_hash_blocks_length head z (strlit "n")(strlit "ripemd160_block")
[rg "rmd_h";Op asm.Add[loc "p";loc "i"]](n2w n)0 ltac:(discriminate) Nh eq_refl Blocks)as Small.
rewrite w2n_n2w,N.mod_small in Small by exact Width.
destruct(rmd_completed_blocks head z h x pad n 0 C5 RG5 Nh eq_refl ltac:(lia) Small Blocks)as(j & Iz & Le & R & RGz & Keys & Wz).
assert(Nz:has_word z(strlit "n")(n2w n))by(unfold has_word;rewrite Keys by discriminate;exact Nh).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value & last & V & Body & ->).
unfold has_word in Iz,Nz;cbn[eval extra.OPT_MMAP loc]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;
rewrite <-n2w_sub in V by lia;injection V as <-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Ob:has_word b(strlit "out")o).
{ unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Q|_];[discriminate Q|].
rewrite Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Q|_];[discriminate Q|];rewrite Lk;exact O. }
assert(Cz:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Blocks);exact C5).
pose proof(rmd_tail_frame b last h x pad o(n-j)ret Cz RGz eq_refl R Ob PadFit OutFit Body a Ab)as Wt.
destruct Ab as(_ & Ax & _ & _).
change(memory last a=memory s a);rewrite Wt;change(memory z a=memory s a);rewrite Wz by lia;exact M5.
Qed.
End Qz16d5.

Module Qz16d6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz377 Qz16d5 Qz1d0 Qz15.

Theorem reached_ripe_workspace input ctxt initial k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)p s ->
exists h x pad,rmd_globals s h x pad.
Proof.
intros Decls Visit.
assert(Installed:forall key,declared_word key false guestAst=true ->global_word s key).
{ intros key Check;apply(reached_global_word _ _ _ _ key Visit).
change(global_word initial key).
eapply(install_word key guestAst _ initial false);[discriminate|exact Decls|exact Check]. }
destruct(Installed(strlit "rmd_h")ltac:(vm_compute;reflexivity))as(h & H).
destruct(Installed(strlit "rmd_x")ltac:(vm_compute;reflexivity))as(x & X).
destruct(Installed(strlit "rmd_pad")ltac:(vm_compute;reflexivity))as(pad & Pad).
exists h,x,pad;exact(conj H(conj X Pad)).
Qed.
End Qz16d6.

Module Qz16d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz16d4 Qzb44 Qzb40 Qz7c Qzb43 Qzd Qzb Qz11 Qzc7 Qz99 Qz5cd Qz2c1.

Open Scope N_scope.
Local Opaque evaluate.

Theorem returning_sha256_length {F}(s t:state 64 F) len ret:
has_word s(strlit "len")len ->
evaluate(function_body guestFn_sha256,s)=(Some(panSem.Return ret),t) ->
w2n len+64<dimword 64.
Proof.
intros Len Run.
destruct(returning_sequence sha_init_call _ s t ret eq_refl Run)as(u & Init & Rest).
pose proof(discard_call_locals _ _ _ _ Init)as CallerLocals.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(value & done & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qzc7.seq_return_after sha_blocks _ head done ret
(fun x y v E=>byte_flow_sound sha_blocks eq_refl x y _ E)Phase)as(end_blocks & Blocks & _).
assert(LenAtHead:has_word head(strlit "len")len).
{ unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,CallerLocals;exact Len. }
exact(returning_hash_blocks_length head end_blocks (strlit "len") (strlit "sha256_block")
[Var Global(strlit "sha_st");hash_ptr] len 0 ltac:(discriminate) LenAtHead eq_refl Blocks).
Qed.
End Qz16d7.

Module ShaEffect.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz16c5 Qzb45 Qzb42 Qzb44 Qz45e Qz13c1 Qz2ef Qzcc5 Qz1e Qz16d7.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Checked call effect of the summarized sha256 under the batch-3 roots: given the fixed SHA startup globals
   (FixedShaGlobals: sha_st=sha_state_address, sha_pad=sha_pad_address),
   every cell at or above H is unchanged by the call (Sha256Frame.sha256_frame, with out+32<=H checked at the site). *)
Example sha_below_scratch:w2n sha_state_address+64<=scratchStart /\w2n sha_pad_address+128<=scratchStart.
Proof. vm_compute;split;discriminate. Qed.
Example sha_keys:forallb(fun r=>keeps_key(strlit "sha_st")(sallow(strlit "sha_pad"))(bodyof r) &&keeps_key(strlit "sha_pad")(sallow(strlit "sha_pad"))(bodyof r))closed3=true /\
forallb(entry_ok(strlit "sha_st")(sallow(strlit "sha_pad")))(functions guestAst)=true /\
forallb(entry_ok(strlit "sha_pad")(sallow(strlit "sha_pad")))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sha_params:FLOOKUP guest_table(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_sha256,One)).
Proof. vm_compute;reflexivity. Qed.
Section ShaEffect.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
(* Startup: the fixed SHA buffers (installed by sha256_init). *)
Hypothesis ShaStart:sha_globals start sha_state_address sha_pad_address.
Theorem closed3_sha256_effect b0 e0 p(s:state 64 F) args bd ls rt ret(t:state 64 F):
act isW3(bodyof r)start b0 e0 p s ->calls_here p(strlit "sha256")args ->Qz1d0.entry_call s(strlit "sha256")args bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros A Here En Run.
pose proof(act_reached isW3 _ _ _ _ _ _ A) as Rp.
pose proof(path_code _ _ C _ _ Rp) as Cs.
pose proof(entry_sok _ _ _ _ _ _ Cs En) as So.
destruct(closed3_wcall r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl) as(rs & Req & Rooms).
destruct sha_keys as(K & Cl1 & Cl2);rewrite forallb_forall in K;pose proof(K r Ir) as Kr;apply andb_true_iff in Kr as(K1 & K2).
pose proof(proj2(reached_keeps_key _ _ Cl1 _ start _ _ C K1 Rp)) as G1.
pose proof(proj2(reached_keeps_key _ _ Cl2 _ start _ _ C K2 Rp)) as G2.
destruct En as(vs & Args & L & Cl).
destruct args as[|src[|len[|dst[|x rest]]]];cbn in Req;try discriminate Req.
injection Req as <-.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s src) as[vsrc|] eqn:Es;[|discriminate Args].
destruct(eval s len) as[vlen|] eqn:El;[|discriminate Args].
destruct(eval s dst) as[vdst|] eqn:Ed;[|discriminate Args].
injection Args as <-.
rewrite Cs in L;destruct(point_dispatch _ _ _ _ sha_params _ _ _ _ L) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Lk:FLOOKUP(locals en)(strlit "len")=Some vlen /\FLOOKUP(locals en)(strlit "out")=Some vdst).
{ unfold en;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Lk as(Llen & Lout).
assert(Word1:forall x v,sget(params(strlit "sha256"))x=Some One ->FLOOKUP(locals en)x=Some v ->exists w,v=ValWord w).
{ intros x v G Lx;destruct(So x One G) as(v' & Lx' & Sh);rewrite Lx in Lx';injection Lx' as <-.
destruct v as[[w]|vs'|nm fs];[exists w;reflexivity|cbn in Sh;discriminate Sh|cbn in Sh;discriminate Sh]. }
destruct(Word1(strlit "len")vlen ltac:(vm_compute;reflexivity)Llen) as(wl & ->).
destruct(Word1(strlit "out")vdst ltac:(vm_compute;reflexivity)Lout) as(o & ->).
pose proof(Rooms dst 32 o(or_introl eq_refl)Ed) as Ro.
assert(Ms:mapped s) by exact(path_mapped _ _ _ _ Mst Rp).
assert(Men:mapped en) by(destruct Ms as(Cm & Dm);split;[exact Cm|exact Dm]).
assert(Gen:sha_globals en sha_state_address sha_pad_address).
{ destruct ShaStart as(S1 & S2);split;[change(FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord sha_state_address));rewrite G1;exact S1|
change(FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord sha_pad_address));rewrite G2;exact S2]. }
assert(Hl:has_word en(strlit "len")(n2w(w2n wl))) by(unfold has_word;rewrite n2w_w2n;exact Llen).
assert(ActualLen:has_word en(strlit "len")wl) by exact Llen.
pose proof(returning_sha256_length en t wl ret ActualLen Run)as LB.
destruct sha_below_scratch as(Bs & Bp).
destruct(sha256_frame en t sha_state_address sha_pad_address o(w2n wl)ret Men Gen Lout Hl LB ltac:(lia) ltac:(lia) ltac:(lia) Run) as(Gt & Mt).
split;[exact Gt|].
intros a Ha;change(memory s a)with(memory en a);apply Mt.
split;[|split];right;lia.
Qed.
End ShaEffect.
End ShaEffect.

Module RmdEffect.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz16c5 Qz16d5 ShaEffect Qz13c1 Qz2ef Qzcc5 Qz1e.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Checked call effect of the summarized ripemd160 under the batch-3 roots: every cell at or above H is unchanged
   (RmdFrame.ripemd160_frame; rmd_h 40, rmd_x 128, rmd_pad 128 rooms from okG statT, out+20<=H from closed3_wcall). *)
Example rmd_params:FLOOKUP guest_table(strlit "ripemd160")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_ripemd160,One)).
Proof. vm_compute;reflexivity. Qed.
Section RmdEffect.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
(* Startup: the RIPEMD-160 statics are installed (ripemd160_init: rmd_x 128, rmd_h 40, rmd_pad 128). *)
Hypothesis RmdStart:exists h x pad,rmd_globals start h x pad.
Theorem closed3_ripemd160_effect b0 e0 p(s:state 64 F) args bd ls rt ret(t:state 64 F):
act isW3(bodyof r)start b0 e0 p s ->calls_here p(strlit "ripemd160")args ->Qz1d0.entry_call s(strlit "ripemd160")args bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros A Here En Run.
pose proof(act_reached isW3 _ _ _ _ _ _ A) as Rp.
pose proof(path_code _ _ C _ _ Rp) as Cs.
pose proof(entry_sok _ _ _ _ _ _ Cs En) as So.
destruct(closed3_wcall r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl) as(rs & Req & Rooms).
pose proof(okG_reached H(bodyof r)start C(c3_keeps r Ir)Start _ _ Rp) as G.
pose proof(c3_keeps r Ir) as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(Keep:forall k c,In(k,c)statT ->FLOOKUP(globals s)k=FLOOKUP(globals start)k).
{ intros k c I;exact(proj2(reached_keeps_key _ _(stat_closed_g k c I)_ start _ _ C(K(k,c)I)Rp)). }
destruct RmdStart as(h & x & pad & Gh & Gx & Gp).
assert(Sh:FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h)) by(rewrite(Keep(strlit "rmd_h")40 ltac:(cbn;tauto));exact Gh).
assert(Sx:FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x)) by(rewrite(Keep(strlit "rmd_x")128 ltac:(cbn;tauto));exact Gx).
assert(Sp:FLOOKUP(globals s)(strlit "rmd_pad")=Some(ValWord pad)) by(rewrite(Keep(strlit "rmd_pad")128 ltac:(cbn;tauto));exact Gp).
pose proof(G(strlit "rmd_h")40 h ltac:(cbn;tauto) Sh) as Rh.
pose proof(G(strlit "rmd_x")128 x ltac:(cbn;tauto) Sx) as Rx.
pose proof(G(strlit "rmd_pad")128 pad ltac:(cbn;tauto) Sp) as Rpd.
destruct En as(vs & Args & L & Cl).
destruct args as[|src[|len[|dst[|x0 rest]]]];cbn in Req;try discriminate Req.
injection Req as <-.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s src) as[vsrc|] eqn:Es;[|discriminate Args].
destruct(eval s len) as[vlen|] eqn:El;[|discriminate Args].
destruct(eval s dst) as[vdst|] eqn:Ed;[|discriminate Args].
injection Args as <-.
rewrite Cs in L;destruct(point_dispatch _ _ _ _ rmd_params _ _ _ _ L) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Lk:FLOOKUP(locals en)(strlit "n")=Some vlen /\FLOOKUP(locals en)(strlit "out")=Some vdst).
{ unfold en;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Lk as(Llen & Lout).
assert(Word1:forall y v,sget(params(strlit "ripemd160"))y=Some One ->FLOOKUP(locals en)y=Some v ->exists w,v=ValWord w).
{ intros y v Gy Ly;destruct(So y One Gy) as(v' & Ly' & Shp);rewrite Ly in Ly';injection Ly' as <-.
destruct v as[[w]|vs'|nm fs];[exists w;reflexivity|cbn in Shp;discriminate Shp|cbn in Shp;discriminate Shp]. }
destruct(Word1(strlit "n")vlen ltac:(vm_compute;reflexivity)Llen) as(wl & ->).
destruct(Word1(strlit "out")vdst ltac:(vm_compute;reflexivity)Lout) as(o & ->).
pose proof(Rooms dst 20 o(or_introl eq_refl)Ed) as Ro.
assert(Hl:has_word en(strlit "n")(n2w(w2n wl))) by(unfold has_word;rewrite n2w_w2n;exact Llen).
assert(RGen:rmd_globals en h x pad) by(split;[exact Sh|split;[exact Sx|exact Sp]]).
intros a Ha;change(memory s a)with(memory en a).
apply(ripemd160_frame en t h x pad o(w2n wl)ret Cs RGen Lout Hl (w2n_lt wl) ltac:(lia) ltac:(lia) ltac:(lia) Run).
split;[|split;[|split]];lia.
Qed.
End RmdEffect.
End RmdEffect.

Module Qz16da.
Import Base Classical.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16af Qz16b1 Qz16b0 Qz13ba Qz16c5 Qz16d6 Qz16d5 RmdEffect ShaEffect Qzb42 Qzb45 Qz45e Qz1257 Qz1259 Qz125c Qz1d0 Qz30f Qz15 Qz1e Qzf Qz9b Qz1a0 Qz3c6 Qz1265 Qz255 Qz1dd.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem initialized_precompile_entry_layout input ctxt initial k site caller r args root ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
portable_precompile r=true ->calls_here site r args ->Qz1d0.entry_call caller r args root ls rt ->
let en:=set_locals ls(dec_clock caller)in
mapped en /\okG scratchStart statT en /\sha_globals en sha_state_address sha_pad_address /\
(exists h x pad,rmd_globals en h x pad) /\
(forall y sh args0 tail s,reached root en(DecCall y sh(strlit "alloc")args0 tail)s ->
exists hp,heap_ptr_at s hp /\w2n hp<=scratchStart).
Proof.
intros Decls Visit Name Here Enter.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(installed_precompile_caller_workspaces input ctxt initial k site caller Decls Visit Mark)
as(Map & Rooms & Sha).
pose proof(reached_ripe_workspace input ctxt initial k site caller Decls Visit)as Rmd.
pose proof(initialized_precompile_heap_anchor input ctxt initial k site caller Decls Visit Mark)as Heap.
pose proof(Qz125c.entry_body caller r args root ls rt (proj1 Map) Enter)as Root;subst root.
set(en:=set_locals ls(dec_clock caller)).
change(mapped en)in Map;change(okG scratchStart statT en)in Rooms.
change(sha_globals en sha_state_address sha_pad_address)in Sha.
change(exists h x pad,rmd_globals en h x pad)in Rmd.
refine(conj Map(conj Rooms(conj Sha(conj Rmd _)))).
intros y sh arguments tail s At.
destruct(reached_precompile_heap_fits en s r (w2n sponge_frontier)y sh arguments tail
Name (proj1 Map) Heap At)as(hp & Ptr & _ & Upper).
exists hp;exact(conj Ptr Upper).
Qed.

Local Lemma batch3_portable r:In r closed3 ->portable_precompile r=true.
Proof.
cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End Qz16da.

Module Qz16db.
Import Qz16d1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16c8 Qz16c6 Qz13ba Qz16c5 Qz1257 Qz16be LinRel Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz136 Qz16ce Qz95a Qz959 Qz502 Qz16da Qz7a0 Qz98b Qz1d0 Qz30f Qz1dd Qzf Qzd Qz15 Qz1e Qzfe8 SiteEm Qz16af Qzb Qz1259.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition modular_helpers f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:
checked_activation_calls isWR (Qz13ba.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable:portable_precompile mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl:
FLOOKUP guest_table(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:
FLOOKUP guest_table(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:
FLOOKUP guest_table(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:
FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rS].
Local Opaque guest_table.

Local Lemma evaluated_nth {A B}(f:A->option B) xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room {F}(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
prel_holds scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length {A B}(f:A->option B) xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length {F}(s:state 64 F) f params (vs:list(panSem.v 64)) body ls rt rt0:
code s=guest_table ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(rel_len _ _ Shape).
Qed.

Local Lemma entered_arguments_length {F}(s:state 64 F) f args body ls rt params rt0:
code s=guest_table ->Qz1d0.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") _ _ ls rt r
Code buffer_quiet Enter Run Flow)as(ret & ->).
pose proof scratch_word as Narrow.
destruct(buffer_read_range (set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room (vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame {F}(a:word 64):Prop:=
forall(s:state 64 F) args vs body ls rt,
code s=guest_table ->
Qz1d0.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_observed input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz1d0.entry_call caller mR args(Qz13ba.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
invocation_cell_post a caller(Qz13ba.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word;lia).
refine(portable_precompile_observed_cell isWR caller mR args _ ls rt ev a Code modular_portable Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts (fun g=>memb g rS) statT retsR prelR prrR rrelR scratchStart
(Qz13ba.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz13ba.bodyof mR)en rS
modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(closed7_wcall scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run a).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev Code modular_portable Entry Active
_ _ AtSite)as Current.
exact(standard_helper_observed_cell s (strlit "charge_gas") actual bd als art ev a [] Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(closed7_divmnu scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qz16db.

Module Qz16dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qz1257 Qz165e Qz1694 Qz1692 Qz1695 Qz16a0 Qz16a5 Qz1693 Qz16a1 Qz16a4 Qz16a6 Qz257 Qz16a7 Qzb45 Qz45e Qzb42 Qz428 Qz16a8 Qz16a9 Qz16aa.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1053 Qz255 Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6.
Import Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7.
Import Qz2e8 Qz2d0 Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160.
Import Qz133 Qz1dd Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a.
Import Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec.
Import RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1.
Import Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c.
Import Qzefe Qz957 Qzfef Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa.
Import Qzef9 Qz956 CoreSites3 Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028.
Import Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a.
Import Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1.
Import Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz1255 Qz1256 Qz5d7 Qz463 Qz633 Qzc8c.
Import Qz432 Qz168e Qz348 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6 Qz30a Qz5d8.
Import Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852 Qz98a Qz862.
Import Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4 Qzd23 Qzff6.
Import Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e Qz342 Qz26.
Import Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3 Qz7f2.
Import Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4 Qzff9 Qz7ca.
Import Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad Qz7d1 Qz7f7.
Import Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0 Qz1009.
Import Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5 Qz1007 Qzffa.
Import Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb Qz1d8 Qz2d4.
Import Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869.
Import Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qz327 Qzfb9.
Import Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz769 Qz1019.
Import Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6 Qz4b5 Qz168c.
Import Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab Qzcef Qzd78.
Import Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27 Qz157e Qz1150.
Import Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b Qz157d Qz156d.
Import Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532 Qz1508 Qzdf8.
Import Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e Qz84d Qz848.
Import Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48 Qzb49 Qzb33.
Import Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462 Qz9e1.
Import Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637.
Import Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e.
Import Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6.
Import Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0.
Import Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qz208 Qzce8.
Import Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b.
Import Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69 Qzd6c Qzc42.
Import Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465 Qz309 Qz1ee.
Import Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580 Qz15b3 Qze76.
Import extra.
Import finite_map alist.
Import Qz16ab Qz16af Qz16b1 Qz45d Qz16b0 Qz45c Qze Qz16ae Qz1259 Qz7a6 Qz20e Qz12.
Import Qz45a Qzed Qz3d7 Qz429.
Import Qz16b2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* ParamSpecH with the sha state (sha_st) specs of sha256_state_init and sha256_block added; the
   scratch parameter class over hstat: hstat plus the static hash states keccak_st (200 bytes)
   and sha_st (64 bytes), both fixed below sponge_frontier at every process_message call
   (pm_call_hash_buffers). The spec table adds keccak_f1600 and keccak_absorb_block, whose state
   parameter keccak256 binds to keccak_st. *)




Section H2Pairs.
Let stat:=hstat.
Fixpoint h2pairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>h2pairs se env ix a ++ h2pairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>h2pairs se env ix a ++ h2pairs se env ix b
| While g b=>h2pairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>h2pairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>h2pairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>h2pairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End H2Pairs.












(* At the actual process_message call: hstat from startup, the hash states and bs; the scratch arena ordered at every
   reached scratch_alloc call in the run (scratchStart <= frame_mem_ptr <= scratch_ptr <= scratchEnd). *)
End Qz16dc.

Module Qz16dd.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Definition recovery_word_writer f:=existsb(fun n=>bool_decide(f=strlit n))
["tx_encode_generic";"keccak256";"secp256k1_recover"].
Definition recovery_word_boundary f:=bool_decide(f=strlit "trap_with") ||recovery_word_writer f.
Example public_recovery_writers_checked:
effect_body loop_control (fun _ _=>false)(returning_tree recovery_word_boundary 16)public_key_routine=true.
Proof. vm_compute;reflexivity. Qed.
Theorem public_recovery_word {F}(en z:state 64 F) a rv:
code en=guest_table ->returning_cell_calls public_key_routine en a recovery_word_writer ->
evaluate(public_key_routine,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros C Calls Run;assert(Front:returning_cell_calls public_key_routine en a recovery_word_boundary).
{ intros f vs p ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[Trap|Remaining].
- apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look (function_body guestFn_trap_with).
exact(f_equal(fun m=>m a)(trap_memory u t _ Body)).
- exact(Calls _ _ _ _ _ Remaining Look _ _ _ At Body). }
exact(checked_normal_effect_body _ en a C loop_control (fun _ _=>false)
(returning_tree recovery_word_boundary 16) (returning_tree_sound _ _ en a C Front 16)
(loop_control_cell _ en a) ltac:(intros;discriminate) _ public_recovery_writers_checked _ _ _ (reached_root _ _) Run Logic.I).
Qed.
End Qz16dd.

Module Qz16de.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8e Qza1 Qz163 Qz640 Qz1e Qzcc3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcc4.
Import Qzcc5.
Import Qz102c.
Import Qz102d Qz1d1 Qz1d0 Qz311 Qz102e.
Import Qz102f Qz427 Qz1030 Qz429 Qz2c1 Qz3da Qzc7 Qz137 Qz1db Qz3d4 Qz209 Qz1e3 Qz171 Qz9b.
Definition mul2:=function_body guestFn_ec_mul2.
Definition sum_work:=match mul2 with Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))))))=>q|_=>Skip end.
Definition loop_mark (p:prog 64):=match p with Seq (While _ _) _=>true|_=>false end.
Definition mul_finish:=Seq multiplication_loop (Seq address_release (panLang.Return(Const(n2w 0)))).
Lemma sum_loop_path:prefix_target loop_mark [multiplication_target;strlit "mark"] sum_work=Some mul_finish.
Proof. vm_compute;reflexivity. Qed.
Lemma sum_writes:lower_prefix loop_mark (strlit "sum") 5 sum_work=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sum_work_frame {F} (s t:state 64 F) sum out mark ret:
mapped s ->has_word s(strlit "sum")sum ->has_word s multiplication_target out ->
has_word s(strlit "mark")mark -> w2n out+95<dimword 64 ->w2n sum+95<dimword 64 ->
evaluate(sum_work,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n sum ->w2n a<w2n out ->memory t a=memory s a.
Proof.
intros M Sum Out Mark Fo Fs E a S O.
destruct(checked_prefix_path _ _ _ _ sum_loop_path _ _ _ _ _ (reached_root _ s) E)
as (u & last & Path & Site & Slots & End).
pose proof(lower_prefix_sound _ _ _ _ _ _ _ Path sum_writes sum M Sum Fs a S) as Start.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as (orig & Total & Same).
rewrite E in Total;injection Total as <-.
assert(Mu:mapped u) by (split;[rewrite(reached_code _ _ _ _ Site);apply M|rewrite(reached_domain _ _ _ _ Site);apply M]).
assert(Ou:has_word u multiplication_target out) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Out).
assert(Marku:has_word u(strlit "mark")mark) by (unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact Mark).
destruct(seq_return_after multiplication_loop _ u last ret (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros x H;discriminate H) multiplication_loop eq_refl) End) as (v & Loop & Tail).
pose proof(multiplication_loop_frame u v out None Mu Ou Fo Loop a O) as Mid.
assert(Mv:has_word v(strlit "mark")mark) by (unfold has_word;rewrite(framed_sound (strlit "mark") multiplication_loop eq_refl _ _ _ Loop Logic.I);exact Marku).
destruct(returning_sequence address_release _ v last ret eq_refl Tail) as (z & Release & R).
destruct(release_mark_call v z mark (eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 Mu)) Mv Release) as (_ & Z).
destruct(encoding_return z last (Const(n2w 0)) (n2w 0) ret eq_refl R) as (-> & ->).
change(memory_globals t) with (memory t, globals t) in Same;pose proof(f_equal (fun x=>fst x a) Same) as Final;change(memory t a=memory z a) in Final;rewrite Final;rewrite Z,Mid;exact Start.
Qed.

Theorem marked_multiplication_frame {F} (s t:state 64 F) hp out ret :
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->has_word s multiplication_target out ->w2n out+95<dimword 64 ->
evaluate(marked_buffer(strlit "sum") 96 sum_work,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n out ->w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros M Hp Hi Out Fit E a Ao Ah.
destruct(marked_scope_domain s t (strlit "sum") 96 sum_work hp ret (proj1 M) Hp Hi ltac:(discriminate) eq_refl E)
as (u & last & Run & Cu & Mark & Sum & Mu & Gu & Room & End & Slots & Gt & Mt & Du).
assert(Map:mapped u) by (split;[exact Cu|rewrite Du;apply M]).
assert(Ou:has_word u multiplication_target out) by (unfold has_word;rewrite Slots by discriminate;exact Out).
rewrite Mt,(sum_work_frame u last hp out hp ret Map Sum Ou Mark Fit ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) Run a Ah Ao),Mu;reflexivity.
Qed.
End Qz16de.

Module Qz16df.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qz16de Qz163 Qz8e Qzcc3 Qz102c Qz102d Qz258 ProtectedGlobal Qzb Qz1e Qzb0 Qz427 Qz9b Qza1.
Definition multiplication_before_sum(p:prog 64):=forall F(s t:state 64 F) hp out ret a,
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s multiplication_target out ->w2n out+95<dimword 64 ->w2n a<w2n hp ->w2n a<w2n out ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma multiplication_after_sum: multiplication_before_sum(marked_buffer(strlit "sum")96 sum_work).
Proof. intros F s t hp out ret a M H Hi O Fo L1 L2 E;exact(marked_multiplication_frame s t hp out ret M H Hi O Fo E a L2 L1). Qed.
Lemma multiplication_pure_binding key sh f args body:key<>multiplication_target ->arithmetic_function 7 f=true ->
multiplication_before_sum body ->multiplication_before_sum(DecCall key sh f args body).
Proof.
intros Ne Checked Continue F s t hp out ret a M H Hi O Fo L1 L2 E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & A & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
pose proof(arithmetic_functions_sound 7 f Checked _ _ _ _ Look (set_locals ls(dec_clock s)) mid _ (proj1 M) Call)as Data.
lazymatch type of Rest with evaluate(_,?u)=_=>set(bound:=u)in * end.
assert(Ob:has_word bound multiplication_target out).
{ unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact O. }
assert(Hb:FLOOKUP(globals bound)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp));rewrite(f_equal snd Data:globals mid=globals s);exact H).
change(memory last a=memory s a);rewrite(Continue F bound last hp out ret a (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Hb Hi Ob Fo L1 L2 Rest);exact(f_equal(fun g=>fst g a)Data).
Qed.
Lemma multiplication_prefix_sequence p q:point_or_pure multiplication_target 7 p=true ->
Qz8e.framed multiplication_target p=true ->
call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")7)p=true ->
multiplication_before_sum q ->multiplication_before_sum(Seq p q).
Proof.
intros Checked Local Heap Next F s t hp out ret a M H Hi O Fo L1 L2 E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Part.
- injection E as -> <-;exact(point_or_pure_sound _ _ _ Checked s mid out _ M O Fo Part a L2).
- pose proof(point_or_pure_sound _ _ _ Checked s mid out _ M O Fo Part a L2)as Keep.
assert(Om:has_word mid multiplication_target out)by(unfold has_word;rewrite(framed_sound _ _ Local _ _ _ Part Logic.I);exact O).
assert(Hm:FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))by(rewrite(full_globals_sound _ _ (@preserves_key_sound F _ 7) _ Heap _ _ _ (proj1 M) Part);exact H).
rewrite(Next F mid t hp out ret a (mapped_preserved _ _ _ _ Part M) Hm Hi Om Fo L1 L2 E);exact Keep.
Qed.
Theorem full_multiplication_frame:multiplication_before_sum mul2.
Proof.
repeat first[apply multiplication_after_sum|apply multiplication_prefix_sequence;[vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|]|
apply multiplication_pure_binding;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qz16df.

Module Qz16e0.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Definition curve_writes f:=existsb(fun n=>bool_decide(f=strlit n))["secp256k1_decompress_r";"ec_mul2";"ec_to_affine";"u256_to_be32";"fn_mul";"trap_with"].
Example curve_writes_checked:effect_body loop_control(fun _ _=>false)(returning_tree curve_writes 19)(function_body guestFn_secp256k1_recover)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz102d Qz16df Qz16de Qzcc5 Qz1031 Qzcba Qz1de Qz1e Qz2ef Qzb Qz9b Qz1e3.
Definition curve_recovery:=function_body guestFn_secp256k1_recover.
Definition curve_output_regions {F}(en:state 64 F) (a:word64):=
(forall u,reached curve_recovery en (function_body guestFn_secp256k1_decompress_r)u ->
exists b,has_word u(strlit "out")b /\w2n a<w2n b /\w2n b+95<dimword 64) /\
(forall u,reached curve_recovery en mul2 u ->exists hp b,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\
w2n hp<=w2n heap_limit /\has_word u(strlit "out")b /\w2n b+95<dimword 64 /\w2n a<w2n hp /\w2n a<w2n b) /\
(forall u,reached curve_recovery en (function_body guestFn_ec_to_affine)u ->
exists b,has_word u(strlit "pt")b /\w2n a<w2n b /\w2n b+95<dimword 64) /\
(forall u,reached curve_recovery en be32_emitter u ->exists b,has_word u(strlit "out")b /\w2n a+8<=w2n b /\w2n b+32<=dimword 64).
Theorem curve_recovery_from_product {F}(en z:state 64 F) a rv:
mapped en ->returning_cell_calls curve_recovery en a (fun f=>bool_decide(f=strlit "fn_mul")) ->
curve_output_regions en a ->evaluate(curve_recovery,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Product (D & Mul & Aff & Emit) Run.
assert(Front:returning_cell_calls curve_recovery en a curve_writes).
{ intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold curve_writes in Ok;apply existsb_exists in Ok as(n & In & Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_secp256k1_decompress_r);destruct(D _ At)as(b & Hb & Low & Fit).
exact(decompress_frame u t b _ Mu Hb Fit Body a Low).
- lookup_merge_table_body Look (function_body guestFn_ec_mul2);destruct(Mul _ At)as(hp & b & Hp & Hi & Out & Fit & L1 & L2).
exact(full_multiplication_frame F u t hp b v a Mu Hp Hi Out Fit L1 L2 Body).
- lookup_merge_table_body Look (function_body guestFn_ec_to_affine);destruct(Aff _ At)as(b & Hb & Low & Fit).
exact(ec_to_affine_frame u t b _ Mu Hb Fit Body a Low).
- lookup_merge_table_body Look (function_body guestFn_u256_to_be32);destruct(Emit _ At)as(b & Hb & Low & Fit).
exact(emitted_word_frame u t b v Mu Hb Fit Body a Low).
- exact(Product (strlit "fn_mul") vs p ls rt eq_refl Look _ _ _ At Body).
- lookup_merge_table_body Look (function_body guestFn_trap_with);exact(f_equal(fun m=>m a)(trap_memory u t _ Body)). }
exact(checked_normal_effect_body _ en a (proj1 M) loop_control (fun _ _=>false)
(returning_tree curve_writes 19)(returning_tree_sound _ _ en a (proj1 M) Front 19)(loop_control_cell _ en a)
ltac:(intros;discriminate) _ curve_writes_checked _ _ _ (reached_root _ _) Run Logic.I).
Qed.
End Qz16e0.

Module Qz16e1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz77 Qzc Qzb Qzf Qz90 Qz8f Qz108 Qzfc Qz16 Qzf6 Qz6f Qzd Qz1e Qz25 Qzf7 Qzeb.
Open Scope N_scope.

Import asm.
Import Qz17 Qz109 Qz10a Qz8e Qz8c Qzb1.
Import Qz10b Qz32d Qz2ef Qz119 Qz145 Qzad Qz104.
Import Qz4c2 Qz2ee Qz2c9.
Local Opaque evaluate.
Import Qzcd5 Qzcd7 Qzcd6 Qzcd8 Qzcd9 Qzc23.
Import Qzcda Qz4c3 Qz5cd Qzc24.
Definition wide_count_guard_window key(g:exp 64):(N*N):=match g with
|Cmp asm.Lower (panLang.Const z)(Var Local k)=>if decide(z=n2w 0 /\k=key)then(1,16)else(0,16)
|Cmp asm.Lower (Var Local k)(Var Local bound)=>if decide(k=key /\(bound=strlit "m" \/bound=strlit "n"))then(0,15)else(0,16)
|_ =>(0,16) end.
Lemma wide_divider_guard_limits {F}(s:state 64 F)key m n lo hi g w:
w2n m<=16 ->w2n n<=16 ->hi<=16 ->divider_counter_state key m n lo hi s ->
eval s g=Some(ValWord w) ->w<>n2w 0 ->
let '(l,h):=wide_count_guard_window key g in divider_counter_state key m n (N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H (C & Mm & Nn & R) G Nz.
assert(Default:divider_counter_state key m n (N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold wide_count_guard_window;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as <-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U);
cbn[eval]in G;rewrite A in G;rewrite Mm in G || rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;
lazymatch type of G with context[(w2n a <? ?v)%N]=>destruct(N.ltb_spec (w2n a) v)end;[lia|injection G as <-;contradiction].
Qed.

Lemma wide_counter_from_length {F} key m n l h k:
(k=strlit "m" \/k=strlit "n") ->w2n m<=16 ->w2n n<=16 ->@counter_rhs_ok F key m n l h (Var Local k).
Proof. intros[-> | ->] M N s w (_ & Mm & Nn & _) E;cbn[eval]in E;rewrite Mm in E || rewrite Nn in E;injection E as <-;lia. Qed.
Lemma wide_counter_subtract_digit {F} key m n l h k:
((k=key /\0<l /\h<=16) \/(k=strlit "m" /\1<=w2n m<=16) \/(k=strlit "n" /\1<=w2n n<=16)) ->
@counter_rhs_ok F key m n l h (Op asm.Sub [Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w (_ & M & Nn & K) E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> & L & H)|[(-> & L)|(-> & L)]].
- destruct(K a A);lia.
- change(has_word s(strlit "m")a)in A;unfold has_word in M,A;rewrite M in A;injection A as <-;lia.
- change(has_word s(strlit "n")a)in A;unfold has_word in Nn,A;rewrite Nn in A;injection A as <-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma wide_counter_division_passes {F} key m n l h:
1<=w2n n ->w2n n<=w2n m<=16 ->@counter_rhs_ok F key m n l h Qz4c3.count_expr.
Proof.
intros Pos MN s w (_ & M & Nn & _) E;change(eval s(Op asm.Add [Op asm.Sub [Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma wide_counter_while g b l h:w2n m<=16 ->w2n n<=16 ->h<=16 ->ordinary_with_bytes b=true ->
Aud b (fst(wide_count_guard_window key g))(snd(wide_count_guard_window key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply finish_counter_audit;refine(audit_strengthen (While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16) _ _ _);[intros s P;exact(widen_counter key m n l h s Cap P)|intros;assumption|].
eapply audit_while with(T:=St(fst(wide_count_guard_window key g))(snd(wide_count_guard_window key g)));[|exact O|].
- intros s w H G Nz;pose proof(wide_divider_guard_limits s key m n 0 16 g w M N (N.le_refl _) H G Nz)as On.
destruct(wide_count_guard_window key g)as[lo hi];cbn[fst snd]in *;destruct On as(C & Mm & Nn & Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(counter_post_wide key m n b (fst(wide_count_guard_window key g))(snd(wide_count_guard_window key g)) s);[|exact Q].
unfold wide_count_guard_window;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;
destruct g2;try reflexivity;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.

Ltac wide_divider_assignment:=
first[apply counter_constant_zero
|apply wide_counter_from_length;[left;reflexivity|lia|lia]
|apply wide_counter_from_length;[right;reflexivity|lia|lia]
|apply wide_counter_subtract_digit;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]]
|apply counter_next_digit;closed_nat_range
|apply wide_counter_division_passes;lia].
Ltac wide_divider_audit_step:=
first[solve[apply counter_unchanged;vm_compute;reflexivity]
|apply counter_store;closed_nat_range
|apply counter_assign;[discriminate|discriminate|wide_divider_assignment]
|apply counter_sequence;[closed_nat_range| |]
|apply counter_if;[closed_nat_range| |]
|apply wide_counter_while;[lia|lia|closed_nat_range|vm_compute;reflexivity|]
|apply counter_decl_self;[discriminate|discriminate|closed_nat_range|wide_divider_assignment|]
|apply counter_decl_other;[discriminate|discriminate|discriminate|closed_nat_range|]
|apply counter_bind_read;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem wide_divider_index_audited {F} m n:2<=w2n n<=w2n m ->w2n m<=16 ->
counter_audit (F:=F)(strlit "i")m n (function_body guestFn_divmnu) 0 16 /\
counter_audit (F:=F)(strlit "j")m n (function_body guestFn_divmnu) 0 16.
Proof.
intros Low Cap;split;cbn[function_body guestFn_divmnu body];repeat wide_divider_audit_step.
Qed.
End Qz16e1.

Module Qz16e2.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Import Parameters.
Import Qz428 Qz45c Qz45a Qzed Qzaf Qz9b Qz1e Qzd Qz1d1 Qz2c1 Qz1e2 Qz11 Qzc7.
Import Qzb Qz45d Qzb0 Qz3d7 Qz429 Qz3c6 Qzd5 Qz422.

Import Qzc4 Qz9c Qz311 Qz3d4 Qz209 Qz3da Qz2ed Qz90 Qz8f Qz1d6 Qz8a.
Import Qz1e3 Qzcc2 Qz2ee Qzcc5.
Import Qzcc6.
Import Qz1d4 Qz351 Qz509 Qz34e.
Import Qzccb Qz15 Qzf.
Import Qzccc.
Import Qzccf Qzcce Qz96 Qz163 Qz4c4.
Import Qz8e Qzcd0 Qz1e0 Qz1df Qz5cd.
Import Qzcd1 Qz99.
Import Qzcd2 Qzcca Qzcc9 Qzcc7 Qzcc8.
Import Qz2ef.
Import Qzcd3.
Import Qzcd4.
Import Qzcd5 Qzcd6 Qzcda Qzcdb Qzcdc Qz7a5 Qz257 Qz797 Qz798.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcd0 Qzcd1 Qzcd2 Qzcd4 Qzcdd Qzcde Qz16e1.
Definition long_product_divisor_frame {F} root(s:state 64 F) q r addr:=forall en out ret m n,
reached root s (function_body guestFn_divmnu) en ->has_word en(strlit "q")q ->has_word en(strlit "r")r ->
has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n<=w2n m ->w2n n<=8 /\w2n m<=16 ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem product_divider_call_above {F}(s t:state 64 F) q r m n addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "mm")m ->has_word s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached divide_call s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(divide_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0) by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn divide_call) in Bad;cbn [divide_call evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn [division_args List.map local_arg OPT_MMAP eval] in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u")) as[inp|] eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v")) as[den|] eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
assert(E:Qz1d0.entry_call s(strlit "divmnu")division_args pc ls rt) by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn [division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(S:has_word en(strlit "q")q /\has_word en(strlit "r")r /\has_word en(strlit "m")m /\has_word en(strlit "n")n)
by(unfold en,has_word;cbn [div_params set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec (w2n n) 1) as[One|Many].
- assert(Eq:n=n2w 1) by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(single_digit_workspace_frame en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.

Theorem product_workspace_division_tail {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n<=w2n m ->w2n m<=16 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(returning_sequence reset_i _ s t ret eq_refl Run) as(a & Reset & Rest).
assert(L1:division_tail_layout a q r m n) by(eapply(unaffected_division_slots reset_i s a q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) reset_i eq_refl s a _ (proj1 M) Reset) as Ga.
assert(Ma:mapped a) by exact(mapped_preserved _ _ _ _ Reset M).
destruct(returning_clear (strlit "r") 8 _ a t r addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1(proj2 L1)) Rroom Rest) as(b & Clear & Body & W).
assert(L2:division_tail_layout b q r m n) by(eapply(unaffected_division_slots clear_r a b q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2) as(Qb & Rb & Mb & Nb);pose proof(mapped_preserved _ _ _ _ Clear Ma) as MapB.
destruct(returning_sequence divide_call finish_digits b t ret eq_refl Body) as(v & Divide & Finish).
assert(Reach:reached division_tail s divide_call b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(product_divider_call_above b v q r m n addr (proj1 MapB) Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv (reached_trans _ _ _ _ _ _ Reach R)) Divide) as D.
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) finish_digits ltac:(vm_compute;reflexivity) v t _ (eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB)) Finish) as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.

Theorem product_scanned_division_frame {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite scan_blocks in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Lh:division_tail_layout h q r m n) by(unfold h,division_tail_layout,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(returning_clear (strlit "q") 16 _ h last q addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1 Lh) Qroom Body) as(g & Clear & GE & ClearMem).
assert(Lg:division_tail_layout g q r m n) by(eapply(unaffected_division_slots clear_q h g q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(mapped_preserved _ h g _ Clear M) as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last)) in GE.
rewrite(evaluate_eqn(Seq _ _)) in GE;cbn [evaluate_body] in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g)) as[[exit|]u] eqn:Guard.
- injection GE as -> ->;pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) shorter ltac:(vm_compute;reflexivity) g last _ (proj1 Mg) Guard) as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(shorter_falls g u m n (conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg))))) Guard) as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite scan_blocks;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(product_workspace_division_tail g last q r m n addr ret Mg Lg (conj Pos Le) Cap ltac:(lia) Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv (reached_trans _ _ _ _ _ _ Reach R) Q Rem Mm Nn);lia || assumption.
Qed.

Theorem product_division_header_frame {F}(s t:state 64 F) q r v u m addr ret:
mapped s ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "v")v ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->
long_product_divisor_frame order_header s q r addr ->evaluate(order_header,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(returning_sequence pack_digits scan_pair s t ret eq_refl Run) as(a & Pack & Pair).
destruct(packed_denominator_frame s a v addr (proj1 M) V Nz Vroom Pack) as(Mem & i & digit & I & Dom & Cell & Nonzero).
pose proof(discard_call_locals _ _ _ _ Pack) as La;pose proof(mapped_preserved _ _ _ _ Pack M) as Ma.
assert(Va:has_word a(strlit "v")v) by(unfold has_word;rewrite La;exact V).
destruct(scanned_length_binding a t "n" "v" (panLang.Const(n2w 8)) _ v (n2w 8) ret (proj1 Ma) Va eq_refl Pair) as(n & mid & z & Nbound & Mg & Positive & Nsite & Tail & End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero);change(w2n n<=8)in Nbound.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
assert(Mb:mapped b) by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:has_word b(strlit "m")m /\has_word b(strlit "u")u) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm & Bu).
destruct(scanned_length_binding b z "mm" "u" (local_arg "m") scan_suffix u m ret (proj1 Mb) Bu Bm Tail) as(mm & mid2 & last & Mbound & Mg2 & _ & Msite & End2 & Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en) in * end.
assert(MapC:mapped c) by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:division_tail_layout c q r mm n) by(unfold division_tail_layout,c,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached order_header s scan_suffix c) by(eapply reached_trans;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(product_scanned_division_frame c last q r mm n addr ret MapC Lc ltac:(lia) ltac:(lia) Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R) Qe Re Me Ne B ltac:(split;lia)).
- exact End2.
Qed.

Theorem product_long_divider_workspace {F}(s:state 64 F)ws addr:
mapped s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
long_product_divisor_frame Qz2ee.scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length (Ncap & Cap) Run.
set(div:=function_body guestFn_divmnu)in *.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Stable:keeps_key workspace_key post_workspace_function div=true)by reflexivity.
assert(We:FLOOKUP(globals en)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked Qz2ee.scan_body s div en (proj1 M) eq_refl At));exact W. }
pose proof(divider_empty_temporaries s en (proj1 M) At)as Fresh.
assert(Free:forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->forall cap,slot_below en key cap).
{ intros key In bound w H;unfold has_word in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->
forall a e u,reached div en (panLang.Store a e)u ->slot_below u key(w2n ws+off)).
{ intros key off Choices;apply(bounded_pointer_stores en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+ intros w H;unfold has_word in Q,H;rewrite Q in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ intros w H;unfold has_word in R,H;rewrite R in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ apply Free;simpl;auto.
+ apply Free;simpl;auto. }
destruct(wide_divider_index_audited (F:=F) m n Length Cap)as(I & J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en (panLang.Store a e)u ->divider_counter_state k m n 0 16 u).
{ intros k K;assert(S:divider_counter_state k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto) 16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(typed_division_frame en out (w2n ws) addr (Some(panSem.Return ret)) C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _ (or_introl eq_refl) _ _ _ Site)as(_ & Mu & Nu & Ui).
unfold division_limits,division_variables in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as <-;exact(Ptrs _ _ (or_introl(conj eq_refl eq_refl)) _ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_introl(conj eq_refl eq_refl))) _ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as <-;unfold has_word in H,Nu;rewrite Nu in H;injection H as <-;cbn[relative_bound fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as <-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as <-;exact(proj2(proj2(proj2(proj2(Idx _ (or_intror eq_refl) _ _ _ Site))) _ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as <-;unfold has_word in H,Mu;rewrite Mu in H;injection H as <-;cbn[relative_bound fst snd];lia|discriminate Bound].
Qed.

Theorem product_digit_wrapper_region {F}(s t:state 64 F) ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=16 ->w2n ws+640<=w2n addr ->
long_product_divisor_frame scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm (j & limb & J & Read & Nz) Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(q & z & Q & T1 & ->).
change(eval s(workspace_address 216)=Some q) in Q;rewrite(workspace_address_eval s ws 216 W) in Q;injection Q as <-.
destruct(returned_decl _ _ _ _ _ _ _ T1) as(r & z2 & Rr & T2 & ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(workspace_address 352)=Some r) in Rr;rewrite(workspace_address_eval st ws 352 W) in Rr end;injection Rr as <-.
destruct(returned_decl _ _ _ _ _ _ _ T2) as(v & z3 & Pv & T3 & ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(workspace_address 560)=Some v) in Pv;rewrite(workspace_address_eval st ws 560 W) in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Reach:reached scan_body s order_header h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(workspace_address_eval s ws 216 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 352 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 560 W)|reflexivity]]. }
assert(Slots:has_word h(strlit "q")(ws+n2w 216)%w /\has_word h(strlit "r")(ws+n2w 352)%w /\has_word h(strlit "v")(ws+n2w 560)%w /\has_word h(strlit "u")u /\has_word h(strlit "m")m /\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d")) by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh & Rh & Vh & Uh & Mh & D).
assert(Nh:divisor_nonzero h(strlit "d")) by(exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr) as Fit.
eapply(product_division_header_frame h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite frame_slot_offset by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.

Corollary packed_product_preserves_word {F}(s t:state 64 F) ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=16 ->w2n ws+640<=w2n addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Ws U Len D Cap Room Run;apply(product_digit_wrapper_region s t ws u m addr ret M Ws U Len D Cap Room);
[exact(product_long_divider_workspace s ws addr M Ws Room)|exact Run].
Qed.
End Qz16e2.

Module Qz16e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzbfb Qzbfa Qz9ab Qz3d5 Qzbfc Qzbfd Qz1e2 Qz351 Qz509 Qz310 Qz33f Qz34e Qz1d6 Qz1d0 Qz15 Qz2ef Qzb Qz1e Qzf Qzd Qz1a0 Qz99.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition encoder_descriptor_mark(p:prog 64):=match p with
|Seq(Store _ (RField 0(Var Local k)))(Seq(Store _ (RField 1(Var Local j))) _)=>bool_decide(k=strlit "enc") && bool_decide(j=strlit "enc")
|_=>false end.
Example encoder_record_route:unique_route[seq_second;seq_second;binding_tail]encoder_descriptor_mark tx_body after_transaction_encoding.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma global_balance_record {F}(s t:state 64 F) base stop hp:
initialized_tx_record s base stop hp ->evaluate(set_balance_index,s)=(None,t) ->initialized_tx_record t base stop hp.
Proof.
intros R Write;unfold set_balance_index in Write;rewrite evaluate_eqn in Write;cbn [evaluate_body] in Write.
destruct(eval s _) as[idx|] in Write;[|discriminate Write];destruct(is_valid_value _ _ _ _) in Write;[injection Write as <-|discriminate Write].
pose proof R as(_ & Ptr & _ & Limit & _).
apply(initialized_record_transfer s _ _ _ hp hp R eq_refl);[cbn [set_kvar set_global set_globals globals];try rewrite FLOOKUP_UPDATE;reflexivity|unfold heap_ptr_at;cbn [set_kvar set_global set_globals globals];try rewrite FLOOKUP_UPDATE;exact Ptr|lia|intros;reflexivity].
Qed.

Lemma installed_pair_binding {F} mark k f args b (s u:state 64 F):
unique_route[binding_tail]mark (DecCall k (Comb[One;One]) f args b)b ->code s=guest_table ->
child_run(DecCall k (Comb[One;One]) f args b)s b u ->
exists bytes len,FLOOKUP(locals u)k=Some(panSem.RStruct[ValWord bytes;ValWord len]).
Proof.
intros (((Decl & _) & _) & Tail) C Edge;inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
pose proof(marked_call_origin (path_mark [] mark) no_origin Decl _ _ _ _ _ _ C E (unique_mark _ _ _ _ Tail)) as Bad;discriminate Bad end.
- match goal with Sh:shape_of ?v=Comb[One;One] |- _=>destruct(Qz1d6.shaped_pair v Sh) as(bytes & len & ->) end.
exists bytes,len;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.

Theorem reached_encoded_record {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start after_transaction_encoding u ->
(exists base stop hp,initialized_tx_record u base stop hp) /\exists bytes len,FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord bytes;ValWord len]).
Proof.
intros Map Base Site.
destruct(recover_route _ _ _ _ start u encoder_record_route (proj1 Map) Site) as(s & Tx & q & z & [= <-] & E1 & q2 & enc & [= <-] & E2 & q3 & out_ & [= <-] & E3 & _ & <-).
assert(First:evaluate(start_fresh,s)=(None,z)) by(inversion E1;subst;assumption).
assert(Index:evaluate(set_balance_index,z)=(None,enc)) by(inversion E2;subst;assumption).
assert(FreshAt:reached Qz15.entry_call start fresh_tx_call s) by(eapply reached_child;[exact Tx|rewrite setup_shape;apply seq_left_run]).
destruct(reached_fresh_tx_records start s z Map Base FreshAt First) as(base & stop & Ts & Ptr & Al & R & Rows).
assert(Init:initialized_tx_record z base stop stop) by(split;[exact Ts|split;[exact Ptr|split;[lia|split;[lia|exact Rows]]]]).
pose proof(global_balance_record z enc _ _ _ Init Index) as Ready.
assert(Me:mapped enc) by(exact(mapped_preserved _ _ _ _ Index (mapped_preserved _ _ _ _ First (path_mapped _ _ _ _ Map Tx)))).
split;[|exact(installed_pair_binding encoder_descriptor_mark _ _ _ _ enc out_ (proj2(proj2 encoder_record_route)) (proj1 Me) E3)].
destruct(installed_binding_edge [] encoder_descriptor_mark _ _ _ _ _ after_transaction_encoding enc out_ (proj2(proj2 encoder_record_route)) (proj1 Me) E3) as(pc & ls & rt & v & last & (vs & A & L & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_transaction")=Some([(strlit "tx",One)],(function_body guestFn_encode_transaction,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L) as ->.
destruct(encoded_tx_record (set_locals ls(dec_clock enc)) last base stop stop v Me Ready Run) as(next & Keep).
exists base,stop,next;exact Keep.
Qed.
End Qz16e3.

Module Qz16e4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzbfe Qz16e3 Qz102e Qz4b6 Qz50a Qz1d1 Qz1e2 Qza1 Qzbfb Qzbfd Qzbfc Qz3d5 Qz351 Qz1d0 Qz15 Qzb Qz96 Qz1a0 Qz12c Qz9b Qzd7 Qz99 Qz9c Qz3be Qz2ef Qz1e Qzf Qzd.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Definition sender_alloc_origin(p:prog 64):=match p with DecCall k _ f _ (Seq(panLang.Call _ h _) _)=>
bool_decide(k=strlit "sender")&&bool_decide(f=strlit "alloc")&&bool_decide(h=strlit "recover_sender_with_chain_id")|_=>false end.
End Qz16e4.

Module Qz16e5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzbfe Qz16e3 Qz102e Qz4b6 Qz50a Qz1d1 Qz1e2 Qza1 Qzbfb Qzbfd Qzbfc Qz3d5 Qz351 Qz1d0 Qz15 Qzb Qz96 Qz1a0 Qz12c Qz9b Qzd7 Qz99 Qz9c Qz3be Qz2ef Qz1e Qzf Qzd.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Import Qz16e4 Qz509 Qzb0 Qz9b Qz2e9 Qzc7.
Definition recovery_prefix_mark(p:prog 64):=match p with Seq(panLang.Call _ f _) _=>bool_decide(f=strlit "recover_sender_with_chain_id")|_=>false end.
Example recovery_sender_route:unique_route[binding_tail]recovery_prefix_mark sender_allocation sender_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz16e5.

Module Qz16e6.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz30f Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Definition before_digit_output_calls(f:funname):=before_database_calls f ||bool_decide(f=strlit "u256_ws_init").
Example digit_output_init_exclusion:
forallb(excluded_entry alloc_output_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_digit_output_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->alloc_output_mark(Seq a b)=false ->excludes_site alloc_output_mark before_digit_output_calls a=true ->alloc_output_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ digit_output_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem output_record_digit_workspace {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
alloc_output_mark p=true ->reached Qz15.entry_call s p u ->
exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)workspace_key=Some(ValWord ws)) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_output_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_output_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_output_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_digit_output_record (discard "ssz_init" []) _ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_digit_output_record (discard "mpt_init" []) _ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_digit_output_record workspace_start _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e)) by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a M Base Mem) Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split;[intros q t R;exact(Stable q t (reached_trans _ _ _ _ _ _ T6 R))|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed & _).
refine(runtime_heap_floor after_workspace f (w2n ws+640) Cf _ alloc_output_mark (proj2 output_record_floor_checks)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qz16e6.

Module Qz16e7.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz16dd Qz16e0 Qz3d6 Qzbfc Qzaf Qz1e Qz2ef Qz647 Qz424 Qz428 Qz11 Qz422 Qz3c6 Qzb Qz1e3.
Import Qz16e2 Qzcca Qz2ee Qz1df Qz96 Qzcba Qz1de Qz1dd Qz7f7 Qz9f3.
Definition scalar_product:=function_body guestFn_fn_mul.
Definition product_writer(f:funname):=bool_decide(f=strlit "u256_to_digits") ||(bool_decide(f=strlit "digits_divmod")||bool_decide(f=strlit "trap_with")).
Example scalar_product_writers_checked:effect_body loop_control(fun _ _=>false)(returning_tree product_writer 12)scalar_product=true.
Proof. vm_compute;reflexivity. Qed.
Definition product_operands {F}(en:state 64 F) (ws:word64):=
(forall u,reached scalar_product en (function_body guestFn_u256_to_digits)u ->
exists p,has_word u(strlit "p")p /\w2n p+64<=w2n ws+640) /\
(forall u,reached scalar_product en Qz2ee.scan_body u ->exists buf m,
FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\has_word u(strlit "u")buf /\has_word u(strlit "m")m /\
divisor_nonzero u(strlit "d") /\w2n m<=16).
Theorem scalar_product_word {F}(en z:state 64 F) ws a rv:
mapped en ->w2n ws+640<=w2n a ->product_operands en ws ->
evaluate(scalar_product,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound (Pack & Dig) Run.
assert(Front:returning_cell_calls scalar_product en a product_writer).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look (function_body guestFn_u256_to_digits).
destruct(Pack _ At)as(p & Ptr & Fit).
apply(fixed_stores_sound _ _ _ digit_offsets u t p a (Some(panSem.Return v)) Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look (function_body guestFn_trap_with);exact(f_equal(fun mem=>mem a)(trap_memory u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look (function_body guestFn_digits_divmod).
destruct(Dig _ At)as(buf & m & W & U & L & N & Cap).
exact(packed_product_preserves_word u t ws buf m a v (path_mapped _ _ _ _ M At) W U L N Cap Bound Body). }
exact(checked_normal_effect_body _ en a (proj1 M) loop_control (fun _ _=>false)
(returning_tree product_writer 12)(returning_tree_sound _ _ en a (proj1 M) Front 12)(loop_control_cell _ en a)
ltac:(intros;discriminate) _ scalar_product_writers_checked _ _ _ (reached_root _ _) Run Logic.I).
Qed.
End Qz16e7.

Module Qz16e8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzb Qz75 Qz1f.
Open Scope N_scope.


Import Qz8e.
Fixpoint tail_framed key (p:prog 64) : bool :=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>tail_framed key b
| Seq a b | If _ a b=>tail_framed key a && tail_framed key b
| Call None _ _=>true
| Call (Some(None,None)) _ _=>true
| Call (Some(Some(Local,name),None)) _ _=>negb(bool_decide(key=name))
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | StoreByte _ _ | Assign Global _ _=>true
| _=>false end.
Lemma tail_framed_sound {F} key p : tail_framed key p=true -> @keeps_slot F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply while_keeps_slot,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ B ok)|].
intros D;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (eval st e);[|injection E as <- <-;contradiction];destruct (is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|reflexivity];cbn [tail_framed] in C;cbn [set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|];[cbn [tail_framed] in C;match type of C with context [bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct (eval st e) as [[[w]|xs|nm xs]|],(eval st e0);try solve [injection E as <- <-;contradiction].
destruct (mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- destruct(eval st e)as[[[a]| |]|],(eval st e0)as[[[b]| |]|];try solve[injection E as <- <-;reflexivity].
destruct(mem_store_byte _ _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[res|] u] eqn:U.
+ injection E as <- <-;exact (IHp1 A _ _ _ U ok).
+ rewrite (IHp2 B _ _ _ E ok);exact (IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[exact (IHp1 A _ _ _ E ok)|exact (IHp2 B _ _ _ E ok)].
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction];
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct (evaluate(b,_)) as [[res|] u];[destruct res|];try solve [injection E as <- <-;contradiction];
destruct (negb _);[injection E as <- <-;contradiction|].
+ destruct (is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|];[cbn [tail_framed] in C;match type of C with context [bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+ injection E as <- <-;reflexivity.
+ injection E as <- <-;contradiction.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction].
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z];[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ U ok)|].
intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;contradiction];destruct (_ && _)%bool;injection E as <- <-;contradiction.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;contradiction.
Qed.
End Qz16e8.

Module Qz16e9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qzc4 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d6 Qz1d5 Qz1d1 Qza1.
Import Qz34e.
Import Qz351 Qz8e.
Import Qz509 Qz16e8.
Fixpoint branch_slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::rest,Seq a b=>tail_framed key a &&branch_slot_route key rest a
|conditional_yes::rest,If _ a _=>true &&branch_slot_route key rest a
|conditional_no::rest,If _ _ b=>true &&branch_slot_route key rest b
|seq_second::rest,Seq a b=>tail_framed key a &&branch_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&branch_slot_route key rest b
|_,_=>false end.
Theorem branch_lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
branch_slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;first [apply andb_true_iff in Frame as(Safe & Next)|rename Frame into Next];
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(tail_framed_sound _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;[reflexivity|];eapply(tail_framed_sound _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;reflexivity.
+ inversion Edge;reflexivity.
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
End Qz16e9.

Module Qz16ea.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz30f Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qz16e7 Qzce0 Qz310 Qz2ee Qz1d6.
Import Qz16e9 Qzcca Qz34e Qzccc.
Definition product_mod:=function_body guestFn_u256_mulmod.
Definition product_zero_guard:=match product_mod with Seq g _=>g|_=>panLang.Skip end.
Definition modulus_limb i:exp 64:=RField i (Var Local(strlit "m")).
Lemma passed_product_guard {F}(s t:state 64 F):
evaluate(product_zero_guard,s)=(None,t) ->divisor_nonzero s(strlit "m").
Proof.
change product_zero_guard with (If(Cmp asm.Equal (Op asm.Or [modulus_limb 0;modulus_limb 1;modulus_limb 2;modulus_limb 3])(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
destruct(eval s(modulus_limb 0)) as[a|] eqn:A;[|discriminate E].
destruct(eval s(modulus_limb 1)) as[b|] eqn:B;[|discriminate E].
destruct(eval s(modulus_limb 2)) as[c|] eqn:C;[|discriminate E].
destruct(eval s(modulus_limb 3)) as[d|] eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0)) as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0)) as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0)) as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0)) as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex) end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.

Definition product_tail (n:N):prog 64:=panLang.Call None(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const(n2w n);Var Local(strlit "m")].
Definition product_tail_mark (n:N)(p:prog 64):=match p with
|panLang.Call None f [_;panLang.Const w;Var Local k]=>bool_decide(f=strlit "digits_divmod" /\w=n2w n /\k=strlit "m")|_=>false end.
Definition product_path (short:bool):=[seq_second;declaration_tail]++
if short then [seq_first;conditional_yes;binding_tail;seq_second;seq_second]
else [seq_second;binding_tail;seq_second;seq_second].
Example product_tail_routes short:let n:=if short:bool then 4 else 16 in
unique_route(product_path short)(product_tail_mark n)product_mod(product_tail n) /\branch_slot_route(strlit "m")(product_path short)product_mod=true.
Proof. destruct short;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_product_modulus {F} short(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(product_tail(if short:bool then 4 else 16))s ->
divisor_nonzero s(strlit "m").
Proof.
intros C At;destruct(product_tail_routes short)as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At)as(v & V & Path).
pose proof(branch_lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ C _ _ V) Path)as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(product_zero_guard,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(passed_product_guard _ _ Selected)as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn[eval]in D |- *;rewrite Same;exact D|exact X]].
Qed.
End Qz16ea.

Module Qz16eb.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qz16e7 Qzce0 Qz310 Qz2ee Qz1d6.
Import Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Import Qz7a5 Qz16e9 Qz16ea Qz50f Qzcc6.
Inductive pack_variant:=short_product|low_product|high_product.
Definition pack_product_buffer:=match product_mod with Seq _ b=>b|_=>panLang.Skip end.
Definition pack_product_scope:=match pack_product_buffer with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition pack_product_route k:=match k with
|short_product=>[seq_first;conditional_yes;binding_tail;seq_second;seq_first]
|low_product=>[seq_second;binding_tail;seq_first]
|high_product=>[seq_second;binding_tail;seq_second;seq_first] end.
Fixpoint lexical_at ds p:=match ds with []=>p|d::rest=>match descend d p with Some b=>lexical_at rest b|None=>panLang.Skip end end.
Definition product_pack_site k:=lexical_at(pack_product_route k)pack_product_scope.
Definition product_pack_mark k(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [_;panLang.RStruct(RField i(Var Local x)::_)]=>bool_decide(f=strlit "u256_to_digits" /\
x=strlit(match k with short_product=>"p"|_=>"f" end) /\i=match k with high_product=>4|_=>0 end)
|_=>false end.
Example product_pack_routes k:
unique_route(declaration_tail::pack_product_route k)(product_pack_mark k)pack_product_buffer(product_pack_site k) /\
branch_slot_route(strlit "u")(pack_product_route k)pack_product_scope=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem product_pack_pointer {F} k(start s:state 64 F)ws:
code start=guest_table ->reached Qz15.entry_call start(product_pack_site k)s ->
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->has_word s(strlit "u")(ws+n2w 424)%w.
Proof.
intros C At W;destruct(product_pack_routes k)as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At)as(v & V & Way).
pose proof(path_code _ _ C _ _ V)as Cv;pose proof(route_reaches _ _ _ _ _ Way)as R.
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ Cv
(eq_refl:keeps_key workspace_key post_workspace_function pack_product_buffer=true) R))in W.
destruct Way as(q & u & D & Edge & Steps);change(Some pack_product_scope=Some q)in D;injection D as <-.
pose proof(branch_lexical_slot _ _ _ _ _ _ _ (proj2 U) Slot (child_code _ _ _ _ Cv Edge) Steps)as Same.
unfold has_word;rewrite Same;inversion Edge;subst.
match goal with A:eval ?st ?e=Some ?val|-_=>change(eval st(workspace_address 424)=Some val)in A;rewrite(workspace_address_eval st ws 424 W)in A;injection A as <- end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz16eb.

Module Qz16ec.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qz16e7 Qzce0 Qz310 Qz2ee Qz1d6.
Import Qz16ea Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Definition scalar_callees f:=existsb(fun k=>bool_decide(f=strlit k))["digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fn_mul";"mul64x64";"nlz32";"trap_with";"u256_divmod";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_to_digits";"udivmod"].
Definition scalar_divisor_site(p:prog 64):=packed_call_marker p ||(product_tail_mark 4 p||product_tail_mark 16 p).
Definition forbidden_scalar_divisor(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")&&negb(scalar_divisor_site p)|_=>false end.
Example scalar_divisor_catalogue:
forallb(excluded_entry forbidden_scalar_divisor scalar_callees)(functions guestAst)=true /\
excludes_site forbidden_scalar_divisor scalar_callees scalar_product=true /\
guest_sites(product_tail_mark 4)Qz15.entry_call=[product_tail 4] /\
guest_sites(product_tail_mark 16)Qz15.entry_call=[product_tail 16].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma division_denominator_lookup tab (body:prog 64) inp (m:word64) d pc ls rt:
FLOOKUP tab(strlit "digits_divmod")=Some(scan_params,(body,Comb[One;One;One;One])) ->
lookup_code tab(strlit "digits_divmod")[inp;ValWord m;d]=Some(pc,(ls,rt)) ->
FLOOKUP ls(strlit "d")=Some d.
Proof. intros Fn L;unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate];reflexivity. Qed.
Lemma division_passes_divisor {F}(st:state 64 F) key n pc ls rt:
code st=guest_table ->Qz1d0.entry_call st(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const(n2w n);Var Local key]pc ls rt ->
divisor_nonzero st key ->divisor_nonzero(set_locals ls(dec_clock st))(strlit "d").
Proof.
intros C (vs & Args & Look & _) (j & x & J & Read & Nz).
cbn [OPT_MMAP eval]in Args;destruct(FLOOKUP(locals st)(strlit "u"));[|discriminate].
destruct(FLOOKUP(locals st)key)as[d|]eqn:D;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some(scan_params,(Qz2ee.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(division_denominator_lookup _ _ _ _ _ _ _ _ Fn Look)as Den.
exists j,x;split;[exact J|split;[|exact Nz]];cbn [eval]in Read |- *;rewrite D in Read;cbn [set_locals locals];rewrite Den;exact Read.
Qed.
Theorem scalar_divisor_nonzero {F}(start en u:state 64 F):
code start=guest_table ->reached Qz15.entry_call start scalar_product en ->
reached scalar_product en Qz2ee.scan_body u ->divisor_nonzero u(strlit "d").
Proof.
intros C Root R;pose proof(path_code _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ Ce
(eq_refl:excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)scalar_product=true) eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All & Safe & Four & Wide);pose proof(excluded_reach _ _ All _ _ _ _ Ce Safe At)as Good.
assert(Sel:scalar_divisor_site p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with forbidden_scalar_divisor ?q=false=>change(negb(scalar_divisor_site q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(reached_selected _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=digits_callee false /\ packed_args=args)in Call;destruct Call as[_ <-].
exact(division_passes_divisor st(strlit "b")8 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_denominator_nonzero _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(reached_selected _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];
destruct Call as[_ <-];[exact(division_passes_divisor st(strlit "m")4 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_product_modulus true _ _ C Full))|
exact(division_passes_divisor st(strlit "m")16 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_product_modulus false _ _ C Full))].
Qed.
End Qz16ec.

Module Qz16ed.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz30f Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qz16e7 Qzce0 Qz310 Qz2ee Qz1d6.
Definition supported_digit_count(args:list(exp 64)):=match args with
|[_;panLang.Const w;_]=>w2n w<=?16 |_=>false end.
Definition invalid_digit_count(p:prog 64):=match p with
|panLang.Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "digits_divmod") && negb(supported_digit_count args)
|_=>false end.
Example digit_counts_checked:forallb(excluded_entry invalid_digit_count(fun _=>true))(functions guestAst)=true /\
excludes_site invalid_digit_count(fun _=>true)scalar_product=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma supported_digit_arguments {F}(s:state 64 F) args vs:supported_digit_count args=true ->OPT_MMAP(eval s)args=Some vs ->
exists inp m d,vs=[inp;ValWord m;d] /\ w2n m<=16.
Proof.
destruct args as[|a [|b [|d [|x rest]]]];try discriminate;destruct b;try discriminate.
cbn[supported_digit_count OPT_MMAP eval];intros Cap V;apply N.leb_le in Cap.
destruct(eval s a),(eval s d);try discriminate;injection V as <-;eauto.
Qed.
Lemma digit_input_lookup tab (body:prog 64) inp (m:word64) d pc ls rt:
FLOOKUP tab(strlit "digits_divmod")=Some(scan_params,(body,Comb[One;One;One;One])) ->
lookup_code tab(strlit "digits_divmod")[inp;ValWord m;d]=Some(pc,(ls,rt)) ->
exists buf,FLOOKUP ls(strlit "u")=Some(ValWord buf) /\FLOOKUP ls(strlit "m")=Some(ValWord m).
Proof.
intros Fn L;unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool eqn:Sh;[injection L as <- <- <-|discriminate].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(shaped_one inp (eq_sym Shape))as[buf ->]. exists buf;split;reflexivity.
Qed.
Theorem scalar_division_count {F}(en u:state 64 F):code en=guest_table ->
reached scalar_product en Qz2ee.scan_body u ->exists buf m,has_word u(strlit "u")buf /\has_word u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ C
(eq_refl:excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)scalar_product=true) eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(excluded_reach _ _ All _ _ _ _ C Root At)as Good.
assert(Count:supported_digit_count args=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
change(negb(supported_digit_count args)=false)in Good;now apply negb_false_iff in Good. }
destruct(supported_digit_arguments st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some(scan_params,(Qz2ee.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(path_code _ _ C _ _ At)in Lookup.
destruct(digit_input_lookup _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import Qz7a5 Qzcca.
Theorem scalar_product_from_buffers {F}(en z:state 64 F) ws a rv:
mapped en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
(forall u,reached scalar_product en (function_body guestFn_u256_to_digits)u ->
exists p,has_word u(strlit "p")p /\w2n p+64<=w2n ws+640) ->
(forall u,reached scalar_product en Qz2ee.scan_body u ->divisor_nonzero u(strlit "d")) ->
evaluate(scalar_product,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(scalar_product_word en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(scalar_division_count en u (proj1 M) R)as(buf & m & U & L & Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)workspace_key=Some(ValWord ws)).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1 M)
(eq_refl:keeps_key workspace_key post_workspace_function scalar_product=true) R));exact W.
Qed.
End Qz16ed.

Module Qz16ee.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qz16e7 Qzce0 Qz310 Qz2ee Qz1d6.
Import Qz16ea Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Import Qz16eb Qz16ec Qzcdf Qz7a5 Qz16ed Qzcc5 Qz96.
Definition all_pack_sites(p:prog 64):=digit_pack_mark p || existsb(fun k=>product_pack_mark k p)[short_product;low_product;high_product].
Definition forbidden_scalar_pack(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_digits")&&negb(all_pack_sites p)|_=>false end.
Example scalar_pack_catalogue:
forallb(excluded_entry forbidden_scalar_pack scalar_callees)(functions guestAst)=true /\
excludes_site forbidden_scalar_pack scalar_callees scalar_product=true /\
(forall k,guest_sites(product_pack_mark k)Qz15.entry_call=[product_pack_site k]).
Proof. split;[vm_compute;reflexivity|split;[reflexivity|intros [];vm_compute;reflexivity]]. Qed.
Lemma pack_first_word {F}(s:state 64 F) e f p pc ls rt:code s=guest_table ->
Qz1d0.entry_call s(strlit "u256_to_digits")[e;f]pc ls rt ->eval s e=Some(ValWord p) ->
has_word(set_locals ls(dec_clock s))(strlit "p")p.
Proof.
intros C (vs & A & L & _) E;cbn [OPT_MMAP] in A;rewrite E in A;destruct(eval s f);[injection A as <-|discriminate].
assert(D:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L)as(_ & ->);reflexivity.
Qed.
Lemma known_pack_range {F}num(start st:state 64 F) args ls rt ws:
code start=guest_table ->reached Qz15.entry_call start(pack_call num)st ->FLOOKUP(globals st)workspace_key=Some(ValWord ws) ->
calls_here(pack_call num)(digits_callee true)args ->Qz1d0.entry_call st(digits_callee true)args(digits_body true)ls rt ->
w2n ws+640<dimword 64 ->exists p,has_word(set_locals ls(dec_clock st))(strlit "p")p /\w2n p+64<=w2n ws+640.
Proof.
intros C At W [_ <-] Ent Fit;pose proof(reached_pack_buffer num start st ws C At W)as Ptr.
exists(ws+n2w(digit_buffer_offset num))%w;split;[eapply pack_first_word;[exact(path_code _ _ C _ _ At)|exact Ent|exact Ptr]|].
destruct num;rewrite frame_slot_offset by(cbn[digit_buffer_offset];lia);cbn[digit_buffer_offset];lia.
Qed.
Lemma product_pack_range {F}k(start st:state 64 F) args ls rt ws:
code start=guest_table ->reached Qz15.entry_call start(product_pack_site k)st ->FLOOKUP(globals st)workspace_key=Some(ValWord ws) ->
calls_here(product_pack_site k)(digits_callee true)args ->Qz1d0.entry_call st(digits_callee true)args(digits_body true)ls rt ->
w2n ws+640<dimword 64 ->exists p,has_word(set_locals ls(dec_clock st))(strlit "p")p /\w2n p+64<=w2n ws+640.
Proof.
intros C At W Call Ent Fit;pose proof(product_pack_pointer k start st ws C At W)as Ptr.
destruct k;destruct Call as[_ <-].
1,2:exists(ws+n2w 424)%w;split;[eapply pack_first_word;[exact(path_code _ _ C _ _ At)|exact Ent|exact Ptr]|rewrite frame_slot_offset by lia;lia].
exists((ws+n2w 424)+n2w 64)%w;split;[|rewrite !frame_slot_offset by(rewrite ?frame_slot_offset by lia;lia);lia].
eapply pack_first_word;[exact(path_code _ _ C _ _ At)|exact Ent|].
change(eval st(Op asm.Add[Var Local(strlit "u");panLang.Const(n2w 64)])=Some(ValWord((ws+n2w 424)+n2w 64)%w)).
cbn[eval OPT_MMAP];unfold has_word in Ptr;rewrite Ptr;reflexivity.
Qed.
Theorem reached_scalar_product_word {F}(start en z:state 64 F) ws a rv:
mapped start ->reached Qz15.entry_call start scalar_product en ->
FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(scalar_product,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(scalar_product_from_buffers en z ws a rv Me W Room);[|intros u R;exact(scalar_divisor_nonzero start en u (proj1 M) Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark true)(fun _=>false)(fun f=>bool_decide(f=digits_callee true)) Decls Parents _ en u _ Ce
(eq_refl:excludes_site(disallowed_parent(digits_body_mark true)(fun _=>false))(fun _=>true)scalar_product=true) eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All & Safe & Pack);pose proof(excluded_reach _ _ All _ _ _ _ Ce Safe At)as Good.
assert(Sel:all_pack_sites p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with forbidden_scalar_pack ?q=false=>change(negb(all_pack_sites q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)workspace_key=Some(ValWord ws))by
(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ Ce (eq_refl:keeps_key workspace_key post_workspace_function scalar_product=true) At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(reached_selected _ _ _ _ _ (proj1 M) Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]];
[exact(known_pack_range false start st args ls rt ws (proj1 M) Full Wst Call Entry Fit)|exact(known_pack_range true start st args ls rt ws (proj1 M) Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k & _ & P);pose proof(reached_selected _ _ _ _ _ (proj1 M) Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(product_pack_range k start st args ls rt ws (proj1 M) Full Wst Call Entry Fit).
Qed.
End Qz16ee.

Module Qz16ef.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qz16e7 Qzce0 Qz310 Qz2ee Qz1d6.
Import Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Import Qz7a5 Qz16e9 Qz16ea Qz50f Qzcc6.
Import Qz16eb.
Inductive add_site:=add_pack|add_high_one|add_high_zero.
Definition add_buffer:=lexical_at [seq_second;binding_tail;declaration_tail;seq_second] (function_body guestFn_u256_addmod).
Definition add_scope:=match add_buffer with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition add_edge k:=match k with add_pack=>[seq_first]|add_high_one=>[seq_second;seq_first]|add_high_zero=>[seq_second;seq_second;seq_first]end.
Definition add_site_body k:=lexical_at(add_edge k)add_scope.
Definition add_mark k(p:prog 64):=match k,p with
|add_pack,panLang.Call(Some(None,None))f [Var Local ptr;Var Local arg]=>bool_decide(f=strlit "u256_to_digits" /\ptr=strlit "u" /\arg=strlit "sum")
|add_high_one,panLang.Store(Op asm.Add[Var Local ptr;Const off])(Const v)=>bool_decide(ptr=strlit "u" /\off=n2w 64 /\v=n2w 1)
|add_high_zero,panLang.Store(Op asm.Add[Var Local ptr;Const off])(Const v)=>bool_decide(ptr=strlit "u" /\off=n2w 72 /\v=n2w 0)
|_,_=>false end.
Example add_site_routes k:
unique_route(declaration_tail::add_edge k)(add_mark k)add_buffer(add_site_body k) /\branch_slot_route(strlit "u")(add_edge k)add_scope=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem add_site_pointer {F} k(start s:state 64 F)ws:
code start=guest_table ->reached Qz15.entry_call start(add_site_body k)s ->
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->has_word s(strlit "u")(ws+n2w 424)%w.
Proof.
intros C At W;destruct(add_site_routes k)as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At)as(v & V & Way).
pose proof(path_code _ _ C _ _ V)as Cv;pose proof(route_reaches _ _ _ _ _ Way)as R.
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ Cv
(eq_refl:keeps_key workspace_key post_workspace_function add_buffer=true) R))in W.
destruct Way as(q & u & D & Edge & Steps);change(Some add_scope=Some q)in D;injection D as <-.
pose proof(branch_lexical_slot _ _ _ _ _ _ _ (proj2 U) Slot (child_code _ _ _ _ Cv Edge) Steps)as Same.
unfold has_word;rewrite Same;inversion Edge;subst.
match goal with A:eval ?st ?e=Some ?val|-_=>change(eval st(workspace_address 424)=Some val)in A;rewrite(workspace_address_eval st ws 424 W)in A;injection A as <- end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz16ef.

Module Qz16f0.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Import Qz16dd Qz16e0 Qz3d6 Qzbfc Qzaf Qz647 Qz424 Qz422 Qz3c6.
Import Qz16e2 Qz1df Qzcba Qz1de Qz7f7 Qz9f3.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Import Qz11 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qzce0 Qz310 Qz2ee Qz1d6.

Import Qz16ea Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Import Qz16eb Qzcdf Qz7a5 Qzcc5 Qz96.
Import Qz16e7 Qz16ed Qz16ec Qz16ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz16ef.
Definition pack_invocation(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=digits_callee true)|_=>false end.
Example six_pack_sites:guest_sites pack_invocation Qz15.entry_call=
[pack_call false;pack_call true;add_site_body add_pack;product_pack_site short_product;product_pack_site low_product;product_pack_site high_product].
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_pack_operand {F}(start u:state 64 F)ws:code start=guest_table ->
reached Qz15.entry_call start(digits_body true)u ->FLOOKUP(globals u)workspace_key=Some(ValWord ws) ->
w2n ws+640<dimword 64 ->exists p,has_word u(strlit "p")p /\w2n p+64<=w2n ws+640.
Proof.
intros C R W Fit;destruct(digits_body_origin true)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark true)(fun _=>false)(fun f=>bool_decide(f=digits_callee true)) Decls Parents Qz15.entry_call start u _ C eq_refl eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:pack_invocation p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity).
pose proof(reached_selected _ _ _ _ _ C At Mk)as In;rewrite six_pack_sites in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(known_pack_range false start st args ls rt ws C At W Call Entry Fit).
- exact(known_pack_range true start st args ls rt ws C At W Call Entry Fit).
- pose proof(add_site_pointer add_pack start st ws C At W)as Ptr;destruct Call as[_ <-].
exists(ws+n2w 424)%w;split;[eapply pack_first_word;[exact(path_code _ _ C _ _ At)|exact Entry|exact Ptr]|rewrite frame_slot_offset by lia;lia].
- exact(product_pack_range short_product start st args ls rt ws C At W Call Entry Fit).
- exact(product_pack_range low_product start st args ls rt ws C At W Call Entry Fit).
- exact(product_pack_range high_product start st args ls rt ws C At W Call Entry Fit).
Qed.
End Qz16f0.

Module Qz16f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13be Qz13bf Qzccb Qzccc Qz351 Qz509 Qz310 Qz342 Qz248 Qz34e Qz33f Qz15 Qz13c0 Qzcca Qz2ee Qz4c4 Qz13bd Qzcc6 Qzcd3 Qzcc7 Qz2ed Qz11 Qz1e Qzcc9 Qz8e Qzcc5 Qz2ef Qz125a Qz125b Qz125c.
Import Qz13c1.
Local Opaque guest_table guestAst evaluate dispatcher.

(* SigDivmnu's four guarded digits_divmod sites re-rooted at process_message_call (message_wrapper):
   every reached digits_divmod entry has m in {8,10,4,16} and a nonzero divisor d. *)
Definition wroots:=[strlit "process_message_call"].


Section WSites.
Context {F:Type}(r:funname)(start:state 64 F).
Hypothesis Ir:In r wroots.
Hypothesis C:code start=guest_table.








End WSites.
End Qz16f1.

Module Qz16f2.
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
Import Parameters SourceSemantics.
Import Qzf Qzb Qz1a0 Qz1e Qzaf Qzb2 Qzac Qzad Qzae Qze0 Qzdf Qzea Qz3a1 Qz3a3 Qz39d Qze3 Qze1 Qze2 Qzdd Qzb4 Qzd1 Qzb0 Qzd2 Qz171 Qz96 Qz953 Qz1029 Qz169b Qz169d Qz125c Qz255.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* Syntactic store-freedom and generic lexical-reach helpers. *)
Definition is_store(p:prog 64):bool:=match p with panLang.Store _ _=>true|_=>false end.
Definition store_free(p:prog 64):bool:=forallb(fun q=>negb(is_store q))(subs p).
Lemma store_free_reach {F} p(e:state 64 F) de dv x:store_free p=true ->lreach p e(panLang.Store de dv)x ->False.
Proof.
intros Sf L;pose proof(lreach_sub _ _ _ _ L)as I;unfold store_free in Sf;rewrite forallb_forall in Sf.
specialize(Sf _ I);discriminate Sf.
Qed.
Lemma store_leaf {F} a b(e:state 64 F) de dv x:lreach(panLang.Store a b)e(panLang.Store de dv)x ->de=a /\dv=b /\x=e.
Proof.
intros L;assert(G:forall q y,lreach(panLang.Store a b)e q y ->q=panLang.Store a b /\y=e).
{ induction 1 as[|p s q u R IH C];[split;reflexivity|destruct IH as[-> ->];inversion C]. }
destruct(G _ _ L)as[E ->];injection E as -> ->;auto.
Qed.
Lemma eq_guard {F}(s:state 64 F) k x c g:has_word s k x ->
eval s(Cmp Equal(Var Local k)(panLang.Const c))=Some(ValWord g) ->g=if bool_decide(x=c)then n2w 1 else n2w 0.
Proof. intros H G;cbn[eval]in G;unfold has_word in H;rewrite H in G;cbn in G;injection G as <-;reflexivity. Qed.


Lemma bd_true(P:Prop){d:Decision P}:P ->bool_decide P=true.
Proof. apply bool_decide_spec. Qed.
Lemma one_nz:(n2w 1:word 64)<>n2w 0.
Proof. intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E. Qed.


Lemma shape_one(v:panSem.v 64):shape_of v=One ->exists y,v=Val y.
Proof. destruct v;cbn;try discriminate;eauto. Qed.
Lemma flatten_one(a dst:word 64) v:(exists y,v=Val y) ->a<>dst ->misses_words a dst(flatten v).
Proof. intros[y ->]D;exact(conj D I). Qed.




Lemma store_free_sub p q:store_free p=true ->In q(subs p) ->store_free q=true.
Proof.
unfold store_free;intros S I;apply forallb_forall;intros r Ir;rewrite forallb_forall in S;exact(S _(subs_trans _ _ _ I Ir)).
Qed.
Definition kok(k:varname)(p:prog 64):bool:=match p with
| Seq a b=>keeps_local k a || store_free b
| Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(x=k)) || store_free b
| While _ b=>keeps_local k b
| panLang.Call(Some(_,Some(_,(key,h))))_ _=>negb(bool_decide(key=k)) || store_free h
| _=>true end.
Lemma set_var_other {F}(s:state 64 F) x v k:x<>k ->FLOOKUP(locals(set_var x v s))k=FLOOKUP(locals s)k.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|reflexivity]. Qed.
Lemma lreach_keeps {F} k root(x:state 64 F) q y:forallb(kok k)(subs root)=true ->lreach root x q y ->
store_free q=true \/FLOOKUP(locals y)k=FLOOKUP(locals x)k.
Proof.
intros Ok;induction 1 as[|p s q u R IH L];[right;reflexivity|].
pose proof(proj1(forallb_forall _ _)Ok _(lreach_sub _ _ _ _ R))as Kp.
destruct IH as[Sf|Hs];[left;exact(store_free_sub _ _ Sf(lchild_sub _ _ _ _ L))|].
destruct L;cbn[kok]in Kp.
- destruct(bool_decide(x0=k))eqn:B;cbn in Kp;[left;exact Kp|right;rewrite set_var_other;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate]].
- right;exact Hs.
- destruct(keeps_local k p)eqn:Kl;cbn in Kp;[right|left;exact Kp].
rewrite(keeps_local_sound k(p,s)Kl _ _ H(or_introl eq_refl));exact Hs.
- right;exact Hs.
- right;exact Hs.
- right;rewrite(keeps_local_sound k(p,dec_clock s)Kp _ _ H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity));exact Hs.
- destruct(bool_decide(key=k))eqn:B;cbn in Kp;[left;exact Kp|right].
rewrite set_var_other;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate].
- destruct(bool_decide(key=k))eqn:B;cbn in Kp;[left;exact Kp|right].
rewrite set_var_other;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate].
Qed.


Definition store_frame {F}(s u:state 64 F) de dv:=locals u=locals s /\globals u=globals s /\code u=code s /\
(forall y,(forall dst v,eval s de=Some(ValWord dst) ->eval s dv=Some v ->misses_words y dst(flatten v)) ->memory u y=memory s y).
Lemma store_eval_frame {F}(s u:state 64 F) de dv:evaluate(panLang.Store de dv,s)=(None,u) ->store_frame s u de dv.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[vv|]eqn:De;[|discriminate];destruct vv as[wl| |];try discriminate;destruct wl as[dst].
destruct(eval s dv)as[v|]eqn:Dv;[|discriminate].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|discriminate];injection E as <-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
intros y Miss;exact(misses_words_sound y dst _ _ _ _(Miss dst v De Dv)M).
Qed.


Lemma add_local {F}(s:state 64 F) k r c dst:has_word s k r ->
eval s(Op Add[Var Local k;panLang.Const c])=Some(ValWord dst) ->dst=(r+(c+n2w 0))%w.
Proof. intros H E;cbn[eval extra.OPT_MMAP]in E;unfold has_word in H;rewrite H in E;cbn in E;injection E as <-;reflexivity. Qed.
End Qz16f2.

Module Qz16f3.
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
Import Parameters SourceSemantics.
Import Qzf Qzb Qz1a0 Qz1e Qzaf Qzb2 Qzac Qzad Qzae Qze0 Qzdf Qzea Qz3a1 Qz3a3 Qz39d Qze3 Qze1 Qze2 Qzdd Qzb4 Qzd1 Qzb0 Qzd2 Qz171 Qz96 Qz953 Qz1029 Qz169b Qz169d Qz125c Qz255.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz16f2.
Open Scope N_scope.
Local Opaque guest_table evaluate.



Lemma load_local {F}(s:state 64 F) k r c v:has_word s k r ->
eval s(panLang.Load One(Op Add[Var Local k;panLang.Const c]))=Some v ->v=Val(memory s(r+(c+n2w 0))%w).
Proof.
intros H E;cbn[eval extra.OPT_MMAP]in E;unfold has_word in H;rewrite H in E;cbn in E.
destruct(classical_dec _);[injection E as <-;reflexivity|discriminate].
Qed.
Lemma op_val {F}(s:state 64 F) op es v:eval s(Op op es)=Some v ->exists y,v=Val y.
Proof.
intros E;cbn[eval]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;
try discriminate E;try(injection E as <-;eexists;reflexivity).
all:destruct(wordLang.word_op _ _);cbn in E;[injection E as <-;eexists;reflexivity|discriminate E].
Qed.
Lemma assign_eval {F}(s t:state 64 F) k e:evaluate(Assign Local k e,s)=(None,t) ->exists val,eval s e=Some val /\t=set_var k val s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|];[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate].
injection E as <-;exists val;split;reflexivity.
Qed.
Lemma slot_word(slot:BinNums.N):slot<16 ->((n2w 32+(n2w slot*n2w 8+n2w 0))%w:word 64)=n2w(32+8*slot).
Proof.
intros _;rewrite word_mul_n2w,!word_add_n2w;f_equal;lia.
Qed.








Lemma add0w(c:BinNums.N):((n2w c+n2w 0)%w:word 64)=n2w c.
Proof. rewrite word_add_n2w,N.add_0_r;reflexivity. Qed.
Ltac nz0:=try rewrite !add0w in *.
Ltac neq_tac:=let E:=fresh in intro E;apply(f_equal w2n)in E;
rewrite ?frame_slot_offset in E by(match goal with |- w2n ?x+_<_=>pose proof(w2n_lt x) end;lia);
repeat match goal with x:word64 |- _=>lazymatch goal with _:w2n x<dimword 64 |- _=>fail | _=>pose proof(w2n_lt x) end end;lia.
Ltac sfree L:=exfalso;refine(store_free_reach _ _ _ _ _ _ L);vm_compute;reflexivity.
End Qz16f3.

Module Qz16f4.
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
Import Parameters SourceSemantics.
Import Qzf Qzb Qz1a0 Qz1e Qzaf Qzb2 Qzac Qzad Qzae Qze0 Qzdf Qzea Qz3a1 Qz3a3 Qz39d Qze3 Qze1 Qze2 Qzdd Qzb4 Qzd1 Qzb0 Qzd2 Qz171 Qz96 Qz953 Qz1029 Qz169b Qz169d Qz125c Qz255.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz9b Qzd Qz16f2 Qz16f3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma hw_other {F}(s:state 64 F) x val k r:x<>k ->has_word s k r ->has_word(set_var x val s)k r.
Proof. intros D H;unfold has_word;rewrite set_var_other by exact D;exact H. Qed.
Lemma hw_new {F}(s:state 64 F) x r:has_word(set_var x(ValWord r)s)x r.
Proof. unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Lemma slot_addr {F}(s:state 64 F) kb ki b i dst:has_word s kb b ->has_word s ki i ->
eval s(Op Add[Var Local kb;panLang.Const(n2w 32);Panop Mul[Var Local ki;panLang.Const(n2w 8)]])=Some(ValWord dst) ->
dst=(b+(n2w 32+(i*n2w 8+n2w 0)))%w.
Proof. intros H I E;cbn[eval extra.OPT_MMAP]in E;unfold has_word in H,I;rewrite H,I in E;cbn in E;injection E as <-;reflexivity. Qed.



(* One loop iteration of _decode_witness_node_body, entered from a witness configuration in
   which cell a lies below the heap cursor and is protected (protected_cell): every store the
   iteration reaches misses a. *)











(* Every store reached in a _decode_witness_node_body activation whose entry has ordered arenas
   misses each cell a with a+8 below the entry heap cursor (other than the null hash slot 24). *)
End Qz16f4.

Module Qz16f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011 Qz165e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Fresh-pointer tracker: locals bound to the result of a call whose return lies in [low, HI)
   with room c (fsrc), and the stores that stay inside such a block. *)
Definition fsrc(f:funname)(args:list(exp 64)):option N:=
if bool_decide(f=strlit "node_new_leaf") then Some 64
else if bool_decide(f=strlit "node_new_branch") then Some 176
else if bool_decide(f=strlit "node_new_ext") then Some 56
else if bool_decide(f=strlit "node_new_hashed") then Some 32
else if bool_decide(f=strlit "scratch_alloc") then match args with[panLang.Const c]=>Some(w2n c) |_=>None end
else None.
Fixpoint fck(se:senv)(env:renv)(p:prog 64):bool:=match p with
| Seq a b=>fck se env a && fck se(ck(fun k=>keeps_local k a)env)b
| If _ a b=>fck se env a && fck se env b
| While _ b=>fck se(ck(fun k=>keeps_local k b)env)b
| Dec y sh _ b=>fck((y,sh)::se)(ck(neqv y)env)b
| DecCall y sh f args b=>fck((y,sh)::se)(match fsrc f args with Some c=>(y,c)::ck(neqv y)env |None=>ck(neqv y)env end)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fck(srem key se)(ck(neqv key)env)h |_=>true end
| panLang.Store de dv=>match pform de,vsz se dv with Some(x,k),Some n=>match aget env x with Some c=>k+8*n<=?c |None=>false end |_,_=>false end
| StoreByte de _=>match pform de with Some(x,k)=>match aget env x with Some c=>k+1<=?c |None=>false end |None=>false end
| _=>true end.




Section FC.
Context {F:Type}(low HI:N)(b:prog 64)(e:state 64 F).
Hypothesis HS:forall y sh f args tl(s:state 64 F) c body ls rt val u,lreach b e(DecCall y sh f args tl)s ->fsrc f args=Some c ->
Qz1d0.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall w,val=ValWord w ->low<=w2n w /\w2n w+c<=HI.






End FC.
End Qz16f5.

Module Qz16f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5.
Import Qz3ad Qzd9 Qz9a Qzb0 Qzaf Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* The _decode_step class: its stores address the fresh leaf (node_new_leaf) or the fresh
   scratch record (scratch_alloc) bound in the same activation (fck), and both lie above the
   wrapper entry heap pointer + 96 and below scratchEnd. *)










Lemma nb_lookup:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma sa_lookup:FLOOKUP guest_table(strlit "scratch_alloc")=Some([(strlit "n",One)],(function_body guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fsrc_sa(args:list(exp 64)):fsrc(strlit "scratch_alloc")args=match args with[panLang.Const c]=>Some(w2n c) |_=>None end.
Proof. vm_compute;reflexivity. Qed.
Lemma limit_scratch:w2n heap_limit=scratchStart.
Proof. vm_compute;reflexivity. Qed.


(* Call returns at an observed fresh-allocation site with ordered arenas and heap cursor hp. *)
Lemma fresh_return {F}(s u:state 64 F) f(args:list(exp 64)) c body ls rt val hp fp sp w:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
In f[strlit "node_new_leaf";strlit "node_new_branch";strlit "scratch_alloc"] ->fsrc f args=Some c ->
Qz1d0.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->val=ValWord w ->
w2n hp<=w2n w /\w2n w+c<=scratchEnd.
Proof.
intros C P O If Fs(vs & Args & Lk & _)Run ->.
pose proof O as(_ & Oh & Of & Ofs & Osp & Ah & _).
unfold lookup_code in Lk;rewrite C in Lk.
destruct If as[<-|[<-|[<-|[]]]].
- assert(Lk':lookup_code guest_table(strlit "node_new_leaf")vs=Some(body,(ls,rt)))by(unfold lookup_code;exact Lk).
destruct(leaf_call_fresh vs body ls rt(dec_clock s)u hp fp sp _ Lk' C P O Run)as(Ev & Fit & Lim & _).
injection Ev as ->;vm_compute in Fs;injection Fs as <-;rewrite limit_scratch in Lim;lia.
- rewrite nb_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
destruct(branch_fresh(set_locals(FEMPTY |++ [])(dec_clock s))u hp _ C(proj1 P)ltac:(rewrite limit_scratch;exact Oh)Ah Run)as(Ev & Fit & Lim & _).
injection Ev as ->;vm_compute in Fs;injection Fs as <-;rewrite limit_scratch in Lim;lia.
- rewrite sa_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
rewrite fsrc_sa in Fs.
destruct args as[|a0[|]];try discriminate Fs;destruct a0;try discriminate Fs;injection Fs as <-.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Hn:has_word(set_locals(FEMPTY |++ list.ZIP([strlit "n"],[ValWord w0]))(dec_clock s))(strlit "n")w0).
{ unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(scratch_sized_return w0(set_locals(FEMPTY |++ [(strlit "n",ValWord w0)])(dec_clock s))u _ C Hn Run)as(p0 & low0 & Sp & Fm & Lq & Up & Ev & _).
destruct P as(_ & Pf & Ps);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Sp;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low0))in Fm.
rewrite Ps in Sp;injection Sp as <-;rewrite Pf in Fm;injection Fm as <-.
injection Ev as ->;specialize(Up Ofs);lia.
Qed.
End Qz16f6.

Module Qz16f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6.
Import Qz3a7 Qzaf Qz9b Qzb0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Call-result provenance: a local bound in this activation only by DecCall (never declared by
   Dec, assigned, or caught) and absent at entry holds the return value of a reached binding call. *)









(* The decode_witness_to_mpt class: its one store writes the root hash slot nd+24 of the node
   returned by _decode_witness_node, which avoids every cell below the heap cursor at that call
   other than slot 24 (witness_node_root). *)








Definition one_shape(sh:shape):bool:=match sh with One=>true |_=>false end.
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
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7.
Import Qz98a Qzd2 Qz12e0 Qz12dd Qz993 Qz377 Qzefa Qz9b.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* The decode_account_from_leaf class: its residual stores (the balance limb lp and the
   storage-root and code-hash fields) write inside the 56-byte acct_out record that
   ws_get_account_optional allocates (optional_decoder_buffer); the limb index pos>>>3 is at
   most 3 because pos=f1.2-1-i with i<f1.2<=32. *)










Definition is_lp(q:prog 64):bool:=match q with panLang.Store(Var Local y)_=>bool_decide(y=strlit "lp") |_=>false end.















Lemma no_lp_reach {F} t(x:state 64 F) dv u:forallb(fun q=>negb(is_lp q))(subs t)=true ->lreach t x(panLang.Store(Var Local(strlit "lp"))dv)u ->False.
Proof.
intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;cbn[is_lp]in K.
rewrite bd_true in K by reflexivity;discriminate K.
Qed.






Lemma sub_word(x y:word 64):w2n y<=w2n x ->w2n(x-y)%w=w2n x-w2n y.
Proof.
intros Le;rewrite w2n_sub;pose proof(w2n_lt x);pose proof(w2n_lt y).
replace(w2n x+(dimword 64-w2n y))with((w2n x-w2n y)+1*dimword 64)by lia.
rewrite N.Div0.mod_add;apply N.mod_small;lia.
Qed.






Lemma witer_keeps {F} g p(e w:state 64 F) k:keeps_local k p=true ->witer g p e w ->FLOOKUP(locals w)k=FLOOKUP(locals e)k.
Proof.
intros K;induction 1 as[|w0 wv r u Wi IH G Nz Ck Run Rr];[reflexivity|].
rewrite(keeps_local_sound k(p,dec_clock w0)K r u Run ltac:(destruct Rr as[-> | ->];[left|right;right];reflexivity));exact IH.
Qed.


Ltac nolp L:=exfalso;refine(no_lp_reach _ _ _ _ _ L);vm_compute;reflexivity.
Ltac wstep L:=lazymatch type of L with
| lreach(Dec _ _ _ _)_ _ _=>apply lreach_dec_inv in L;destruct L as[[E0 _]|(?v & ?Ev & ?Sh & L)];[discriminate E0|]
| lreach(DecCall _ _ _ _ _)_ _ _=>apply lreach_deccall_inv in L;destruct L as[[E0 _]|(?bd & ?ls & ?rt & ?vl & ?z & ?En & ?Rn & ?S1 & ?S2 & L)];[discriminate E0|]
| lreach(Seq _ _)_ _ _=>apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(?x & ?Ex & L)]];[discriminate E0|nolp L|]
end.
Ltac walk_to_guard L:=repeat lazymatch type of L with
| lreach(Seq(If(Cmp asm.Lower(panLang.Const _)(RField 2(Var Local(strlit "f1"))))_ _)_)_ _ _=>fail
| _=>wstep L end.
(* The balance limb: lp=acct_out+8+(pos>>>3)*8 with pos<32. *)



Ltac gdestr H:=repeat match type of H with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate H end.




Lemma entry3 {F}(s:state 64 F) f n0 n1 n2 bf rtf args body ls rt:
FLOOKUP guest_table f=Some([(n0,One);(n1,One);(n2,One)],(bf,rtf)) ->code s=guest_table ->
Qz1d0.entry_call s f args body ls rt ->body=bf /\exists v0 v1 v2,extra.OPT_MMAP(eval s)args=Some[v0;v1;v2] /\
ls=(FEMPTY |++ list.ZIP([n0;n1;n2],[v0;v1;v2])).
Proof.
intros Fn C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,Fn in Lk.
destruct(_ && _)%bool eqn:Lc in Lk;[|discriminate Lk];injection Lk as <- <- _.
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _ (_::_) _ |- _=>inversion Hr;subst;clear Hr end.
match goal with Hr:LIST_REL _ [] _ |- _=>inversion Hr;subst;clear Hr end.
split;[reflexivity|do 3 eexists;split;[exact Args|reflexivity]].
Qed.
End Qz16f8.

Module Qz16f9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qzb3 Qz96 Qz9c Qz9d Qzb2 Qzb1.
Import Qz92 Qzb4.
Import option.
Import Qzb5 Qza1 Qza2.
Import Qz94 Qzb6 Qzbc Qzbb Qzbe.
Import Qzbf Qz91 Qz98 Qz97.
Local Opaque guest_table.
Lemma count_iteration {F} (s t:state 64 F) p size off index :
mapped s -> has_word s (strlit "p") p -> has_word s (strlit "len") size ->
has_word s (strlit "off") off -> has_word s (strlit "count") index ->
evaluate(count_body,s)=(None,t) ->
exists enc len,observes_encoding s (p+off)%w enc len /\ header_bytes enc<=w2n(size-off)%w /\
0<w2n len /\ w2n len<=w2n(size-off)%w /\ has_word t (strlit "off") (off+len)%w /\
has_word t (strlit "count") (index+n2w 1)%w.
Proof.
intros M P L O I E.
change (evaluate(DecCall (strlit "total") One (strlit "rlp_item_total")
[Op Add [Var Local (strlit "p");Var Local (strlit "off")];Op Sub [Var Local (strlit "len");Var Local (strlit "off")]] count_tail,s)=(None,t)) in E.
assert (Sub:eval s (Op Sub [Var Local (strlit "len");Var Local (strlit "off")])=Some(ValWord(size-off)%w))
by (cbn [eval extra.OPT_MMAP];rewrite L,O;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;rewrite (plus_vars _ _ _ _ _ P O),Sub,(proj1 M) in E;cbn [OPTION_BIND] in E.
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:Look;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:Run;[destruct res|];try discriminate E.
match type of Run with context [panSem.Return ?v] =>
destruct (observed_checked_item (dec_clock s) z (p+off)%w (size-off)%w pc ls rt v M Look Run) as (enc & len & Seen & Head & V);
destruct (total_from_header header_returns_fitting_item _ _ _ _ _ (dec_clock s) z v M Look Run) as (w & Eq & Pos & Fits);
rewrite V in Eq;injection Eq as <-;subst v end.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(count_tail,?st)]=>set (entry:=st) in * end.
destruct (evaluate(count_tail,entry)) as [r u] eqn:Tail;injection E as -> <-.
assert (X:has_word entry (strlit "off") off /\ has_word entry (strlit "count") index /\ has_word entry (strlit "total") len).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct X as (Xe & Ie & Te).
destruct (seq_done _ _ _ _ Tail) as (after & First & Last).
destruct (assignment_state _ _ _ _ First) as (x & Eval & ->);rewrite (plus_vars _ _ _ _ _ Xe Te) in Eval;injection Eval as <-.
assert (Ia:has_word (set_var (strlit "off") (ValWord(off+len)%w) entry) (strlit "count") index) by
(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ie).
destruct (assignment_state _ _ _ _ Last) as (x & Update & ->).
change (eval (set_var (strlit "off") (ValWord(off+len)%w) entry) (increment (strlit "count") (n2w 1))=Some x) in Update.
rewrite (increment_eval _ _ _ _ Ia) in Update;injection Update as <-.
exists enc,len;split.
- destruct enc as [b|b width bs];[exact Seen|].
destruct Seen as (Byte & W & Size & Bytes & ->);repeat split;try assumption;exact (Qzba.length_bytes_data (dec_clock s) s _ _ _ eq_refl eq_refl eq_refl Bytes).
- split;[exact Head|split;[exact Pos|split;[exact Fits|]]].
unfold has_word;cbn [set_var set_locals locals res_var];destruct (FLOOKUP (locals s) (strlit "total"));
split;repeat rewrite FLOOKUP_UPDATE;try rewrite DOMSUB_FLOOKUP_NEQ by discriminate;repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Inductive count_history {F} (p size:word 64) :
state 64 F -> state 64 F -> N -> nat -> Prop :=
| history_end s : count_history p size s s (w2n size) O
| history_item s u t off len enc n :
evaluate(count_body,dec_clock s)=(None,u) ->
observes_encoding (dec_clock s) (p+n2w off)%w enc len ->
off+header_bytes enc<=w2n size -> 0<w2n len -> off+w2n len<=w2n size ->
count_history p size u t (off+w2n len) n ->
count_history p size s t off (Datatypes.S n).

Lemma count_scan_history {F} (s:state 64 F) p size off index :
mapped s -> index<=off -> off<=w2n size ->
has_word s (strlit "p") p -> has_word s (strlit "len") size ->
has_word s (strlit "off") (n2w off) -> has_word s (strlit "count") (n2w index) ->
checks s (While count_guard count_body)
(fun t=>exists n,count_history p size s t off n /\ index+N.of_nat n<=w2n size /\
has_word t (strlit "count") (n2w(index+N.of_nat n))) (fun _=>False).
Proof.
remember (clock s) as fuel;revert s off index Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s off index -> M Id Bound P L O I r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert (G:eval s count_guard=Some(ValWord(if off <? w2n size then n2w 1 else n2w 0))).
{ unfold count_guard;cbn [eval];rewrite O,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by (pose proof (w2n_lt size);lia);reflexivity. }
rewrite G in E;destruct (N.ltb_spec off (w2n size)) as [Lt|End].
- destruct (clock s=?0) eqn:Zero;[injection E as <- <-;exact Logic.I|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in E.
destruct (evaluate(count_body,dec_clock s)) as [out u] eqn:Step.
pose proof (ordinary_code_sound count_body eq_refl _ _ _ Step) as Ordinary.
destruct out as [res|];[destruct res;try contradiction;injection E as <- <-;exact Logic.I|].
destruct (count_iteration (dec_clock s) u p size (n2w off) (n2w index) M P L O I Step)
as (enc & len & Seen & Head & Pos & Fit & O' & I').
assert (Off:w2n(n2w off:word 64)=off) by (rewrite w2n_n2w,N.mod_small;pose proof (w2n_lt size);lia).
rewrite word_sub_w2n,Off in Head,Fit by (apply WORD_LS;lia).
replace len with (n2w(w2n len):word 64) in O' by apply n2w_w2n;rewrite word_add_n2w in O',I'.
pose proof (evaluate_clock _ _ _ _ Step) as Used;cbn [clock dec_clock set_clock] in Used.
assert (Pu:has_word u (strlit "p") p) by (unfold has_word;rewrite (framed_sound (strlit "p") count_body eq_refl _ _ _ Step Logic.I);exact P).
assert (Lu:has_word u (strlit "len") size) by (unfold has_word;rewrite (framed_sound (strlit "len") count_body eq_refl _ _ _ Step Logic.I);exact L).
pose proof (IH (clock u) ltac:(lia) u (off+w2n len) (index+1) eq_refl (mapped_preserved _ _ _ _ Step M) ltac:(lia) ltac:(lia) Pu Lu O' I' _ _ E) as Rec.
destruct r as [res|];[exact Rec|];destruct Rec as (n & H & Max & Count).
exists (Datatypes.S n);split;[eapply history_item;[exact Step|exact Seen|lia|exact Pos|lia|exact H]|].
rewrite Nat2N.inj_succ;replace (index+N.succ(N.of_nat n)) with (index+1+N.of_nat n) by lia;auto.
- injection E as <- <-;replace off with (w2n size) by lia;exists Datatypes.O;split;[constructor|].
cbn;rewrite N.add_0_r;split;[lia|exact I].
Qed.

Definition count_start {F} (s:state 64 F) :=
set_var (strlit "off") (ValWord(n2w 0)) (set_var (strlit "count") (ValWord(n2w 0)) s).
Theorem count_body_history {F} (s t:state 64 F) p size v :
mapped s -> has_word s (strlit "p") p -> has_word s (strlit "len") size ->
evaluate(function_body guestFn_rlp_list_count,s)=(Some(panSem.Return v),t) ->
exists n u,count_history p size (count_start s) u 0 n /\ N.of_nat n<=w2n size /\ v=ValWord(n2w(N.of_nat n)) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros M P L E;unfold function_body in E;cbn [guestFn_rlp_list_count body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
match type of E with context [evaluate(Dec _ _ _ _,_) ]=>rewrite (evaluate_eqn (Dec _ _ _ _)) in E end;cbn [evaluate_body eval] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
change (set_var (strlit "off") (ValWord(n2w 0)) (set_var (strlit "count") (ValWord(n2w 0)) s)) with (count_start s) in E.
match type of E with context [evaluate(While _ _,?st)]=>change st with (count_start s) in E end.
destruct (evaluate(While count_guard count_body,count_start s)) as [out u] eqn:Loop.
assert (Start:has_word (count_start s) (strlit "p") p /\ has_word (count_start s) (strlit "len") size /\
has_word (count_start s) (strlit "off") (n2w 0) /\ has_word (count_start s) (strlit "count") (n2w 0)).
{ unfold count_start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Start as (Pe & Le & Oe & Ie).
pose proof (count_scan_history (count_start s) p size 0 0 M ltac:(lia) ltac:(lia) Pe Le Oe Ie _ _ Loop) as History.
change (While _ _) with (While count_guard count_body) in E.
assert (Sh:bool_decide (One=shape_of (ValWord(n2w 0:word 64)))=true) by (apply bool_decide_spec;reflexivity).
rewrite Sh,Loop in E;destruct out as [res|];[destruct res;try discriminate E;contradiction|].
destruct History as (n & H & Bound & Count).
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Count in E;destruct (_<=?_) eqn:Small;[|discriminate E].
injection E as <- <-;exists n,u;repeat split;auto.
Qed.

Lemma count_lookup : FLOOKUP guest_table (strlit "rlp_list_count")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem list_count_history {F} (s t:state 64 F) p size pc ls sh v :
mapped s -> lookup_code guest_table (strlit "rlp_list_count") [ValWord p;ValWord size]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
exists n u,count_history p size (count_start(set_locals ls s)) u 0 n /\ N.of_nat n<=w2n size /\ v=ValWord(n2w(N.of_nat n)) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros M L E;unfold lookup_code in L;rewrite count_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set (entry:=st) in * end.
apply (count_body_history entry t p size v M);[| |exact E];unfold has_word;cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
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
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8.
Import Qz16f9 Qzbb Qzb9 Qz1c Qz9b Qz16c3.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* A pre-allocation bound on the rlp_list_count result: each counted item starts at an observed
   byte address p+off inside ordinaryDomain (below heapEnd); the offsets strictly increase and
   stay below dimword, so the rank address + (heapEnd if p+off wrapped) strictly increases and
   stays below 2*heapEnd. *)
Definition crank(p:word 64)(o:N):N:=w2n(p+n2w o)%w+(if w2n p+o<?dimword 64 then 0 else heapEnd).
Lemma add_w2n(p:word 64) o:o<dimword 64 ->w2n(p+n2w o)%w=(w2n p+o) mod dimword 64.
Proof. intros Lt;unfold word_add;rewrite !w2n_n2w,(N.mod_small o)by exact Lt;reflexivity. Qed.
Lemma mod_wrap x:dimword 64<=x ->x<2*dimword 64 ->x mod dimword 64=x-dimword 64.
Proof. intros L H;replace x with((x-dimword 64)+1*dimword 64)at 1 by lia;rewrite N.Div0.mod_add;apply N.mod_small;lia. Qed.
Lemma crank_lt(p:word 64) o1 o2:o1<o2 ->o2<dimword 64 ->w2n(p+n2w o1)%w<heapEnd ->w2n(p+n2w o2)%w<heapEnd ->crank p o1<crank p o2.
Proof.
intros Lt Hi A1 A2;unfold crank in *;rewrite(add_w2n p o1),(add_w2n p o2)in * by lia;pose proof(w2n_lt p)as Hp.
destruct(w2n p+o1<?dimword 64)eqn:B1,(w2n p+o2<?dimword 64)eqn:B2;
try apply N.ltb_lt in B1;try apply N.ltb_lt in B2;try apply N.ltb_ge in B1;try apply N.ltb_ge in B2.
- rewrite(N.mod_small(w2n p+o1)),(N.mod_small(w2n p+o2))in * by lia;lia.
- rewrite(N.mod_small(w2n p+o1))in * by lia;lia.
- lia.
- rewrite(mod_wrap(w2n p+o1)),(mod_wrap(w2n p+o2))in * by lia;lia.
Qed.
Lemma load_byte_domain {F}(s:state 64 F) addr b:prefix_byte s addr b ->memaddrs s(byte_align addr).
Proof.
intros(x & H & _);unfold mem_load_byte in H;destruct(memory s(byte_align addr)).
destruct(classical_dec _)as[I|];[exact I|discriminate H].
Qed.
Lemma observed_address {F}(s:state 64 F) addr e len:memaddrs s=ordinaryDomain ->observes_encoding s addr e len ->w2n addr<heapEnd.
Proof.
intros D O;assert(Pb:exists b,prefix_byte s addr b)by(destruct e;destruct O as(Pb & _);eexists;exact Pb).
destruct Pb as(b & Pb);pose proof(load_byte_domain s addr b Pb)as Dm;rewrite D in Dm;exact(proj2(ordinary_byte addr Dm)).
Qed.
Lemma history_rank {F}(p size:word 64)(s t:state 64 F) off n:count_history p size s t off n ->memaddrs s=ordinaryDomain ->
forall m,n=Datatypes.S m ->crank p off+N.of_nat n<=2*heapEnd.
Proof.
induction 1 as[s|s u t off len enc n Run Obs Hd Pos Fit Rest IH];intros D m E;[discriminate E|clear E].
pose proof(w2n_lt size)as Hs.
assert(Du:memaddrs u=ordinaryDomain)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
pose proof(observed_address(dec_clock s)_ _ _ D Obs)as A0.
assert(R0:crank p off<2*heapEnd)by(unfold crank;destruct(_<?_);lia).
destruct n as[|n].
- cbn[N.of_nat];lia.
- specialize(IH Du n eq_refl).
assert(A1:w2n(p+n2w(off+w2n len))%w<heapEnd).
{ inversion Rest;subst;eapply(observed_address(dec_clock u));[exact Du|eassumption]. }
pose proof(crank_lt p off(off+w2n len)ltac:(lia)ltac:(lia)A0 A1)as Lt.
rewrite Nat2N.inj_succ in *;lia.
Qed.
Theorem history_count_bound {F}(p size:word 64)(s t:state 64 F) n:count_history p size s t 0 n ->memaddrs s=ordinaryDomain ->N.of_nat n<=2*heapEnd.
Proof. intros H D;destruct n as[|m];[cbn;lia|pose proof(history_rank p size s t 0 _ H D m eq_refl);lia]. Qed.

(* rlp_list_to_slices: both stores lie in [arr, arr+16*count) with arr the fresh alloc. *)
Definition sl_body:=function_body guestFn_rlp_list_to_slices.
Lemma sl_lookup:exists rtf,FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(sl_body,rtf)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma alloc_lookup':FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma one_word(v:panSem.v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. intros S;destruct(shape_one v S)as([w] & ->);exists w;reflexivity. Qed.
Lemma slot_bytes(I:word 64) k:w2n I<2^60 ->k<16 ->w2n(I*n2w 16+n2w k)%w=16*w2n I+k.
Proof.
intros Hi Hk;replace I with(n2w(w2n I):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small;[lia|].
change(dimword 64)with 18446744073709551616;lia.
Qed.




Example sl_checks:keeps_local(strlit "count")(match sl_body with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true /\
keeps_local(strlit "arr")(match sl_body with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true /\
keeps_local(strlit "p")(match sl_body with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma sl_store_bound {F}(e u:state 64 F) low(P LEN:word 64) de dv dst v:
mapped e ->FLOOKUP(locals e)(strlit "p")=Some(ValWord P) ->FLOOKUP(locals e)(strlit "len")=Some(ValWord LEN) ->
(forall y sh args tl(s:state 64 F),lreach sl_body e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,heap_ptr_at s hp /\low<=w2n hp /\w2n hp<=w2n heap_limit) ->
lreach sl_body e(panLang.Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
low<=w2n dst /\w2n dst+8<=w2n heap_limit /\exists y,v=Val y.
Proof.
intros M Pe Le HA L D V.
destruct sl_checks as(Kc & Ka & Kp).
pose proof L as L0;unfold sl_body in L;cbn[function_body guestFn_rlp_list_to_slices body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd & ls & rt & val & z & En & Run & S1 & S2 & L)];[discriminate E0|].
pose proof En as(vs & Args & Lk & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pe,Le in Args;cbn in Args;injection Args as <-.
rewrite(proj1 M)in Lk.
destruct(list_count_history(dec_clock e)z P LEN bd ls rt val M Lk Run)as(n & c0 & Hist & _ & -> & _ & _).
pose proof(history_count_bound P LEN _ c0 n Hist(proj2 M))as Nb.
set(x1:=set_var(strlit "count")(ValWord(n2w(N.of_nat n)))(set_locals(locals e)z))in L.
destruct(HA _ _ _ _ x1(Qz1029.lrs _ _ _ _ _ _(Qz1029.lr0 _ _)(Qz1029.l_cont _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)))as(hp & Hh & Lh & Uh).
assert(Cx1:code x1=guest_table)by(unfold x1;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M)).
assert(Nx1:FLOOKUP(locals x1)(strlit "count")=Some(ValWord(n2w(N.of_nat n))))by(unfold x1;apply setv_here).
assert(HE:heapEnd<2^40)by(vm_compute;reflexivity).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd2 & ls2 & rt2 & val2 & z2 & En2 & Run2 & _ & _ & L)];[discriminate E0|].
destruct En2 as(vs2 & Args2 & Lk2 & _).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Nx1 in Args2;cbn in Args2;injection Args2 as <-.
unfold lookup_code in Lk2;rewrite Cx1,alloc_lookup' in Lk2;destruct(_ && _)%bool in Lk2;[injection Lk2 as <- <- <-|discriminate Lk2].
lazymatch type of Run2 with evaluate(_,?st)=_=>set(ce:=st)in Run2 end.
assert(Hn:has_word ce(strlit "n")(n2w(N.of_nat n)*n2w 16)%w)by(unfold ce,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return ce z2 _ val2 Cx1 Hn Run2)as(p0 & Hp0 & Room & Lim & -> & _ & _).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;unfold heap_ptr_at in Hh;rewrite Hh in Hp0;injection Hp0 as <-.
assert(Bw:w2n(n2w(N.of_nat n)*n2w 16:word 64)=16*N.of_nat n).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
specialize(Room Uh);rewrite Bw in Room.
set(x2:=set_var(strlit "arr")(ValWord hp)(set_locals(locals x1)z2))in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[discriminate E0|].
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v4 & _ & _ & L)];[discriminate E0|].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & _ & L)]];[discriminate E0| |sfree L].
apply lreach_while_inv in L;destruct L as(w & Wi & [[E0 _]|(wv & G & Nz & Ck & L)]);[discriminate E0|].
assert(Cw:FLOOKUP(locals w)(strlit "count")=Some(ValWord(n2w(N.of_nat n)))).
{ rewrite(witer_keeps _ _ _ _ _ Kc Wi);unfold x2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nx1. }
assert(Aw:FLOOKUP(locals w)(strlit "arr")=Some(ValWord hp)).
{ rewrite(witer_keeps _ _ _ _ _ Ka Wi);unfold x2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(lower_true _ _ _ _ G Nz)as(iv & cv & Ei & Ec & Lt).
cbn[eval]in Ec;rewrite Cw in Ec;injection Ec as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
cbn[eval]in Ei.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdt & lst & rtt & vt & zt & _ & _ & St & _ & L)];[discriminate E0|].
set(x6:=set_var(strlit "total")vt(set_locals(locals(dec_clock w))zt))in L.
assert(I6:FLOOKUP(locals x6)(strlit "i")=Some(ValWord iv))by(unfold x6;rewrite setv_other by discriminate;exact Ei).
assert(A6:FLOOKUP(locals x6)(strlit "arr")=Some(ValWord hp))by(unfold x6;rewrite setv_other by discriminate;exact Aw).
assert(T6:FLOOKUP(locals x6)(strlit "total")=Some vt)by(unfold x6;apply setv_here).
assert(Ofs:forall(X:word 64),w2n hp+w2n X<dimword 64 ->w2n(hp+X)%w=w2n hp+w2n X).
{ intros X Fx;replace X with(n2w(w2n X):word 64)at 1 by apply n2w_w2n;apply frame_slot_offset;exact Fx. }
pose proof(w2n_lt heap_limit)as HL.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
cbn[eval extra.OPT_MMAP]in D;rewrite A6,I6 in D;cbn in D;injection D as <-.
rewrite Ofs,slot_bytes by(try rewrite slot_bytes;lia).
split;[lia|split;[lia|exact(op_val _ _ _ _ V)]].
- destruct(store_eval_frame _ _ _ _ E7)as(L7 & _ & _ & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[discriminate E0| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
cbn[eval extra.OPT_MMAP]in D;rewrite L7,A6,I6 in D;cbn in D;injection D as <-;rewrite add0w.
rewrite Ofs,slot_bytes by(try rewrite slot_bytes;lia).
cbn[eval]in V;rewrite L7,T6 in V;injection V as <-.
split;[lia|split;[lia|exact(shape_one _ St)]].
Qed.

Lemma entry2w {F}(s:state 64 F) f n0 n1 bf rtf args body ls rt:
FLOOKUP guest_table f=Some([(n0,One);(n1,One)],(bf,rtf)) ->code s=guest_table ->
Qz1d0.entry_call s f args body ls rt ->body=bf /\exists w0 w1,ls=(FEMPTY |++ list.ZIP([n0;n1],[ValWord w0;ValWord w1])).
Proof.
intros Fn C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,Fn in Lk.
destruct(_ && _)%bool eqn:Lc in Lk;[|discriminate Lk];injection Lk as <- <- _.
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _ (_::_) _ |- _=>inversion Hr;subst;clear Hr end.
match goal with Hr:LIST_REL _ [] _ |- _=>inversion Hr;subst;clear Hr end.
split;[reflexivity|].
repeat match goal with Hs:snd _=shape_of _ |- _=>cbn[snd]in Hs end.
repeat match goal with Hs:shape_of ?x=One |- _=>destruct(one_word x Hs)as(?w & ->);clear Hs
| Hs:One=shape_of ?x |- _=>destruct(one_word x(eq_sym Hs))as(?w & ->);clear Hs end.
do 2 eexists;reflexivity.
Qed.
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
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* htab header stores: in every htab-family activation, a store to t+c (c<=80, t the table
   parameter, never reassigned) writes one word inside the 88-byte table header. *)
Definition hfams:list funname:=List.map strlit ["htab_set";"htab_del";"htab_new_leaf";"htab_new_internal";"htab_new_node";"htab_grow"].
Definition hdr_de(de:exp 64):bool:=match de with
| Op asm.Add[Var Local x;panLang.Const c]=>bool_decide(x=strlit "t") && N.leb(w2n c)80 |_=>false end.
Lemma hdr_de_sound de:hdr_de de=true ->exists c,de=Op asm.Add[Var Local(strlit "t");panLang.Const c] /\w2n c<=80.
Proof.
intros H;unfold hdr_de in H;gdestr H.
apply andb_true_iff in H as(H1 & H2);apply bool_decide_spec in H1;apply N.leb_le in H2;subst;eexists;split;[reflexivity|exact H2].
Qed.
Fixpoint shk(se:senv)(p:prog 64):bool:=match p with
| Seq a b=>shk se a && shk se b
| If _ a b=>shk se a && shk se b
| While _ b=>shk se b
| Dec y sh _ b=>shk((y,sh)::se)b
| DecCall y sh _ _ b=>shk((y,sh)::se)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>shk(srem key se)h |_=>true end
| panLang.Store de dv=>negb(hdr_de de) || match vsz se dv with Some 1=>true |_=>false end
| _=>true end.
Section SH.
Context {F:Type}(b:prog 64)(e:state 64 F).
Lemma shk_step se p(s:state 64 F) q u:shk se p=true ->sok se s ->lchild p s q u ->exists se',shk se' q=true /\sok se' u.
Proof.
intros A So L.
destruct L;cbn[shk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se);split;[exact A|].
lazymatch goal with Hs:sh=shape_of val |- _=>exact(sok_cons se s x sh val So(eq_sym Hs)) end.
- exists se;split;[tauto|exact So].
- exists se;split;[tauto|exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H(or_introl eq_refl)))].
- exists se;split;[destruct(negb _);tauto|exact So].
- exists se;split;[exact A|intros x sh G;exact(So x sh G)].
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se;split;[cbn[shk];exact A|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- exists(srem key se);split;[exact A|].
apply(sok_rem se s _ key So);intros x N;rewrite setv_other by(intro Q;exact(N(eq_sym Q)));reflexivity.
- assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exists((key,sh)::se);split;[exact A|exact(sok_cons se _ key sh val So' ltac:(assumption))].
Qed.
Theorem shk_store se de dv(s:state 64 F) v:shk se b=true ->sok se e ->lreach b e(panLang.Store de dv)s ->hdr_de de=true ->
eval s dv=Some v ->LENGTH(flatten v)=1.
Proof.
intros A So R Hd V.
assert(G:exists se',shk se'(panLang.Store de dv)=true /\sok se' s).
{ clear Hd V;induction R as[|p s0 q u R IH L];[exists se;auto|].
destruct IH as(se' & A' & S');exact(shk_step se' p s0 q u A' S' L). }
destruct G as(se' & A' & S');cbn[shk]in A';rewrite Hd in A';cbn in A'.
destruct(vsz se' dv)as[[|[k|k|]]|]eqn:Vs;try discriminate A'.
exact(vsz_sound se' s dv v 1 S' V Vs).
Qed.
End SH.
Lemma len1_misses(a dst:word 64) v:LENGTH(flatten v)=1 ->a<>dst ->misses_words a dst(flatten v).
Proof. intros L D;destruct(flatten v)as[|x[|y r]];cbn in L;[discriminate L|exact(conj D I)|exfalso;cbn in L;lia]. Qed.
Example hfams_checks:forallb(fun f=>match FLOOKUP guest_table f with
| Some(((x,One)::_),(bd,_))=>bool_decide(x=strlit "t") && forallb(kok(strlit "t"))(subs bd) && shk(params f)bd |_=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hfam_entry {F}(s:state 64 F) f args b ls rt:In f hfams ->code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->
(exists ps rf,FLOOKUP guest_table f=Some(((strlit "t",One)::ps),(b,rf))) /\forallb(kok(strlit "t"))(subs b)=true /\shk(params f)b=true.
Proof.
intros I C(vs & _ & Lk & _).
pose proof(proj1(forallb_forall _ _)hfams_checks f I)as K;cbv beta in K.
unfold lookup_code in Lk;rewrite C in Lk.
destruct(FLOOKUP guest_table f)as[[ps0[bd rf]]|]eqn:Fl;[|discriminate K].
destruct ps0 as[|[x sh] ps];[discriminate K|];destruct sh;try discriminate K.
apply andb_true_iff in K as(K & Sh);apply andb_true_iff in K as(Kx & Kt);apply bool_decide_spec in Kx;subst x.
destruct(_ && _)%bool in Lk;[injection Lk as <- _ _|discriminate Lk].
split;[exists ps,rf;reflexivity|split;[exact Kt|exact Sh]].
Qed.
(* A header store of an htab activation whose t has header [T,T+88) apart from a misses a. *)
Theorem htab_header_misses {F}(s u:state 64 F) f args b ls rt T(a:word 64) de dv dst v:
In f hfams ->code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->
FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "t")=Some(ValWord T) ->(w2n a+8<=w2n T \/w2n T+88<=w2n a) ->w2n T+88<=dimword 64 ->
lreach b(set_locals ls(dec_clock s))(panLang.Store de dv)u ->hdr_de de=true ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros I C En Te Apart Fit L Hd D V.
destruct(hfam_entry s f args b ls rt I C En)as(_ & Kt & Sh).
destruct(lreach_keeps _ _ _ _ _ Kt L)as[Sf|Eq];[discriminate Sf|].
assert(Tu:has_word u(strlit "t")T)by(unfold has_word;rewrite Eq;exact Te).
pose proof(shk_store b _ _ _ _ _ _ Sh(entry_sok s f args b ls rt C En)L Hd V)as Len.
destruct(hdr_de_sound _ Hd)as(c & -> & Hc).
pose proof(add_local _ _ _ _ _ Tu D)as ->;rewrite(proj1 WORD_ADD_0).
apply len1_misses;[exact Len|].
intro E;apply(f_equal w2n)in E;rewrite<-(n2w_w2n c)in E;rewrite frame_slot_offset in E by lia;lia.
Qed.

(* Reduction to external htab entries: nested htab calls pass the same t. *)
Definition hmem(g:funname):bool:=existsb(fun h=>bool_decide(h=g))hfams.
Lemma hmem_in g:hmem g=true ->In g hfams.
Proof. unfold hmem;intros H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst;exact I. Qed.
Lemma in_hmem g:In g hfams ->hmem g=true.
Proof. intros I;unfold hmem;apply existsb_exists;exists g;split;[exact I|apply bd_true;reflexivity]. Qed.
Definition hcall_ok(q:prog 64):bool:=match q with
| panLang.Call _ g args|DecCall _ _ g args _=>negb(hmem g) || match args with Var Local x::_=>bool_decide(x=strlit "t") |_=>false end
| _=>true end.
Example hcalls_checks:forallb(fun f=>match FLOOKUP guest_table f with Some(_,(bd,_))=>forallb hcall_ok(subs bd) |None=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hfam_t_value {F}(s:state 64 F) g x rest b ls rt:In g hfams ->code s=guest_table ->
Qz1d0.entry_call s g(Var Local x::rest)b ls rt ->FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "t")=FLOOKUP(locals s)x.
Proof.
intros I C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C in Lk.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local x))as[v0|]eqn:E0;cbn in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as <-.
cbn[eval]in E0;rewrite E0.
unfold hfams in I;cbn in I;
repeat destruct I as[<-|I];try contradiction;
(lazymatch type of Lk with context[FLOOKUP guest_table ?f]=>
let D:=fresh in assert(D:exists ps,FLOOKUP guest_table f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps & D);
pose proof D as D';vm_compute in D';injection D' as <-;rewrite D in Lk end);
destruct(_ && _)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _ <- _;
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr;
repeat match goal with Hr:LIST_REL _ (_::_) _ |- _=>inversion Hr;subst;clear Hr end;
try match goal with Hr:LIST_REL _ [] _ |- _=>inversion Hr;subst;clear Hr end;
cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition kstrict(k:varname)(p:prog 64):bool:=match p with
| Seq a _=>keeps_local k a
| While _ b=>keeps_local k b
| Dec x _ _ _|DecCall x _ _ _ _=>negb(bool_decide(x=k))
| panLang.Call(Some(_,Some(_,(key,_))))_ _=>negb(bool_decide(key=k))
| _=>true end.
Lemma lreach_strict {F} k root(e:state 64 F) q u:forallb(kstrict k)(subs root)=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros Ok;induction 1 as[|p s q u R IH L];[reflexivity|rewrite<-IH].
pose proof(proj1(forallb_forall _ _)Ok _(lreach_sub _ _ _ _ R))as Kp.
destruct L;cbn[kstrict]in Kp.
- apply setv_other;intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp.
- reflexivity.
- exact(keeps_local_sound k(p,s)Kp None u H(or_introl eq_refl)).
- reflexivity.
- reflexivity.
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>
exact(keeps_local_sound k(p,dec_clock s)Kp r u Ev ltac:(destruct Hr as[-> | ->];[left|right;right];reflexivity)) end.
- rewrite setv_other;[reflexivity|intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp].
- rewrite setv_other;[reflexivity|intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp].
Qed.


Definition htab_apart {F}(a:word 64)(e:state 64 F):=exists T,FLOOKUP(locals e)(strlit "t")=Some(ValWord T) /\
(w2n a+8<=w2n T \/w2n T+88<=w2n a) /\w2n T+88<=dimword 64.
Definition ext_call {F}(en:state 64 F) p(s:state 64 F):=lreach message_wrapper en p s \/
exists p' s' g args' b' ls' rt',reached message_wrapper en p' s' /\calls_here p' g args' /\~In g hfams /\
Qz1d0.entry_call s' g args' b' ls' rt' /\lreach b'(set_locals ls'(dec_clock s'))p s.
(* The premise: htab activations entered from outside the htab family have their header apart. *)
Definition htab_entries_apart {F}(en:state 64 F)(a:word 64):=forall p s f args b ls rt,ext_call en p s ->calls_here p f args ->In f hfams ->
Qz1d0.entry_call s f args b ls rt ->htab_apart a(set_locals ls(dec_clock s)).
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
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* htab allocation stores (htab_new_leaf, htab_new_internal): post-state of htab_new_node. *)
Lemma insertion_leaf_layout {F}(s:state 64 F) tab keys nodes order pos size stride cap(idx:word 64):
insertion_table_layout s tab keys nodes order pos size stride cap ->w2n idx<=cap ->size+32<dimword 64 ->
leaf_array_layout s tab idx size stride keys nodes order pos cap.
Proof.
intros(R & Lk & Rk & P & W & S0 & S8 & S32 & S40 & S24 & S48) I Sz.
refine(conj R(conj I(conj P(conj Lk(conj _(conj Sz(conj S0(conj S8(conj S32(conj S40(conj S24 S48)))))))))));nia.
Qed.
Lemma leaf_layout_frame {F}(s t:state 64 F) tab idx size stride keys nodes order pos cap:
leaf_array_layout s tab idx size stride keys nodes order pos cap ->memaddrs t=memaddrs s ->
(forall off,off=0 \/off=8 \/off=24 \/off=32 \/off=40 \/off=48 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->
leaf_array_layout t tab idx size stride keys nodes order pos cap.
Proof.
intros(R & I & P & Lk & Rk & Sz & S0 & S8 & S32 & S40 & S24 & S48) D Fr.
assert(K:forall off w,off=0 \/off=8 \/off=24 \/off=32 \/off=40 \/off=48 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w O(Ma & G);split;[rewrite D;exact Ma|unfold gas_cell;rewrite Fr by exact O;exact G]. }
exact(conj R(conj I(conj P(conj Lk(conj Rk(conj Sz(conj(K 0 _ ltac:(tauto)S0)(conj(K 8 _ ltac:(tauto)S8)
(conj(K 32 _ ltac:(tauto)S32)(conj(K 40 _ ltac:(tauto)S40)(conj(K 24 _ ltac:(tauto)S24)(K 48 _ ltac:(tauto)S48)))))))))))).
Qed.
Lemma off_ne(tab:word 64) o1 o2:o1<88 ->o2<88 ->o1<>o2 ->w2n tab+88<=dimword 64 ->(tab+n2w o1)%w<>(tab+n2w o2)%w.
Proof. intros H1 H2 N Fit E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. Qed.
(* The htab_new_node entry premise (a transient state between calls is allowed). *)
Definition node_ready {F}(s:state 64 F) tab keys nodes order pos size stride cap free next heap:=
code s=guest_table /\has_word s(strlit "t")tab /\insertion_table_layout s tab keys nodes order pos size stride cap /\
node_header s tab free next cap stride /\heap_ptr_at s heap /\w2n tab+88<=w2n heap /\w2n heap<=w2n heap_limit /\
cap<dimword 64 /\growth_fits cap stride /\allocated_growth_fits cap stride /\size+32<dimword 64 /\w2n next<=cap+1 /\
(cap<w2n next ->w2n next<=2*cap /\w2n pos<=2*cap) /\
(free<>n2w 0 ->exists frontier live rest,free_node_pool s tab nodes frontier live(free::rest) /\nodes_separate tab nodes cap /\
w2n frontier<=cap+1 /\memaddrs s(node_field_word nodes free(n2w 0))).
Theorem node_post {F}(s t:state 64 F) tab keys nodes order pos size stride cap free next heap ret:
node_ready s tab keys nodes order pos size stride cap free next heap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists idx keys' nodes' order' cap',ret=ValWord idx /\leaf_array_layout t tab idx size stride keys' nodes' order' pos cap' /\
((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool) Run.
pose proof Lay as((NL & NR & OR) & KL & KR & PB & SW & S0 & S8 & S32 & S40 & S24 & S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+ assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w /\gas_cell s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(allocate_unused_node s t tab next(n2w cap)ret T Hd Bn Run)as(-> & _ & Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|left;reflexivity]].
apply(leaf_layout_frame s t _ _ _ _ _ _ _ _ _(insertion_leaf_layout s _ _ _ _ _ _ _ _ next Lay Le Sz)).
* exact(proj1(evaluate_invariants _ _ _ _ Run)).
* intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+ destruct(Gr Gt)as(Ub & Pb).
destruct(unused_allocation_header s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> & _).
assert(Sl:growth_leaf_slots s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(grown_node_leaf_layout s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl
(conj Gt Ub)Pb SW Sz Run)as(nodes' & order' & L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|right]].
pose proof L' as((NL' & NR' & OR') & _ & _ & KL' & KR' & _);lia.
- destruct(Pool Fz)as(frontier & live & rest & Pl & Sep & Fr0 & Acc).
destruct(pop_free_node s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> & _ & _ & _ & _ & Fr).
pose proof Pl as(_ & _ & All & _);inversion All as[|? ? [In0 _] _];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|left;reflexivity]].
apply(leaf_layout_frame s t _ _ _ _ _ _ _ _ _(insertion_leaf_layout s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.

(* Shape tracking for the stores selected by a syntactic predicate. *)
Fixpoint shkp(P:exp 64->bool)(se:senv)(p:prog 64):bool:=match p with
| Seq a b=>shkp P se a && shkp P se b
| If _ a b=>shkp P se a && shkp P se b
| While _ b=>shkp P se b
| Dec y sh _ b=>shkp P((y,sh)::se)b
| DecCall y sh _ _ b=>shkp P((y,sh)::se)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>shkp P(srem key se)h |_=>true end
| panLang.Store de dv=>negb(P de) || match vsz se dv with Some 1=>true |_=>false end
| _=>true end.
Section SHP.
Context {F:Type}(P:exp 64->bool)(b:prog 64)(e:state 64 F).
Lemma shkp_step se p(s:state 64 F) q u:shkp P se p=true ->sok se s ->lchild p s q u ->exists se',shkp P se' q=true /\sok se' u.
Proof.
intros A So L.
destruct L;cbn[shkp]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se);split;[exact A|].
lazymatch goal with Hs:sh=shape_of val |- _=>exact(sok_cons se s x sh val So(eq_sym Hs)) end.
- exists se;split;[tauto|exact So].
- exists se;split;[tauto|exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H(or_introl eq_refl)))].
- exists se;split;[destruct(negb _);tauto|exact So].
- exists se;split;[exact A|intros x sh G;exact(So x sh G)].
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se;split;[cbn[shkp];exact A|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- exists(srem key se);split;[exact A|].
apply(sok_rem se s _ key So);intros x N;rewrite setv_other by(intro Q;exact(N(eq_sym Q)));reflexivity.
- assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exists((key,sh)::se);split;[exact A|exact(sok_cons se _ key sh val So' ltac:(assumption))].
Qed.
Theorem shkp_store se de dv(s:state 64 F) v:shkp P se b=true ->sok se e ->lreach b e(panLang.Store de dv)s ->P de=true ->
eval s dv=Some v ->LENGTH(flatten v)=1.
Proof.
intros A So R Hd V.
assert(G:exists se',shkp P se'(panLang.Store de dv)=true /\sok se' s).
{ clear Hd V;induction R as[|p s0 q u R IH L];[exists se;auto|].
destruct IH as(se' & A' & S');exact(shkp_step se' p s0 q u A' S' L). }
destruct G as(se' & A' & S');cbn[shkp]in A';rewrite Hd in A';cbn in A'.
destruct(vsz se' dv)as[[|[k|k|]]|]eqn:Vs;try discriminate A'.
exact(vsz_sound se' s dv v 1 S' V Vs).
Qed.
End SHP.
(* The B/C sites of the allocators: node fields of n (offsets <=24) and the order slot of pos. *)
Definition bc_de(de:exp 64):bool:=match de with
| Op asm.Add[Var Local x;Panop Mul[Var Local k;panLang.Const c32];panLang.Const c]=>
bool_decide(x=strlit "nodes") && bool_decide(k=strlit "n") && N.eqb(w2n c32)32 && N.leb(w2n c)24
| Op asm.Add[panLang.Load One(Op asm.Add[Var Local x;panLang.Const c48]);Panop Mul[Var Local k;panLang.Const c8]]=>
bool_decide(x=strlit "t") && N.eqb(w2n c48)48 && bool_decide(k=strlit "pos") && N.eqb(w2n c8)8
| _=>false end.
Lemma memcpy_call_cell {F}(s t:state 64 F) args a:code s=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")args,s)=(None,t) ->memcpy_avoids s args a ->
memory t a=memory s a /\locals t=locals s /\memaddrs t=memaddrs s.
Proof.
intros C E Av;pose proof E as E0.
destruct(ordinary_call_exit _ _ _ _ _ E I)as(vs & p & ls & rt & v & u & Args & L & Run & _ & ->).
assert(Ck:clock s<>0).
{ intro Z;rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite Args,L in E0;rewrite(proj2(N.eqb_eq _ _)Z)in E0;discriminate E0. }
assert(En:Qz1d0.entry_call s(strlit "memcpy")args p ls rt)by(exists vs;exact(conj Args(conj L Ck))).
split;[|split;[reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))]].
exact(run_memory_cell p(set_locals ls(dec_clock s))a C(memcpy_summary s args p ls rt a C En Av)(p,set_locals ls(dec_clock s))(reached_root _ _)(Qz256.checked_callee _ _ _ _ _ _ C En)_ u Run).
Qed.

Definition alloc_ready {F}(e:state 64 F)(a:word 64):=exists tab keys nodes order pos size stride cap free next heap,
node_ready e tab keys nodes order pos size stride cap free next heap /\w2n a+8<=w2n heap /\
(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a).
Definition alloc_store_layout {F}(e:state 64 F)(a:word 64):=exists tab keys nodes order pos size stride cap free next heap,
node_ready e tab keys nodes order pos size stride cap free next heap /\
(w2n a+8<=w2n heap \/ w2n heap_limit<=w2n a) /\
(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a).


Lemma alloc_store_layout_high {F}(e:state 64 F) tab keys nodes order pos size stride cap free next heap a:
node_ready e tab keys nodes order pos size stride cap free next heap ->w2n heap_limit<=w2n a ->alloc_store_layout e a.
Proof.
intros Ready High;pose proof Ready as(_ & _ & ((NL & NR & OR) & _) & _).
exists tab,keys,nodes,order,pos,size,stride,cap,free,next,heap.
split;[exact Ready|split;[right;exact High|split;right;lia]].
Qed.
Lemma nn_lookup:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma node_ready_call {F}(e:state 64 F) tab keys nodes order pos size stride cap free next heap bd ls rt:
node_ready e tab keys nodes order pos size stride cap free next heap ->
Qz1d0.entry_call e(strlit "htab_new_node")[Var Local(strlit "t")]bd ls rt ->
bd=function_body guestFn_htab_new_node /\node_ready(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool)(vs & Args & Lk & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T;rewrite T in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite C,nn_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr & live & rest & (H72 & Nd & All & Links) & Sep & Fr & Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(pool_links_frame e(set_locals(FEMPTY |++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma node_dst_apart(a nodes0 nodes' idx c:word 64)(cap0 cap' heap:N):
w2n nodes'+(cap'+1)*32<=dimword 64 ->w2n idx<=cap' ->w2n c<=24 ->w2n a+8<=heap ->
((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/heap<=w2n nodes') ->
w2n a+8<=w2n(node_field_word nodes' idx c) \/w2n(node_field_word nodes' idx c)+8<=w2n a.
Proof.
intros Fit I C Hp Cases;rewrite bounded_node_field with(cap:=cap')by(try lia;exact Fit).
destruct Cases as[([= -> ->] & [L|R])|L];lia.
Qed.
Example int_checks:let b:=function_body guestFn_htab_new_internal in
shkp bc_de(params(strlit "htab_new_internal"))b=true /\forallb(kstrict(strlit "n"))(subs(match b with DecCall _ _ _ _ q=>q|_=>panLang.Skip end))=true /\
forallb(kstrict(strlit "nodes"))(subs(match b with DecCall _ _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end))=true /\
forallb(fun q=>match q with panLang.Store de _=>negb(bc_de de) ||
match de with Op asm.Add[Var Local _;_;_]=>true |_=>false end |_=>true end)(subs b)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma bc_node_form de:bc_de de=true ->match de with Op asm.Add[Var Local _;_;_]=>true |_=>false end=true ->
exists c32 c,de=Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const c32];panLang.Const c] /\w2n c32=32 /\w2n c<=24.
Proof.
intros H Shape;unfold bc_de in H;gdestr H;try discriminate Shape.
repeat rewrite andb_true_iff in H;destruct H as(((H1 & H2) & H3) & H4).
apply bool_decide_spec in H1,H2;apply N.eqb_eq in H3;apply N.leb_le in H4;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma c32_word(c32:word 64):w2n c32=32 ->c32=n2w 32.
Proof. intros H;apply w2n_11;rewrite H;reflexivity. Qed.
Lemma node_eval {F}(s:state 64 F) nodes idx c32 c dst:FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes) ->
FLOOKUP(locals s)(strlit "n")=Some(ValWord idx) ->w2n c32=32 ->
eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const c32];panLang.Const c])=Some(ValWord dst) ->
dst=node_field_word nodes idx c.
Proof.
intros Hn Hi C32 E;rewrite(c32_word c32 C32)in E;cbn[eval extra.OPT_MMAP]in E;rewrite Hn,Hi in E;cbn in E;injection E as <-.
unfold node_field_word;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem int_store_layout {F}(e u:state 64 F)(a:word 64) de dv dst v:alloc_store_layout e a ->sok(params(strlit "htab_new_internal"))e ->
lreach(function_body guestFn_htab_new_internal)e(panLang.Store de dv)u ->bc_de de=true ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros(tab & keys & nodes & order & pos & size & stride & cap & free & next & heap & Rd & Ah & An & Ao) So L Bc D V.
destruct int_checks as(Sh & Kn & Kno & Site).
pose proof(shkp_store bc_de _ e _ de dv u v Sh So L Bc V)as Len.
pose proof(proj1(forallb_forall _ _)Site _(lreach_sub _ _ _ _ L))as Sd;cbv beta iota in Sd;rewrite Bc in Sd;cbn in Sd.
destruct(bc_node_form de Bc Sd)as(c32 & c & -> & C32 & Cb).
pose proof Rd as(C & T & _).
cbn[function_body guestFn_htab_new_internal body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd & ls & rt & val & z & En & Run & S1 & S2 & L)];[discriminate E0|].
destruct(node_ready_call e _ _ _ _ _ _ _ _ _ _ _ bd ls rt Rd En)as(-> & Rd').
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx & keys' & nodes' & order' & cap' & -> & Lay' & Arr).
pose proof Lay' as((NL & NR & OR) & Ix & _ & _ & _ & _ & _ & _ & _ & S40 & _ & _).
pose proof(lreach_strict _ _ _ _ _ Kn L)as Nu;rewrite setv_here in Nu.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(nv & Ev & _ & L)];[discriminate E0|].
assert(T1:has_word(set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))(strlit "t")tab)by(apply hw_other;[discriminate|exact T]).
pose proof(load_local _ _ _ _ _ T1 Ev)as Nv;rewrite add0w in Nv.
change(memory(set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))(tab+n2w 40)%w)with(gas_cell z tab 40)in Nv.
rewrite(proj2 S40)in Nv;subst nv.
pose proof(lreach_strict _ _ _ _ _ Kno L)as Nod;rewrite setv_here in Nod.
pose proof(node_eval u nodes' idx c32 c dst Nod Nu C32 D)as ->.
apply len1_misses;[exact Len|].
pose proof(w2n_lt heap_limit)as HL.
assert(Cases:(nodes',cap')=(nodes,cap) /\(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) \/w2n heap<=w2n nodes').
{ destruct Arr as[Eq|(_ & Hn & _)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact An]|right;exact Hn]. }
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;rewrite bounded_node_field with(cap:=cap')in Eq by lia;lia].
destruct(node_dst_apart a nodes nodes' idx c cap cap'(w2n heap)ltac:(lia)Ix Cb Ah Cases)as[Lo|Hi];intro E;subst a;lia.
Qed.




Example leaf_checks:let b:=function_body guestFn_htab_new_leaf in
shkp bc_de(params(strlit "htab_new_leaf"))b=true /\forallb(kstrict(strlit "n"))(subs(match b with DecCall _ _ _ _ q=>q|_=>panLang.Skip end))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma node_store_keeps {F}(x y:state 64 F) nodes idx c dv0(cell:word 64) cap:
FLOOKUP(locals x)(strlit "nodes")=Some(ValWord nodes) ->FLOOKUP(locals x)(strlit "n")=Some(ValWord idx) ->
w2n nodes+(cap+1)*32<=dimword 64 ->w2n idx<=cap ->w2n c<32 ->w2n cell+8<=w2n nodes ->
(forall v0,eval x dv0=Some v0 ->LENGTH(flatten v0)=1) ->
evaluate(panLang.Store(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const(n2w 32)];panLang.Const c])dv0,x)=(None,y) ->
memory y cell=memory x cell /\locals y=locals x /\memaddrs y=memaddrs x.
Proof.
intros Hn Hi Fit I C Below Len E.
destruct(store_eval_frame _ _ _ _ E)as(Lc & _ & _ & Mx).
split;[|split;[exact Lc|]].
- apply Mx;intros dst0 v0 D0 V0.
pose proof(node_eval x nodes idx(n2w 32)c dst0 Hn Hi eq_refl D0)as ->.
apply len1_misses;[exact(Len _ V0)|].
intro Q;apply(f_equal w2n)in Q;rewrite(bounded_node_field nodes idx c cap Fit I C)in Q;lia.
- exact(proj1(evaluate_invariants _ _ _ _ E)).
Qed.
Lemma panop_val {F}(s:state 64 F) op es v:eval s(Panop op es)=Some v ->LENGTH(flatten v)=1.
Proof.
intros E;cbn[eval]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E.
all:destruct(pan_op _ _);cbn in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Example leaf_more:let b:=function_body guestFn_htab_new_leaf in
forallb(kstrict(strlit "nodes"))(subs(match b with DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _ q))))=>q|_=>panLang.Skip end))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma const_len {F}(s:state 64 F) c v:eval s(panLang.Const c)=Some v ->LENGTH(flatten v)=1.
Proof. intros E;cbn in E;injection E as <-;reflexivity. Qed.
Lemma var_len {F}(s:state 64 F) k w v:FLOOKUP(locals s)k=Some(ValWord w) ->eval s(Var Local k)=Some v ->LENGTH(flatten v)=1.
Proof. intros H E;cbn[eval]in E;rewrite H in E;injection E as <-;reflexivity. Qed.
Lemma bc_order_form de:bc_de de=true ->match de with Op asm.Add[Var Local _;_;_]=>true |_=>false end=false ->
exists c48 c8,de=Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c48]);Panop Mul[Var Local(strlit "pos");panLang.Const c8]] /\
w2n c48=48 /\w2n c8=8.
Proof.
intros H Shape;unfold bc_de in H;gdestr H;try discriminate Shape.
repeat rewrite andb_true_iff in H;destruct H as(((H1 & H2) & H3) & H4).
apply bool_decide_spec in H1,H3;apply N.eqb_eq in H2,H4;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma order_eval {F}(s:state 64 F) tab ord p c48 c8 dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->
memory s(tab+n2w 48)%w=Word ord ->FLOOKUP(locals s)(strlit "pos")=Some(ValWord p) ->w2n c48=48 ->w2n c8=8 ->
eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c48]);Panop Mul[Var Local(strlit "pos");panLang.Const c8]])=Some(ValWord dst) ->
dst=(ord+(p*n2w 8+n2w 0))%w.
Proof.
intros Ht Mo Hp C48 C8 E;rewrite(w2n_11 c48(n2w 48))in C48 by(rewrite C48;reflexivity);rewrite(w2n_11 c8(n2w 8))in C8 by(rewrite C8;reflexivity).
subst c48 c8;cbn[eval extra.OPT_MMAP]in E;rewrite Ht,Hp in E;cbn in E.
destruct(classical_dec _);[|discriminate E].
rewrite add0w,Mo in E;cbn in E;injection E as <-;reflexivity.
Qed.
Theorem leaf_store_layout {F}(e u:state 64 F)(a:word 64) de dv dst v:alloc_store_layout e a ->sok(params(strlit "htab_new_leaf"))e ->
lreach(function_body guestFn_htab_new_leaf)e(panLang.Store de dv)u ->bc_de de=true ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros(tab & keys & nodes & order & pos & size & stride & cap & free & next & heap & Rd & Ah & An & Ao) So L Bc D V.
destruct leaf_checks as(Sh & Kn);pose proof leaf_more as Kno.
pose proof(shkp_store bc_de _ e _ de dv u v Sh So L Bc V)as Len.
pose proof Rd as(C & T & Lay0 & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool).
assert(Str:stride<dimword 64)by(pose proof(Fit stride(or_introl eq_refl));nia).
pose proof(w2n_lt heap_limit)as HL.
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vval & Lv & Sv).
cbn[function_body guestFn_htab_new_leaf body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd & ls & rt & val & z & En & Run & _ & _ & L)];[discriminate E0|].
destruct(node_ready_call e _ _ _ _ _ _ _ _ _ _ _ bd ls rt Rd En)as(-> & Rd').
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx & keys' & nodes' & order' & cap' & -> & Lay' & Arr).
pose proof Lay' as((NL & NR & OR) & Ix & Pc & KL & KR & SzL & S0 & S8 & S32 & S40 & S24 & S48).
pose proof(lreach_strict _ _ _ _ _ Kn L)as Nu;rewrite setv_here in Nu.
set(x1:=set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))in L.
assert(T1:has_word x1(strlit "t")tab)by(apply hw_other;[discriminate|exact T]).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(kv & Ek & _ & L)];[discriminate E0|].
pose proof(load_local _ _ _ _ _ T1 Ek)as Kv;rewrite add0w in Kv.
change(memory x1(tab+n2w 0)%w)with(gas_cell z tab 0)in Kv;rewrite(proj2 S0)in Kv;subst kv.
set(x2:=set_var(strlit "klen")(ValWord(n2w size))x1)in L.
assert(T2:has_word x2(strlit "t")tab)by(apply hw_other;[discriminate|exact T1]).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(sv & Es & _ & L)];[discriminate E0|].
pose proof(load_local _ _ _ _ _ T2 Es)as Svv;rewrite add0w in Svv.
change(memory x2(tab+n2w 8)%w)with(gas_cell z tab 8)in Svv;rewrite(proj2 S8)in Svv;subst sv.
set(x3:=set_var(strlit "stride")(ValWord(n2w stride))x2)in L.
assert(T3:has_word x3(strlit "t")tab)by(apply hw_other;[discriminate|exact T2]).
assert(C3:code x3=guest_table).
{ unfold x3,x2,x1;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C. }
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[discriminate E0|sfree L|].
assert(A1:eval x3(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 32)]);Panop Mul[Var Local(strlit "n");Var Local(strlit "stride")]])
=Some(ValWord(keys'+(idx*n2w stride+n2w 0)))%w).
{ cbn[eval extra.OPT_MMAP];unfold has_word in T3;rewrite T3;cbn.
destruct(classical_dec _)as[Dm|Nd].
- rewrite add0w;change(memory z(tab+n2w 32)%w)with(gas_cell z tab 32);rewrite(proj2 S32);cbn;reflexivity.
- exfalso;apply Nd;rewrite add0w;exact(proj1 S32). }
assert(Kw:w2n(keys'+(idx*n2w stride+n2w 0))%w=w2n keys'+w2n idx*stride).
{ rewrite(proj1 WORD_ADD_0).
replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,frame_slot_offset;[reflexivity|].
assert(w2n idx*stride<=w2n idx*stride)by lia;lia. }
assert(Mc:forall cell:word 64,w2n cell+8<=w2n tab+88 ->memory x4 cell=memory x3 cell /\locals x4=locals x3 /\memaddrs x4=memaddrs x3).
{ intros cell Cl;apply(memcpy_call_cell x3 x4 _ cell C3 E4).
intros d src ln A;cbn[extra.OPT_MMAP]in A;rewrite A1 in A.
assert(Kl:eval x3(Var Local(strlit "klen"))=Some(ValWord(n2w size))).
{ cbn[eval];unfold x3;rewrite setv_other by discriminate;unfold x2;apply setv_here. }
rewrite Kl in A;destruct(eval x3(Var Local(strlit "key")))as[kv|];cbn in A;[|discriminate A].
injection A as <- _ <-.
rewrite w2n_n2w,N.mod_small by lia;rewrite Kw.
assert(w2n idx*stride<=w2n idx*stride)by lia.
split;[lia|split;[lia|left;lia]]. }
destruct(Mc tab ltac:(lia))as(_ & L4 & _).
assert(T4:has_word x4(strlit "t")tab)by(unfold has_word;rewrite L4;exact T3).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(nv & En4 & _ & L)];[discriminate E0|].
pose proof(load_local _ _ _ _ _ T4 En4)as Nv;rewrite add0w in Nv.
rewrite(proj1(Mc(tab+n2w 40)%w ltac:(rewrite frame_slot_offset by lia;lia)))in Nv.
change(memory x3(tab+n2w 40)%w)with(gas_cell z tab 40)in Nv;rewrite(proj2 S40)in Nv;subst nv.
pose proof(lreach_strict _ _ _ _ _ Kno L)as Nod;rewrite setv_here in Nod.
assert(Cases:(nodes',cap')=(nodes,cap) /\(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) \/w2n heap<=w2n nodes').
{ destruct Arr as[Eq|(_ & Hn & _)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact An]|right;exact Hn]. }
destruct(match de with Op asm.Add[Var Local _;_;_]=>true |_=>false end)eqn:Form.
- destruct(bc_node_form de Bc Form)as(c32 & c & -> & C32 & Cb).
pose proof(node_eval u nodes' idx c32 c dst Nod Nu C32 D)as ->.
apply len1_misses;[exact Len|].
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;rewrite bounded_node_field with(cap:=cap')in Eq by lia;lia].
destruct(node_dst_apart a nodes nodes' idx c cap cap'(w2n heap)ltac:(lia)Ix Cb Ah Cases)as[Lo'|Hi'];intro E;subst a;lia.
- destruct(bc_order_form de Bc Form)as(c48 & c8 & -> & C48 & C8).
assert(Cl24:w2n(tab+n2w 24:word 64)+8<=w2n nodes')by(rewrite frame_slot_offset by lia;lia).
assert(Cl48:w2n(tab+n2w 48:word 64)+8<=w2n nodes')by(rewrite frame_slot_offset by lia;lia).
assert(N4:FLOOKUP(locals x4)(strlit "n")=Some(ValWord idx)).
{ rewrite L4;unfold x3;rewrite setv_other by discriminate;unfold x2;rewrite setv_other by discriminate;unfold x1;apply setv_here. }
assert(V4:FLOOKUP(locals x4)(strlit "value")=Some vval).
{ rewrite L4;unfold x3;rewrite setv_other by discriminate;unfold x2;rewrite setv_other by discriminate;unfold x1;rewrite setv_other by discriminate;exact Lv. }
assert(K4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size))).
{ rewrite L4;unfold x3;rewrite setv_other by discriminate;unfold x2;apply setv_here. }
set(x5:=set_var(strlit "nodes")(ValWord nodes')x4)in L.
assert(Nd5:FLOOKUP(locals x5)(strlit "nodes")=Some(ValWord nodes'))by apply setv_here.
assert(N5:FLOOKUP(locals x5)(strlit "n")=Some(ValWord idx))by(unfold x5;rewrite setv_other by discriminate;exact N4).
assert(R5:forall c,c=(tab+n2w 24)%w \/c=(tab+n2w 48)%w ->memory x5 c=memory z c).
{ intros c[-> | ->];change(memory x5)with(memory x4);
[rewrite(proj1(Mc(tab+n2w 24)%w ltac:(rewrite frame_slot_offset by lia;lia)))|rewrite(proj1(Mc(tab+n2w 48)%w ltac:(rewrite frame_slot_offset by lia;lia)))];reflexivity. }
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|].
destruct(node_store_keeps x5 x6 nodes' idx(n2w 0)_ (tab+n2w 24)%w cap' Nd5 N5 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl24
(const_len x5 _)E6)as(M6a & L6 & _).
destruct(node_store_keeps x5 x6 nodes' idx(n2w 0)_ (tab+n2w 48)%w cap' Nd5 N5 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48
(const_len x5 _)E6)as(M6b & _ & _).
assert(Nd6:FLOOKUP(locals x6)(strlit "nodes")=Some(ValWord nodes'))by(rewrite L6;exact Nd5).
assert(N6:FLOOKUP(locals x6)(strlit "n")=Some(ValWord idx))by(rewrite L6;exact N5).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|].
assert(Vl:forall v0,eval x6(Var Local(strlit "value"))=Some v0 ->LENGTH(flatten v0)=1).
{ intros v0 E;cbn[eval]in E;rewrite L6 in E;change(FLOOKUP(locals x4)(strlit "value")=Some v0)in E;rewrite V4 in E;injection E as <-.
destruct(shape_one _ Sv)as(y & ->);reflexivity. }
destruct(node_store_keeps x6 x7 nodes' idx(n2w 8)_ (tab+n2w 24)%w cap' Nd6 N6 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl24 Vl E7)as(M7a & L7 & D7).
destruct(node_store_keeps x6 x7 nodes' idx(n2w 8)_ (tab+n2w 48)%w cap' Nd6 N6 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48 Vl E7)as(M7b & _ & _).
assert(T7:has_word x7(strlit "t")tab).
{ unfold has_word;rewrite L7,L6;unfold x5;rewrite setv_other by discriminate;exact T4. }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(pv & Ep & _ & L)];[discriminate E0|].
pose proof(load_local _ _ _ _ _ T7 Ep)as Pv;rewrite add0w in Pv.
rewrite M7a,M6a,R5 in Pv by tauto.
change(memory z(tab+n2w 24)%w)with(gas_cell z tab 24)in Pv;rewrite(proj2 S24)in Pv;subst pv.
set(x8:=set_var(strlit "pos")(ValWord pos)x7)in L.
assert(Nd8:FLOOKUP(locals x8)(strlit "nodes")=Some(ValWord nodes'))by(unfold x8;rewrite setv_other by discriminate;rewrite L7;exact Nd6).
assert(N8:FLOOKUP(locals x8)(strlit "n")=Some(ValWord idx))by(unfold x8;rewrite setv_other by discriminate;rewrite L7;exact N6).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x9 & E9 & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|].
destruct(node_store_keeps x8 x9 nodes' idx(n2w 16)_ (tab+n2w 48)%w cap' Nd8 N8 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48
(fun v0=>var_len x8(strlit "pos")pos v0(setv_here _ _ _))E9)as(M9 & L9 & _).
assert(Nd9:FLOOKUP(locals x9)(strlit "nodes")=Some(ValWord nodes'))by(rewrite L9;exact Nd8).
assert(N9:FLOOKUP(locals x9)(strlit "n")=Some(ValWord idx))by(rewrite L9;exact N8).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x10 & E10 & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|].
destruct(node_store_keeps x9 x10 nodes' idx(n2w 24)_ (tab+n2w 48)%w cap' Nd9 N9 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48
(panop_val x9 _ _)E10)as(M10 & L10 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x11 & _ & L)]];[discriminate E0| |].
+ destruct(store_leaf _ _ _ _ _ _ L)as(Q & _ & ->);injection Q as -> ->.
assert(Tu:FLOOKUP(locals x10)(strlit "t")=Some(ValWord tab)).
{ rewrite L10,L9;unfold x8;rewrite setv_other by discriminate;exact T7. }
assert(Pu:FLOOKUP(locals x10)(strlit "pos")=Some(ValWord pos)).
{ rewrite L10,L9;unfold x8;apply setv_here. }
assert(Mu:memory x10(tab+n2w 48)%w=Word order').
{ rewrite M10,M9;unfold x8;change(memory(set_var _ _ x7))with(memory x7);rewrite M7b,M6b,R5 by tauto;exact(proj2 S48). }
pose proof(order_eval x10 tab order' pos(n2w 48)(n2w 8)dst Tu Mu Pu C48 C8 D)as ->.
apply len1_misses;[exact Len|].
assert(Wo:w2n(order'+(pos*n2w 8+n2w 0))%w=w2n order'+8*w2n pos).
{ rewrite(proj1 WORD_ADD_0);replace pos with(n2w(w2n pos):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,frame_slot_offset;lia. }
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;lia].
clear Wo.
assert(Oc:(order',cap')=(order,cap) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a) \/w2n heap<=w2n order').
{ destruct Arr as[Eq|(_ & _ & Ho)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact Ao]|right;exact Ho]. }
intro E;subst a;rewrite(proj1 WORD_ADD_0)in*.
assert(Wo':w2n(order'+pos*n2w 8)%w=w2n order'+8*w2n pos).
{ replace pos with(n2w(w2n pos):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,frame_slot_offset;lia. }
rewrite Wo' in *;destruct Oc as[([= -> ->] & [Lo'|Hi'])|Ho];lia.
+ apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x12 & _ & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|sfree L].
Qed.




Definition halloc(f:funname):Prop:=f=strlit "htab_new_leaf" \/f=strlit "htab_new_internal".
(* The transient premise: each reached htab_new_leaf / htab_new_internal activation starts
   allocation-ready (alloc_ready) for the protected cell. *)




Lemma halloc_lookup f:halloc f ->exists ps rf,FLOOKUP guest_table f=Some(ps,(function_body(if bool_decide(f=strlit "htab_new_leaf")then guestFn_htab_new_leaf else guestFn_htab_new_internal),rf)).
Proof. intros[-> | ->];do 2 eexists;vm_compute;reflexivity. Qed.
End Qz16fc.

Module Qz16fd.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513 Qz198 Qz516.
Import Qz53d.
Import Qz53e Qz579 Qz819.
Definition distinct_leaf_arrays(tab nodes order:word 64) cap:=
w2n tab+88<=dimword 64 /\w2n nodes+(cap+1)*32<=dimword 64 /\w2n order+(cap+1)*8<=dimword 64 /\
segment_apart tab 88 nodes ((cap+1)*32) /\segment_apart tab 88 order ((cap+1)*8) /\
segment_apart nodes ((cap+1)*32) order ((cap+1)*8).
Lemma distinct_leaf_addresses tab nodes order cap idx pos:
distinct_leaf_arrays tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
(forall i off,i<88 ->w2n off<32 ->(tab+n2w i)%w<>node_field_word nodes idx off) /\
(forall i,i<88 ->(tab+n2w i)%w<>order_slot order pos) /\
(forall off,w2n off<32 ->node_field_word nodes idx off<>order_slot order pos).
Proof.
intros(H & Nodes & Order & NH & OH & NO) I J;unfold segment_apart in *.
assert(Ord:w2n(order_slot order pos)=w2n order+w2n pos*8).
{ rewrite order_slot_offset,frame_slot_offset by lia;lia. }
assert(Node:forall off,w2n off<32 ->w2n(node_field_word nodes idx off)=w2n nodes+w2n idx*32+w2n off)by(intros;apply(bounded_node_field _ _ _ cap);assumption).
split;[intros i off Low Small E;apply(f_equal w2n)in E;rewrite frame_slot_offset,Node in E by lia;lia|split].
- intros i Low E;apply(f_equal w2n)in E;rewrite frame_slot_offset,Ord in E by lia;lia.
- intros off Small E;apply(f_equal w2n)in E;rewrite Node,Ord in E by lia;lia.
Qed.
Lemma apart_node_header_store {F}(s t:state 64 F) tab nodes order idx cap off e value:
distinct_leaf_arrays tab nodes order cap ->w2n idx<=cap ->w2n off<32 ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->eval s e=Some(Val value) ->
evaluate(Store(node_field_address(strlit "n")off)e,s)=(None,t) ->header_frame s t tab.
Proof.
intros Layout Ix O B Id V E;split;[exact(proj1(store_keeps_bindings _ _ _ _ E))|split;[exact(proj1(evaluate_invariants _ _ _ _ E))|]].
intros i Small;apply(store_scalar_other _ _ _ _ _ _ (node_field_eval _ _ _ _ off B Id) V E).
exact(proj1(distinct_leaf_addresses _ _ _ _ idx idx Layout Ix Ix)i off Small O).
Qed.
Lemma apart_leaf_after_copy_result {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
distinct_leaf_arrays tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord idx /\valid_field t nodes idx 24 (bytes*n2w 8)%w /\memory t(order_slot order pos)=panSem.Word idx /\gas_cell t tab 24=panSem.Word(pos+n2w 1)%w) /\
(forall a,~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->
memory t a=memory s a).
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (apart_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (apart_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (apart_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
destruct(distinct_leaf_addresses tab nodes order cap idx pos Layout Ix Bound)as(NH & OH & NO).
assert(Sep:(tab+n2w 48)%w<>node_field_word nodes idx(n2w 24))by(apply NH;reflexivity).
assert(Sep1:node_field_word nodes idx(n2w 24)<>order_slot order pos)by(apply NO;reflexivity).
assert(Sep2:node_field_word nodes idx(n2w 24)<>(tab+n2w 24)%w)by(intro E;apply(NH 24 (n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E).
assert(Sep3:order_slot order pos<>(tab+n2w 24)%w)by(intro E;apply(OH 24 ltac:(reflexivity));symmetry;exact E).
split.
{ apply(leaf_mark_result endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
unfold has_word;rewrite Le;first[exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first[exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
intros a Outside DOrd DCount;assert(D:forall k,List.In k [0;8;16;24] ->a<>node_field_word nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
assert(O:memory fin a=memory endst a).
{ apply(leaf_mark_other endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
try solve[apply D;cbn;auto 6];unfold has_word;rewrite Le;
first[exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first[exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;
rewrite(store_scalar_other pre endst _ (Var Local(strlit "pos")) _ (Word pos) (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16 a (D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(store_scalar_other u z _ (Var Local(strlit "value")) _ value (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8 a (D 8 ltac:(cbn;auto))).
exact(store_scalar_other one u _ (panLang.Const(n2w 0)) _ (Word(n2w 0)) (node_field_eval one _ _ _ (n2w 0) B I1) eq_refl S0 a (D 0 ltac:(cbn;auto))).
Qed.
End Qz16fd.

Module Qz16fe.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513 Qz198 Qz516.
Import Qz53e Qz53d.
Import Qz5c0.
Import Qz16fd Qz819.
Lemma apart_leaf_copy {F} (s t:state 64 F) tab keys idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n keys+idx*stride+size<=dimword 64 ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
locals t=locals s /\forall a,(w2n a+8<=w2n keys+idx*stride \/ w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;lia) Run) as (Loc & O).
split;[exact Loc|];intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Definition apart_insertion_layout {F}(s:state 64 F)tab keys nodes order pos size stride cap:=
distinct_leaf_arrays tab nodes order cap /\segment_apart tab 88 keys ((cap+1)*stride) /\
0<stride /\size<=stride /\size+32<dimword 64 /\w2n keys+(cap+1)*stride<=dimword 64 /\
leaf_table_slot s tab 0(n2w size) /\leaf_table_slot s tab 8(n2w stride) /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 24 pos /\leaf_table_slot s tab 48 order.
Theorem apart_constructed_leaf_result {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
w2n idx<=cap ->w2n pos<=cap ->apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord idx /\valid_field t nodes idx 24 (n2w size*n2w 8)%w /\memory t(order_slot order pos)=panSem.Word idx /\gas_cell t tab 24=panSem.Word(pos+n2w 1)%w) /\
(forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a).
Proof.
intros Code T I V Ix Bound (Ranges & Apart & Positive & Width & Small & KeyRoof & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
assert(Offset:w2n keys+w2n idx*stride<dimword 64)by nia.
assert(KeyEnd:w2n keys+w2n idx*stride+size<=dimword 64)by nia.
destruct(apart_leaf_copy two u tab keys (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 KeyEnd Offset Small Copy)as(Lu & Frame).
assert(Hu:forall f,f+8<=88 ->gas_cell u tab f=gas_cell two tab f).
{ intros f In;apply Frame;rewrite frame_slot_offset by(destruct Ranges as(H & _);lia);unfold segment_apart in Apart;nia. }
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(apart_leaf_after_copy_result u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores)as(Result & Keep).
split;[exact Result|intros a Outside Out Dist CountDist;transitivity(memory u a);[exact(Keep a Out Dist CountDist)|exact(Frame a Outside)]].
Qed.
Theorem apart_constructed_leaf {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
w2n idx<=cap ->w2n pos<=cap ->apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros C T I V Ix Bound Layout Run.
exact(proj2(apart_constructed_leaf_result s t tab idx size stride keys nodes order pos cap value ret C T I V Ix Bound Layout Run)).
Qed.
End Qz16fe.

Module Qz16ff.
Import Qz198.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz16fd Qz16fe Qz819 Qz51f.
Lemma finish_apart_leaf_layout {F} (s t:state 64 F) tab leaf free next size stride keys nodes order pos cap value ret :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) -> node_header s tab free next cap stride ->
apart_insertion_layout s tab keys nodes order pos size stride cap -> w2n leaf<=cap -> w2n pos<cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes leaf 24 (n2w size*n2w 8)%w /\ memory t(order_slot order pos)=panSem.Word leaf /\
ret=ValWord leaf /\ globals t=globals s /\ node_header t tab free next cap stride /\
apart_insertion_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
destruct(apart_constructed_leaf_result s t tab leaf size stride keys nodes order pos cap value ret C T I V Ix ltac:(lia) Layout Run) as((Id & Tag & Ord & NewCount) & Outside).
assert(New:leaf_table_slot t tab 24 (pos+n2w 1)%w)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Count)|exact NewCount]).
destruct(distinct_leaf_addresses tab nodes order cap leaf pos Ranges Ix ltac:(lia))as(NH & OH & NO).
assert(Frame:forall off,off+8<=88 ->off<>24 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Room Diff;apply Outside.
- rewrite frame_slot_offset by(destruct Ranges as(H & _);lia);unfold segment_apart in Apart;nia.
- intros(k & In & Eq);apply(NH off(n2w k)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq].
- apply OH;lia.
- intro Eq;apply offset_equal in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
assert(Keep:forall off w,off+8<=88 -> off<>24 -> leaf_table_slot s tab off w -> leaf_table_slot t tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|unfold gas_cell;rewrite Frame by assumption];assumption. }
split;[exact Tag|split;[exact Ord|]].
split;[exact(leaf_after_node_returns_index s t leaf ret I Run)|split;[exact(globals_check_sound _ copy_globals_env leaf_after_node eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- unfold apart_insertion_layout;repeat first [assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem in_capacity_apart_leaf_layout {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes next 24 (n2w size*n2w 8)%w /\ memory t(order_slot order pos)=panSem.Word next /\
ret=ValWord next /\ globals t=globals s /\ node_header t tab (n2w 0) (next+n2w 1)%w cap stride /\
apart_insertion_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO).
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (split;[nia|exact Fit]).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(in_capacity_node_globals entry z tab next (n2w cap) id (proj1 M) eq_refl H Ixw Node) as Gz.
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab (n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next (or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:apart_insertion_layout pre tab keys nodes order pos size stride cap).
{ unfold apart_insertion_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(finish_apart_leaf_layout pre fin tab next (n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp (bind_same _ _ _) Vp HeadP LayoutP Ix P Tail) as (Tag & Ord & Id & Gl & Hf & Lf).
split;[exact Tag|split;[exact Ord|]].
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End Qz16ff.
