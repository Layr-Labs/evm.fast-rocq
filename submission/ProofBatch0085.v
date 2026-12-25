From Candidate Require Import ProofBatch0053 ProofBatch0054 ProofBatch0039 ProofBatch0044 ProofBatch0045 ProofBatch0038 ProofBatch0048 ProofBatch0002 ProofBatch0049 ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0011 ProofBatch0029 ProofBatch0024 ProofBatch0028 ProofBatch0025 ProofBatch0040 ProofBatch0043 ProofBatch0036 ProofBatch0010 ProofBatch0022 ProofBatch0021 ProofBatch0001 ProofBatch0034 ProofBatch0012 ProofBatch0006 ProofBatch0003 ProofBatch0042 ProofBatch0027 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0014 ProofBatch0023 ProofBatch0064 ProofBatch0056 ProofBatch0063 ProofBatch0055 ProofBatch0057 ProofBatch0083 ProofBatch0037 ProofBatch0031 ProofBatch0058 ProofBatch0030 ProofBatch0032 ProofBatch0041 ProofBatch0035 ProofBatch0075 ProofBatch0073 ProofBatch0062 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0005 ProofBatch0065 ProofBatch0069 ProofBatch0076 ProofBatch0070 ProofBatch0013 ProofBatch0009 ProofBatch0078 ProofBatch0081 ProofBatch0071 ProofBatch0059 ProofBatch0080 ProofBatch0074 ProofBatch0077 ProofBatch0060 ProofBatch0082 ProofBatch0033 ProofBatch0068 ProofBatch0015 ProofBatch0067 ProofBatch0061 ProofBatch0066 ProofBatch0084 ProofBatch0046 ProofBatch0072 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
From Galette.HOL.src.combin Require combin.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1d00.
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
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzd66.
Import Qz129b Qz12b0.
Import Qz12b1.
Import Qze19 Qzd65.
Import Qzde3 Qzde4 Qzcdb.
Import Qzcee Qzd14 Qze2c Qz670.
Import Qz12ad.
Import Qz12af Qz12b2.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz129a Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Import Qz12b9 Qz12b4 Qz12b3.
Import Base.
Import Qzcc9 Qz8d7 Qz3 Qz17c Qz32a Qz6ad Qzd13 Qz876 Qz8e9 Qze78 Qze1 Qz81 Qz8e8 Qz5 Qz1e Qzc74 Qzab6.
Import Qz1c4a.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz1c49 Qz450 Qz44f Qz23 Qz12a0 Qz64 Qzbfc Qze3 Qz12ab Qzab5 Qzddd.

Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.

Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import panSem.
Import Qze99 Qzc08 Qz6a5 Qz8c5.
Import Qz8d7 Qz2f2 Qz17c Qz450 Qz44f Qz23 Qz197 Qz31b Qz12ac Qz455 Qz18 Qz8e9 Qz5d5 Qze1 Qz31e Qz81 Qzc54 Qz129b Qz5 Qz12ab Qz1e Qz159 Qzd6f Qzdda Qzcee Qz4f Qzd14.
Import Qz6a8 Qz6aa.
Import Qzd5d Qz6a4 Qz8f2.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import asm.
Import Qzc Qz10 Qz4bf Qz4c4 Qz8c Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qze3 Qz63 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qz158 Qzd62 Qz4e8 Qz8b1.
Import Qz6a8 Qzf7a Qzed2 Qze9c Qze96 Qzc0c Qzc06.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15 Qzf79 Qz54b Qz663.
Import Qzf83.
Import Qz1280.

Import Qz6aa Qzd4 Qz4a Qz184 Qz67 Qz670 Qzc08 Qz159 Qz8c5 Qzebc.
Import Qzf84.
Import Qz8c3 Qz1c6 Qz8d7 Qz3 Qz1 Qz1296 Qz1297 Qz1281 Qz18 Qz185e Qze1c Qz2ac Qzf19 Qzcdb Qz81 Qz54 Qz5 Qz6a5 Qz1295 Qz4f.
Import Qz8d5.
Import Qzd65 Qzdf2 Qzd60.
Import Qzde4.
Import Qzdf4.
Import Qzf0f Qze99 Qzef6 Qze97 Qzf18 Qz6f5 Qzde.
Import Qz1282 Qz1298.
Import Qzefe Qz128d Qz1291.
Import Qz1293 Qz128c Qz128b Qzeb2.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz1282 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84 Qz1281 Qz1297 Qz185f Qz1295 Qzf19.
Import Qze99 Qzddd Qz1c4e Qz1c4f Qz1c4d.
Import extra.
Import Qz55 Qz56 Qz42 Qz378 Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz51.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz8c Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qz12ad Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qzddd Qzf19 Qz1281 Qz1297 Qz1295.

Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz5 Qz3 Qz4f Qz159 Qz150 Qz708 Qz5bb Qz389 Qz173.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qze1 Qz1e Qz450 Qz18 Qze3d Qz479.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.
Import option.

Import Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qz10.
Import Qzbce Qz12c6 Qz12c5.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b Qz1e Qz23 Qz450.


Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz8b0 Qz8b5 Qz1da.
Import Qz8b6 Qzd66.


Import Qze67 Qzdf7 Qz120 Qzdb.
Import Qze65.
Import Qze73 Qze71.

Import Qzf21 Qzf22 Qzf25.

Import Qz1598 Qz1599.
Import Qz1888.
Import Qz3ca.

Import Qze6c.
Import Qze6b Qz4eb Qz4e9.
Import Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc.

Import Qzf64.
Import Qzfb1 Qz1886.
Import Qz1887 Qze66 Qzf23 Qze6d Qz4c0 Qzf24.




Import Qzddd.




Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.



Import Qz74d Qz74e Qz757.
Import Qz159b Qz159d.
Import Qz1784.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1b26 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz49.
Import Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48 Qz1b4a Qz1b44 Qz1cb.

Import Qz1b49 Qz48b Qz3c6 Qz1b47 Qz1ca Qz1984.


Import Qzfcc Qz1a8 Qz1197 Qz1abc Qz17d Qzf98.
Import Qz1b4b.
Import Qz1b4e.

Import Qz1305 Qz1303.
Import Qz1b4f Qze01 Qz1b50.
Import Qz12d2 Qz12d4.
Import Qz1897 Qz1894 Qz4b7.

Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz8b4 Qz4e8.
Import Qz159a.
Import Qz1883 Qz1885.
Import Qz1890.
Import Qz1898 Qz189a Qzf.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qz3c9.


Import Qz1b65 Qz1377 Qz670.
Import Qzf46 Qz5d5.

Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qz1b5d Qz1b62 Qz172f Qz197f Qz172e.
Import Qz1b63 Qz18bd.
Import Qz1b42 Qzf6b Qz86c Qz2c0.


Import Qz1c18 Qz1c17.
Import Qz470 Qz899.
Import Qzc Qz10.
Import Qz2e5.
Import Qz1b6c Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1b6e Qz1311.
Import Qz1afe.
Import Qz1aea Qz1ae9.

Import Qz1afa.
Import Qz1b6f Qz1aa2 Qzf0d Qz1828.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70 Qz8f2.
Import Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz136f Qz136c Qz1369 Qz1279 Qz1372 Qz159 Qz1980 Qz1375 Qz170f Qz10ff Qz18a0.

Import Qz1957 Qz60b Qz1874 Qz1882.
Import Qz18a4 Qze86 Qz195a.
Import Qze63.
Import Qz18a5 Qz18ad Qz3e3 Qze82 Qz458 Qz318 Qz45c Qz12a6 Qz321 Qze78 Qz3dc.
Import Qz195c.
Import Qz195b.

Import Qz18ac.
Import Qz6ed Qz86b Qz6b4 Qz60f.
Import Qz1958 Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz704 Qze72.

Import Qzd78 Qzf5e Qze75 Qzf3.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz7 MessageFields.

Import Qz186f Qz31b Qz71b.
Import Qz1376 Qz1959 Qz1b68 Qz188e.

Import Qz1867 Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7 Qz16b Qz184 Qz3ab Qz4f.
Import Qz1374.
Import Qz1be7 Qz1b66 Qz1b64 Qz1be6 Qz1981 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.
Import Qz1cc Qz189f.

Import Qz1b67.
Import Qz872 Qze0.
Import Qz712 Qz8f Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.


Import Qz1b4c Qz48e Qz48f Qz490 Qz1cd Qz101f Qz2e9 Qzd7f.
Import Qz1b56 Qzfc.
Import Qz1beb Qz1b4d Qz1bed Qzf0 Qz1c6 Qz1c7 Qze50.


Import Qz2da.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz3de.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz471 Qz472 Qz46f Qz46c Qz54.

Import Qz473.
Import Qz17c Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz2c Qz1a9.
Import Qz475.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz2e2.
Import Qz2c8 Qzd2 Qz3be.
Import Qz486.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.

Import Qz1bec Qz498.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
Import Qz1e Qzd4 Qz8af Qz899 Qz8b2 Qz321 Qz1da Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173.
Import Qzf02 Qz1a9 Qze6a Qz2ac Qz472 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz5d5.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85.
Import Qz1ab3 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd Qz63 Qz2c0.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ab4 Qz1ac9.
Import Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Import Qz3 Qz5 Qz81 Qzde Qz4a Qz1 Qzf26 Qz17d Qz4f2 Qz127b Qzf21 Qz8b1 Qz18.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1011 Qz1010 Qz61c.
Import Qz1b1c Qzfd Qz16a Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz18e Qz1ae2.
Import Qz1af8 Qz1af5 Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz136f Qz1981 Qz189f Qz1899 Qz1374.
Import Qzd60 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Import Qz1aaf Qz670 Qz6a8 Qzf0d Qz1b11 Qz1b10.
Import Qz1b1e.
Import list.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.
Import Qze63 Qz3c9 Qz1312 Qz188a Qz479.
Import Qz1afe Qz15af Qz1981 Qzf0d Qz189f Qz1374 Qz1899.
Import Qz1369 Qz136f Qz136c Qz1372.
Import Qz188c Qz189c Qz1375 Qz1376 Qz1867.
Import Qza Qz1a Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz5c.

Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.

Import Qzf2 Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.
Import Qz40.
Import Qz6b3 Qz6b4 Qz6b1.

Import Qz6bd Qz3ab.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
Import ffi.
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz1b0.
Import Qz3bd Qz2eb Qz1bd Qz2ea.
Import Qz2c9 Qz149.
Import Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3ca Qz3be.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd Qz1a9.
Import Qz3df Qz3e1.
Import Qz1da Qz321 Qz326 Qz1c7 Qze1 Qz1e.
Import Qz23 Qz173.
Import Qz17b Qz17a Qz479 Qz31e.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzd3 Qz4e8 Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276.
Import Qz1275 Qz1278 Qz1277.
Import Qz127a Qz136b Qz718 Qz6b1 Qz134e Qz1044.
Import Qz1368 Qz1352 Qz1350.
Import Qz76 Qz334 Qz335 Qz64c.
Import Qz1370 Qz1363 Qz6c0 Qz1270.

Import Qz710 Qz1371.
Import Qz1128.
Import Qz1372 Qz134f Qz1373.

Import Qz136e Qz1374 Qz3d2.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzd5d Qzf19 Qzdd3.
Import Qze99 Qz6a8 Qzd5b Qzc06.
Import Qze96.
Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz1784 Qz148 Qz1b3 Qz3ab.
Import Qz136c Qz1279 Qz1369.
Import Qz133e.
Import Qz1828 Qz170f.
Import Qz136f.
Import Qzdbc Qz2c4 Qz2b5 Qz6f5 Qz2c2.
Import Qze86 Qz2c5 Qz10ff Qz18a0 Qz55 Qz81.
Import Qz18a1 Qze63 Qz3c8 Qz3db Qz3c9 Qz3dc Qz473 Qz1980 Qz18ac Qz17c Qz8b3 Qz3e4.
Import Qz15b0 Qzddd.
Import Qz18ba Qz18b9 Qz3de.
Import Qz1866.
Import Qz1432 Qzf0d.
Import Qzc Qz10 Qz157 Qz167 Qz80 Qz12f Qz14a.
Import Qz154 Qz156 Qz152 Qz150 Qz1c Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b.
Import Qz514.
Import Qz50f Qz5b1 Qz5b0.
Import Qz52d Qz153 Qz6b8 Qz6b7 Qz3b5.
Import Qz6b9 Qz6b6 Qz569 Qz378.
Import Qz1c5a Qz1c23 Qz1b08 Qz1377 Qz1375 Qz1981 Qz1b0b Qz1376 Qz6ba.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz18.
Import Qz63 Qz4f.
Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Import Qz2ee.
Import Qzd65 Qz6aa Qzd4 Qzef0 Qz1282 Qz1281 Qz184 Qzc0c Qz54 Qzed2 Qz6a4 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzeed Qzebc.
Import Qz1c59 Qz1c4e Qz1c58 Qz2ef Qzbfc Qz129a Qz12bc.

Open Scope N_scope.
Import Qz12b2 Qz12b9 Qz12c0 Qz1c50 Qz1c5b Qz186f.

Local Opaque guest_table guestAst evaluate.

(* runtime_witness_read_indexes with a direct reach from start instead of the system transaction scope. *)
Theorem scoped_witness_read_indexes input ctxt s0 k en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->read_indexes en bs tx ->linked_code_cache en tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
runtime_message_tables last bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start At U P G Idx Cache Bbuf Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(indexed_witness_nibble_order input ctxt s0 k en D At)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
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
split.
- apply(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- split;[exact(linked_cache_block_words en last hp next bs tx buf Cache Hp H (proj1 Span) ltac:(lia) Bbuf ltac:(lia) Dom Byte Old)|exact(read_indexes_block_words en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H (proj1 Span) Dom Byte Old)].
Qed.

(* high_prestate_read_indexes with a direct reach and the time cut at the end of the lookup tail. *)
Theorem scoped_high_prestate input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R st ->read_indexes st bs tx ->linked_code_cache st tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start At0 U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply runtime_msg_state_frame;[exact Eq|exact Tables]|exact(conj(linked_cache_state_frame st last _ _ Eq Cache)(read_indexes_state_frame st last _ _ Eq Idx))].
- pose proof(runtime_msg_state_frame st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(high_block_read_mark en fin bs pl rows n bo arr tx log builder msg fence first target v Re(block_index_frame st en bs Entry (proj2 Idx)) High Fit Me Key Mark)as(Rf & Bf).
pose proof(block_mark_keeps_account_index en fin bs pl rows n bo arr tx log builder msg fence first v Re (account_reads_frame st en tx Entry (proj1 Idx)) Me Mark)as Af.
pose proof(block_account_mark_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(linked_cache_state_frame st en _ _ Entry Cache) Me Mark)as Cf.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(scoped_witness_read_indexes input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(Qze3.reached_trans _ _ _ _ _ _ At0 AtW)U P (runtime_msg_state_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(read_indexes_state_frame fin before _ _ Next(conj Af Bf))(linked_cache_state_frame fin before _ _ Next Cf) Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rw]|exact(conj(linked_cache_state_frame done_ last _ _ Exit Cw)(read_indexes_state_frame done_ last _ _ Exit Iw))].
Qed.

Import Qz8c3 Qze1c.
(* The high-key branch of optional_account_indexes, scoped to get_account_optional with a direct reach from start. *)
Theorem scoped_optional_high input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock result ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx buf ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->
runtime_message_tables result bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache result tx buf /\read_indexes result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C(A & B)Order Addr High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(returning_sequence(mark_read_call 8 "addr")_ ex result rv eq_refl Run1)as(after & Mark & Tail).
assert(AtA:reached Qz1e.entry_call start(after_account_mark(function_body guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(function_body guestFn_get_account_optional)ex(after_account_mark(function_body guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:state_frame mark=state_frame ex)by reflexivity.
assert(Ca:linked_code_cache after tx buf).
{ exact(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.

assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(high_account_read_mark mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(account_reads_frame ex mark tx Entry A) High Fit Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_block_index mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(block_index_frame ex mark _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(high_account_read_mark m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_reads_frame after m tx Fm Aa) High Fit M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_block_index m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(block_index_frame after m _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(scoped_high_prestate input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(Qze3.reached_trans _ _ _ _ _ _ At Where) U P Rz (conj Az Bz) Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 High Fit Read TimeIn)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
Qed.

Import Qzddd Qze99 Qz1287 Qz12b1.
(* get_account on a high key keeps the runtime tables, the code cache and the read indexes. *)
Theorem getter_keeps_cache input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->read_indexes s bs tx ->
storage_key_order bs tx ->has_word s(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache t tx buf /\read_indexes t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr High Fit Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache u tx buf /\read_indexes u bs tx).
change(R t).
refine(returning_account_frame_k input ctxt s0 k(function_body guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(linked_cache_state_frame u v _ _ E Cu)|exact(read_indexes_state_frame u v _ _ E Iu)]].
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold heap_ptr_at in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(runtime_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(linked_cache_older_words u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ exact(read_indexes_block_words u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach _ AddrP(Re & Ce & Ie)OptRun.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
exact(scoped_optional_high input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End Qz1d00.

Module Qz1d01.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzcc9 Qz8d7 Qz3 Qz17c Qz32a Qz6ad Qzd13 Qz876 Qz8e9 Qze78 Qze1 Qz81 Qz8e8 Qz5 Qz1e Qzc74 Qzab6.
Import Qz1c4a.
Import Base Classical.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.


Import Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz677.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df.
Import Qzbe7.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz18.
Import Qze3 Qz4ff Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import Qz152a Qz138e Qz138f Qz138d Qz152b Qz1a9 Qzc84 Qzc85.
Import Qzcca.

Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=
if tail_marker p then [] else
match p with
| panLang.Seq a b|panLang.If _ a b=>preceding_calls a++preceding_calls b
| panLang.While _ b|panLang.Dec _ _ _ b=>preceding_calls b
| panLang.DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
| panLang.Call _ f _=>[f]
| _=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
| S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(body_named f)++tail)
| _,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000 [](preceding_calls Qz1e.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition ext_head_suffix(p:prog 64):bool:=
match p with panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.

Local Example ext_after_initialization:
forallb(cut_entry tail_marker ext_head_suffix before_name)(functions guestAst)=true /\
before_cut tail_marker ext_head_suffix before_name Qz1e.entry_call=true /\
before_cut tail_marker ext_head_suffix before_name(function_body guestFn_ext_code_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions keeps_key Qz17c.entry_ok forallb.
Local Opaque evaluate guestAst guest_table.

(* Inside ext_code_of, sk_buf is the block key address of the current bs. *)
Theorem ext_storage_key input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)s ->
reached(function_body guestFn_ext_code_of)s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ext_after_initialization as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qz1d01.

Module Qz1d02.
Import asm.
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
Import Qz1c5b Qz1280 Qz1cfc Qz8b7 Qz3 Qz1 Qz1c1f Qz1d00 Qz1d01 Qz44f Qz23 Qz12bc Qz1b51 Qz127e Qz18 Qz186f Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qze3 Qz12c2 Qze97 Qz5 Qz1cf9 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.



Theorem ext_high_record input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(rj_frame ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(get_account_high_k input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In) RMen _ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia))as Kz.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n heap_limit)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal (@memory 64 _) Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal (@memory 64 _) Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End Qz1d02.

Module Qz1d03.
Import asm.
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
Import Qz18d Qz1c6 Qz1cfc Qz8b7 Qzd4 Qz3 Qz1 Qzf11 Qzd7b Qz4a Qzde Qz8b1 Qz18 Qz1374 Qz2c Qz3d2 Qz54 Qz6f5 Qz679 Qzeff Qz1cfb Qz5 Qzc08 Qz149 Qzd3 Qz159 Qzebc Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.

Lemma warm_address_above {F}(s t:state 64 F) ev r hp addr ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
intros a Hi.
rewrite(f_equal (@memory 64 _)EndFrame:memory t=memory mid),(f_equal (@memory 64 _)Inner:memory mid=memory fin).
exact(reusable_set_high en fin hp r addr(n2w 1)rv (proj1(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row))
Hp Lim Men eq_refl eq_refl eq_refl SetCall a Hi).
Qed.

Lemma warm_after_above {F}(s t:state 64 F) ev r hp addr c ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run a Hi.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
rewrite(f_equal (@memory 64 _)EndFrame:memory t=memory u).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
rewrite(f_equal (@memory 64 _)Inner:memory u=memory fin).
exact(warm_address_above en fin ev r hp addr rv Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall a Hi).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;reflexivity.
Qed.

Lemma bal_warm_above {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
intros cell HiCell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z).
exact(warm_after_above en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
End Qz1d03.

Module Qz1d04.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.

Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Base.
Import words alignment.
Import panSem.
Import Qzd65 Qz6aa Qz6a8 Qzd5d Qze99 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qz4f.
Import SourceSemantics Parameters.
Import Qz8d7 Qz2f2 Qz17c Qz450 Qz44f Qz23 Qz197 Qz31b Qz12ac Qz455 Qz18 Qz8e9 Qz5d5 Qze1 Qz31e Qz81 Qzc54 Qz129b Qze97 Qz5 Qz12ab Qz1e Qz159 Qzd6f Qzdda Qzcee Qz4f Qzd14.
Import Qz670.
Import SourceSemantics.
Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz1c6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz12a0 Qz18 Qz2ac Qz64 Qzf19 Qz54 Qz55 Qz81 Qzbfc Qz906 Qze3 Qze99 Qze97 Qz5 Qz12ab Qzab5 Qz1e Qz159 Qzddd Qz4f Qz173.
Import asm.
Import Qzc Qz10 Qz4bf Qz4c4 Qz8c Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qze3 Qz63 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qz17c ProtectedGlobal.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qz158 Qzd62 Qz4e8 Qz8b1.
Import Qzf7a Qzed2 Qze9c Qze96 Qzc0c.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15 Qz54b.
Import Qzf83.


Import Qz6aa Qzd4 Qz4a Qz184 Qz67 Qzc08 Qz159 Qz8c5 Qzebc.
Import Qzf84.
Import Qz1c6 Qz3 Qz1 Qz18 Qz185e Qz2ac Qz81 Qz54 Qz5 Qz6a5 Qz4f.
Import Qz8d5.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f Qz6f5.
Import Qz1298.
Import Qzefe Qz128d Qz1291.
Import Qze19 Qzd65.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Import Qz1293 Qz128c Qz128b Qzeb2.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz1282 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84 Qz1281 Qz1297 Qz185f Qz1295 Qzf19.
Import Qze99 Qzddd Qz1c4e Qz1c4f Qz1c4d.
Import extra.
Import Qz55 Qz56 Qz42 Qz378 Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz51.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz8c Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qzddd Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz5 Qz3 Qz4f Qz159 Qz150 Qz708 Qz5bb Qz389 Qz173.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qze1 Qz1e Qz450 Qz18 Qze3d Qz479.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.
Import option.

Import Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qz10.
Import Qzbce Qz12c6 Qz12c5.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b Qz1e Qz23 Qz450.


Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz8b0 Qz8b5 Qz1da.
Import Qz8b6 Qzd66.


Import Qze67 Qzdf7 Qz120 Qzdb.
Import Qze65.
Import Qze73 Qze71.

Import Qzf21 Qzf22 Qzf25.

Import Qz1598 Qz1599.
Import Qz1888.
Import Qz3ca.

Import Qze6c.
Import Qze6b Qz4eb Qz4e9.
Import Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc.

Import Qzf64.
Import Qzfb1 Qz1886.
Import Qz1887 Qze66 Qzf23 Qze6d Qz4c0 Qzf24.




Import Qzddd.




Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.



Import Qz74d Qz74e Qz757.
Import Qz159b Qz159d.
Import Qz1784.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1b26 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz49.
Import Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48 Qz1b4a Qz1b44 Qz1cb.

Import Qz1b49 Qz48b Qz3c6 Qz1b47 Qz1ca Qz1984.


Import Qzfcc Qz1a8 Qz1197 Qz1abc Qz17d Qzf98.
Import Qz1b4b.
Import Qz1b4e.

Import Qz1305 Qz1303.
Import Qz1b4f Qze01 Qz1b50.
Import Qz12d2 Qz12d4.
Import Qz1897 Qz1894 Qz4b7.

Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz8b4 Qz4e8.
Import Qz159a.
Import Qz1883 Qz1885.
Import Qz1890.
Import Qz1898 Qz189a Qzf.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qz3c9.


Import Qz1b65 Qz1377 Qz670.
Import Qzf46 Qz5d5.

Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qz1b5d Qz1b62 Qz172f Qz197f Qz172e.
Import Qz1b63 Qz18bd.
Import Qz1b42 Qzf6b Qz86c Qz2c0.


Import Qz1c18 Qz1c17.
Import Qz470 Qz899.
Import Qzc Qz10.
Import Qz2e5.
Import Qz1b6c Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1b6e Qz1311.
Import Qz1afe.
Import Qz1aea Qz1ae9.

Import Qz1afa.
Import Qz1b6f Qz1aa2 Qzf0d Qz1828.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70 Qz8f2.
Import Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz136f Qz136c Qz1369 Qz1279 Qz1372 Qz159 Qz1980 Qz1375 Qz170f Qz10ff Qz18a0.

Import Qz1957 Qz60b Qz1874 Qz1882.
Import Qz18a4 Qze86 Qz195a.
Import Qze63.
Import Qz18a5 Qz18ad Qz3e3 Qze82 Qz458 Qz318 Qz45c Qz12a6 Qz321 Qze78 Qz3dc.
Import Qz195c.
Import Qz195b.

Import Qz18ac.
Import Qz6ed Qz86b Qz6b4 Qz60f.
Import Qz1958 Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz704 Qze72.

Import Qzd78 Qzf5e Qze75 Qzf3.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz7 MessageFields.

Import Qz186f Qz31b Qz71b.
Import Qz1376 Qz1959 Qz1b68 Qz188e.

Import Qz1867 Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7 Qz16b Qz184 Qz3ab Qz4f.
Import Qz1374.
Import Qz1be7 Qz1b66 Qz1b64 Qz1be6 Qz1981 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.
Import Qz1cc Qz189f.

Import Qz1b67.
Import Qz872 Qze0.
Import Qz712 Qz8f Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.


Import Qz1b4c Qz48e Qz48f Qz490 Qz1cd Qz101f Qz2e9 Qzd7f.
Import Qz1b56 Qzfc.
Import Qz1beb Qz1b4d Qz1bed Qzf0 Qz1c6 Qz1c7 Qze50.


Import Qz2da.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz3de.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz471 Qz472 Qz46f Qz46c Qz54.

Import Qz473.
Import Qz17c Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz2c Qz1a9.
Import Qz475.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz2e2.
Import Qz2c8 Qzd2 Qz3be.
Import Qz486.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.

Import Qz1bec Qz498.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
Import Qz1e Qzd4 Qz8af Qz899 Qz8b2 Qz321 Qz1da Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173.
Import Qzf02 Qz1a9 Qze6a Qz2ac Qz472 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz5d5.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85.
Import Qz1ab3 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd Qz63 Qz2c0.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ab4 Qz1ac9.
Import Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Import Qz3 Qz5 Qz81 Qzde Qz4a Qz1 Qzf26 Qz17d Qz4f2 Qz127b Qzf21 Qz8b1 Qz18.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1011 Qz1010 Qz61c.
Import Qz1b1c Qzfd Qz16a Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz18e Qz1ae2.
Import Qz1af8 Qz1af5 Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz136f Qz1981 Qz189f Qz1899 Qz1374.
Import Qzd60 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Import Qz1aaf Qz670 Qz6a8 Qzf0d Qz1b11 Qz1b10.
Import Qz1b1e.
Import list.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.
Import Qze63 Qz3c9 Qz1312 Qz188a Qz479.
Import Qz1afe Qz15af Qz1981 Qzf0d Qz189f Qz1374 Qz1899.
Import Qz1369 Qz136f Qz136c Qz1372.
Import Qz188c Qz189c Qz1375 Qz1376 Qz1867.
Import Qza Qz1a Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz5c.

Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.

Import Qzf2 Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.
Import Qz40.
Import Qz6b3 Qz6b4 Qz6b1.

Import Qz6bd Qz3ab.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
Import ffi.
Import Qz2e3 Qz2c7.
Import Qzeb.
Import Qz3bd Qz2eb Qz1bd Qz2ea.
Import Qz2c9.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3ca.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd.
Import Qz3e1.



Import Qz3e2 Qz327 Qz60a Qz469.
Import Qz717.
Import Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276.
Import Qz1275 Qz1278 Qz1277.
Import Qz127a Qz136b Qz134e Qz1044.
Import Qz1368 Qz1352 Qz1350.
Import Qz76 Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.

Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1373.

Import Qz136e.
Import Qzdcd Qzdd3.


Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828 Qz170f.


Import Qze86 Qz10ff.
Import Qz18a1 Qz3c8 Qz3db Qz8b3.
Import Qz15b0 Qzddd.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz157 Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz14b.

Import Qz50f Qz5b1 Qz5b0.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569 Qz378.
Import Qz1c5a Qz1c23 Qz6ba.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Qz50e Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz515.
Import Qzeb7 Qzeb8 Qzeb3.
Import Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz66e.
Import Qzee9 Qz5ae Qzed4.
Import Qzcd5 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qz4b7 Qz4bc Qz4b9 Qz9d.
Import Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz620 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz188b Qz189e Qz1893 Qzf31.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2 Qz491.

Import Qz1b6f Qz1af4.
Import Qz1aa2 Qz1aff Qz1895 Qz1aeb Qz3c9 Qz1312 Qz476.
Import Qz1af8 Qz152b Qzf0d Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz625 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze68 Qze6a Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1659 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.

Import Qz60e.
Import Qz610 Qz611.
Import Qz61a.
Import Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz6f8 Qz8ad.
Import Qzd07 Qz3b4.
Import Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz2ec.
Import Qzd0b Qzd0a Qz45c.

Import Qze5c Qz1870 Qz3e4 Qz321 Qz326.
Import Qz1881 Qz740.
Import Qz18a2 Qz171a Qz18a4 Qz1597 Qz5f7 Qz1880 Qz60f Qz189a Qz36e Qz329 Qz328 Qze6f Qze34.
Import Qz8b4 Qze63 Qz473 Qz3df Qz49f.
Import Qz18ac Qz60d Qz60c Qz477.
Import Qz1732 Qz18ad Qz18a5 Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f Qz771 Qz36d Qz6b4 Qz18b3 Qz1731.
Import Qz18bd Qz3dc Qz18a0.
Import Qz188c Qz189f Qz188a Qz60b.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qzdf5 Qze19 Qz8b8 Qz957 Qzaff Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz32b Qz88f Qz173 Qz7 Qz55 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8.
Import Qz2db Qz2ac Qz453 Qz8d4 Qz6a6 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzef6 Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qz1287 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b4 Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4c4 Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz1c Qz712 Qz1ca Qz1d2.
Import Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz2b5 Qze91.
Import Qze43 Qze50 Qzf52 Qzf53 Qzdbc Qzf55 Qze96 Qzf62.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872.

Import Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12e2 Qz12e7.


Import Qz12e9 Qz12cd.

Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8.
Import Qzf6e Qzf75 Qz4f5.
Import Qzf89.

Import Qzf90 Qzf8b.
Import Qze67 Qzf92 Qz150.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.
Import Qz1da Qz1b0 Qz1a9 Qz1b3.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qze1 Qze3.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qzf0c Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5c Qz1c5d Qz1c5f.
Import Qz1 Qz4d Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzf0 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Import Qz2ee.
Import Qz6aa Qzd4 Qzef0 Qz1282 Qz1281 Qzc0c Qz54 Qzed2 Qz6a4 Qz159 Qzd60 Qz8c5 Qzebc.
Import Qz1c59 Qz1c4e Qz1c58 Qz2ef Qzbfc.
Import Qzf27 Qze93.
Import Qzed Qzec Qz4b5.

Import Qz23 Qz1e Qz165f Qz130c Qz1af Qze05 Qz48f Qz1bf0 Qz3d2.
Import Qz68 Qz44f Qz5d5 Qz330 Qz63.
Import Qz1304.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.

Import Qz1bec Qz1bed Qz1c19 Qz1c1b Qz1c1d Qz1c1e Qz1b26.
Import Qz1c5b Qz1cf8 Qz1305 Qz1bf1 Qz1b51 Qz1c1f Qz186f.
Import Qzf46 Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qzf26 Qz895 Qzf3b Qzf39 Qzf21.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899 Qz1300.
Import Qzeff Qzf79 Qz1c4d Qz1cf9.
Import Qzebd Qzec2 Qzf76 Qzeed Qzd65 Qz6a5 Qz158 Qzc08 Qz670 Qzd62 Qz4e8 Qz8b1.
Import Qz679 Qz1c6 Qz906 Qz18e Qz184 Qz8c.
Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88 Qz127b Qz12c1.
Import Qz1296 Qz1299.
Import Qz8f2 Qz12bc Qz12de Qz127f Qz129a Qz12e4.
Import Qz12e6 Qzdf2.
Import Qz18d.
Import Qzf84 Qz12e5.
Import Qze99 Qz127d Qzf19 Qz1288 Qze97.
Import Qz127e Qz1289.

Open Scope N_scope.
Import Qz1cfa Qz127d.
Local Opaque guest_table guestAst evaluate.

(* runtime_storage_key_frame for an arbitrary owner that owns the key buffer. *)
Lemma owning_storage_key_frame {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop):
let buf:=block_key_address bs in
runtime_tables_owning s bs tx msg fence first owns ->owns buf 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf) 52 ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros buf (hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Key Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len Key Seg);unfold segment_apart in Away;apply W;lia.
Qed.

(* A write confined to the 52-byte storage-key buffer keeps rj_inv and the runtime message tables. *)
Theorem rj_buf_write {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first:
let buf:=block_key_address bs in
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
rj_inv o ev rec tail l bs tx msg fence first t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf N(Lx & (owns & Rt & Res) & Ox) RM Lo End Gl D B W.
split;[|exact(runtime_storage_key_frame s t bs pl rows n bo arr tx log builder msg fence first RM Lo End Gl D B W)].
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & BsFit & TxFit & Fence & MsgFit & First & _).
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt RM).
assert(Key:O buf 64)by(right;left;apply active_key_region).
pose proof(owning_storage_key_frame s t bs tx msg fence first O RO Key Lo End Gl D B W)as ROt.
assert(Above:forall a,w2n msg+176<=w2n a ->memory t a=memory s a)by(intros a A;apply W;right;lia).
pose proof Lx as(Sx & Px & _).
destruct(executing_scratch_ptr s ev rec Sx)as(sp & Sp & SpLo & SpRec).
assert(HpLim:w2n hp<=scratchStart)by(change scratchStart with(w2n heap_limit);exact Lim).
assert(High:forall a,w2n sp<=w2n a ->memory t a=memory s a)by(intros a A;apply Above;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory t a=memory s a)
by(intros b len a _ Mb(Cw & _);apply Above;lia).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->frame_record p /\w2n sp<=w2n r0 /\pair_packet s p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(full_pair s ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,gas_cell s p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(packet_hp s ev rec tail Px)as(hp0 & Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(xinv_high_update s t root stack ev rec tail l sp N D Gk);[|exact SpRec|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists h1;split;[unfold heap_ptr_at in *;now rewrite Gl|lia].
+ intros a A;destruct(active_cell_shape_hp s ev rec hp0 a(full_pair s ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
* destruct(packet_heap_reserved s ev rec hp0 a(full_pair s ev rec Act)Fe Hp0 A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists O;split;[exact ROt|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory t(p+n2w 136)%w=memory s(p+n2w 136)%w).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:gas_cell s p 136=panSem.Word tab)by(unfold gas_cell in *;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(relocated_back_five s t p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob & Mb);exact(conj(or_introl Ob)Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


Import Qz127c Qz1289.
Local Opaque guest_table guestAst evaluate.

(* A transaction-table read mark (htab_set on a tx row) keeps rj_inv. *)
Theorem rj_read_mark {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first row name key item hp:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
leaf_table_slot s tx(record_offset row)(table_address item) ->heap_ptr_at s hp ->truncate_row s hp item ->
supported_set_key(table_address item)(array_order(table_arrays_at item))(array_capacity(table_arrays_at item))key hp(table_bytes item) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_mark_read s t _ name tx(table_address item)key(proj1 M)TG Slot K Run)as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
pose proof(setter_rj en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret
N(rj_frame s en o root stack ev rec tail l bs tx msg fence first N Entry Ix)(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)
Me Member Field(truncate_row_frame s en hp item Entry Row)Pe Al Limit Rel T Key V Body)as Ifin.
exact(rj_frame fin t o root stack ev rec tail l bs tx msg fence first N Exit Ifin).
Qed.

(* The code-cache read mark keeps rj_inv. *)
Theorem rj_code_mark {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first buf:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
mapped s ->has_word s(strlit "k")buf ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables(hp & item & Ptr & Slot & Row & Size & Older)M Key Run.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
exact(rj_read_mark s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8)"k" buf item hp
N Ix Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run).
Qed.

(* get_code keeps rj_inv: read prefix, sk_make into the key buffer, the code-cache mark, then read-only. *)
Theorem rj_get_code {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first ret:
let buf:=block_key_address bs in
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros buf N Ix Tables Cache Lo Floor M Buf Run.
set(R:=fun u:state 64 F=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(rj_inv_data o s t root stack ev rec tail l bs tx msg fence first N Data D B Ix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Re:R en)by exact(runtime_tables_data s en _ _ _ _ _ _ _ _ _ _ _ _ Tables Before De Be).
pose proof(rj_inv_data o s en root stack ev rec tail l bs tx msg fence first N Before De Be Ix)as Ie.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
assert(Rentry:R entry)by(eapply(runtime_msg_state_frame en entry);[reflexivity|exact Re]).
destruct(rj_buf_write entry z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first N
(rj_frame en entry o root stack ev rec tail l bs tx msg fence first N eq_refl Ie)Rentry Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Iz & Rz).
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Ru:R u)by(eapply(runtime_msg_state_frame z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(rj_code_mark u mid o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first buf N
(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Ru Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(rj_inv_data o mid t root stack ev rec tail l bs tx msg fence first N All D B Imid).
Qed.
End Qz1d04.

Module Qz1d05.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.

Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Base.
Import words alignment.
Import panSem.
Import Qzd65 Qz6aa Qz6a8 Qzd5d Qze99 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qz4f.
Import SourceSemantics Parameters.
Import Qz8d7 Qz2f2 Qz17c Qz450 Qz44f Qz23 Qz197 Qz31b Qz12ac Qz455 Qz18 Qz8e9 Qz5d5 Qze1 Qz31e Qz81 Qzc54 Qz129b Qze97 Qz5 Qz12ab Qz1e Qz159 Qzd6f Qzdda Qzcee Qz4f Qzd14.
Import Qz670.
Import SourceSemantics.
Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz1c6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz12a0 Qz18 Qz2ac Qz64 Qzf19 Qz54 Qz55 Qz81 Qzbfc Qz906 Qze3 Qze99 Qze97 Qz5 Qz12ab Qzab5 Qz1e Qz159 Qzddd Qz4f Qz173.
Import asm.
Import Qzc Qz10 Qz4bf Qz4c4 Qz8c Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qze3 Qz63 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qz17c ProtectedGlobal.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qz158 Qzd62 Qz4e8 Qz8b1.
Import Qzf7a Qzed2 Qze9c Qze96 Qzc0c.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15 Qz54b.
Import Qzf83.


Import Qz6aa Qzd4 Qz4a Qz184 Qz67 Qzc08 Qz159 Qz8c5 Qzebc.
Import Qzf84.
Import Qz1c6 Qz3 Qz1 Qz18 Qz185e Qz2ac Qz81 Qz54 Qz5 Qz6a5 Qz4f.
Import Qz8d5.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f Qz6f5.
Import Qz1298.
Import Qzefe Qz128d Qz1291.
Import Qze19 Qzd65.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Import Qz1293 Qz128c Qz128b Qzeb2.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz1282 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84 Qz1281 Qz1297 Qz185f Qz1295 Qzf19.
Import Qze99 Qzddd Qz1c4e Qz1c4f Qz1c4d.
Import extra.
Import Qz55 Qz56 Qz42 Qz378 Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz51.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz8c Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qzddd Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz5 Qz3 Qz4f Qz159 Qz150 Qz708 Qz5bb Qz389 Qz173.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qze1 Qz1e Qz450 Qz18 Qze3d Qz479.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.
Import option.

Import Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qz10.
Import Qzbce Qz12c6 Qz12c5.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b Qz1e Qz23 Qz450.


Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz8b0 Qz8b5 Qz1da.
Import Qz8b6 Qzd66.


Import Qze67 Qzdf7 Qz120 Qzdb.
Import Qze65.
Import Qze73 Qze71.

Import Qzf21 Qzf22 Qzf25.

Import Qz1598 Qz1599.
Import Qz1888.
Import Qz3ca.

Import Qze6c.
Import Qze6b Qz4eb Qz4e9.
Import Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc.

Import Qzf64.
Import Qzfb1 Qz1886.
Import Qz1887 Qze66 Qzf23 Qze6d Qz4c0 Qzf24.




Import Qzddd.




Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.



Import Qz74d Qz74e Qz757.
Import Qz159b Qz159d.
Import Qz1784.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1b26 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz49.
Import Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48 Qz1b4a Qz1b44 Qz1cb.

Import Qz1b49 Qz48b Qz3c6 Qz1b47 Qz1ca Qz1984.


Import Qzfcc Qz1a8 Qz1197 Qz1abc Qz17d Qzf98.
Import Qz1b4b.
Import Qz1b4e.

Import Qz1305 Qz1303.
Import Qz1b4f Qze01 Qz1b50.
Import Qz12d2 Qz12d4.
Import Qz1897 Qz1894 Qz4b7.

Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz8b4 Qz4e8.
Import Qz159a.
Import Qz1883 Qz1885.
Import Qz1890.
Import Qz1898 Qz189a Qzf.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qz3c9.


Import Qz1b65 Qz1377 Qz670.
Import Qzf46 Qz5d5.

Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qz1b5d Qz1b62 Qz172f Qz197f Qz172e.
Import Qz1b63 Qz18bd.
Import Qz1b42 Qzf6b Qz86c Qz2c0.


Import Qz1c18 Qz1c17.
Import Qz470 Qz899.
Import Qzc Qz10.
Import Qz2e5.
Import Qz1b6c Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1b6e Qz1311.
Import Qz1afe.
Import Qz1aea Qz1ae9.

Import Qz1afa.
Import Qz1b6f Qz1aa2 Qzf0d Qz1828.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70 Qz8f2.
Import Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz136f Qz136c Qz1369 Qz1279 Qz1372 Qz159 Qz1980 Qz1375 Qz170f Qz10ff Qz18a0.

Import Qz1957 Qz60b Qz1874 Qz1882.
Import Qz18a4 Qze86 Qz195a.
Import Qze63.
Import Qz18a5 Qz18ad Qz3e3 Qze82 Qz458 Qz318 Qz45c Qz12a6 Qz321 Qze78 Qz3dc.
Import Qz195c.
Import Qz195b.

Import Qz18ac.
Import Qz6ed Qz86b Qz6b4 Qz60f.
Import Qz1958 Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz704 Qze72.

Import Qzd78 Qzf5e Qze75 Qzf3.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz7 MessageFields.

Import Qz186f Qz31b Qz71b.
Import Qz1376 Qz1959 Qz1b68 Qz188e.

Import Qz1867 Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7 Qz16b Qz184 Qz3ab Qz4f.
Import Qz1374.
Import Qz1be7 Qz1b66 Qz1b64 Qz1be6 Qz1981 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.
Import Qz1cc Qz189f.

Import Qz1b67.
Import Qz872 Qze0.
Import Qz712 Qz8f Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.


Import Qz1b4c Qz48e Qz48f Qz490 Qz1cd Qz101f Qz2e9 Qzd7f.
Import Qz1b56 Qzfc.
Import Qz1beb Qz1b4d Qz1bed Qzf0 Qz1c6 Qz1c7 Qze50.


Import Qz2da.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz3de.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz471 Qz472 Qz46f Qz46c Qz54.

Import Qz473.
Import Qz17c Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz2c Qz1a9.
Import Qz475.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz2e2.
Import Qz2c8 Qzd2 Qz3be.
Import Qz486.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.

Import Qz1bec Qz498.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
Import Qz1e Qzd4 Qz8af Qz899 Qz8b2 Qz321 Qz1da Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173.
Import Qzf02 Qz1a9 Qze6a Qz2ac Qz472 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz5d5.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85.
Import Qz1ab3 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd Qz63 Qz2c0.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ab4 Qz1ac9.
Import Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Import Qz3 Qz5 Qz81 Qzde Qz4a Qz1 Qzf26 Qz17d Qz4f2 Qz127b Qzf21 Qz8b1 Qz18.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1011 Qz1010 Qz61c.
Import Qz1b1c Qzfd Qz16a Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz18e Qz1ae2.
Import Qz1af8 Qz1af5 Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz136f Qz1981 Qz189f Qz1899 Qz1374.
Import Qzd60 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Import Qz1aaf Qz670 Qz6a8 Qzf0d Qz1b11 Qz1b10.
Import Qz1b1e.
Import list.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.
Import Qze63 Qz3c9 Qz1312 Qz188a Qz479.
Import Qz1afe Qz15af Qz1981 Qzf0d Qz189f Qz1374 Qz1899.
Import Qz1369 Qz136f Qz136c Qz1372.
Import Qz188c Qz189c Qz1375 Qz1376 Qz1867.
Import Qza Qz1a Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz5c.

Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.

Import Qzf2 Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.
Import Qz40.
Import Qz6b3 Qz6b4 Qz6b1.

Import Qz6bd Qz3ab.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
Import ffi.
Import Qz2e3 Qz2c7.
Import Qzeb.
Import Qz3bd Qz2eb Qz1bd Qz2ea.
Import Qz2c9.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3ca.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd.
Import Qz3e1.



Import Qz3e2 Qz327 Qz60a Qz469.
Import Qz717.
Import Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276.
Import Qz1275 Qz1278 Qz1277.
Import Qz127a Qz136b Qz134e Qz1044.
Import Qz1368 Qz1352 Qz1350.
Import Qz76 Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.

Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1373.

Import Qz136e.
Import Qzdcd Qzdd3.


Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828 Qz170f.


Import Qze86 Qz10ff.
Import Qz18a1 Qz3c8 Qz3db Qz8b3.
Import Qz15b0.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz157 Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz14b.

Import Qz50f Qz5b1 Qz5b0.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569 Qz378.
Import Qz1c5a Qz1c23 Qz6ba.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Qz50e Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz515.
Import Qzeb7 Qzeb8 Qzeb3.
Import Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz66e.
Import Qzee9 Qz5ae Qzed4.
Import Qzcd5 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qz4b7 Qz4bc Qz4b9 Qz9d.
Import Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz620 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz188b Qz189e Qz1893 Qzf31.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2.

Import Qz1b6f Qz1af4.
Import Qz1aa2 Qz1aff Qz1895 Qz1aeb Qz3c9 Qz1312 Qz476.
Import Qz1af8 Qzf0d Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze68 Qze6a Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1659 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.

Import Qz60e.
Import Qz610 Qz611.
Import Qz61a.
Import Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz6f8 Qz8ad.
Import Qzd07 Qz3b4.
Import Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz2ec.
Import Qzd0b Qzd0a Qz45c.

Import Qze5c Qz1870 Qz3e4 Qz321 Qz326.
Import Qz1881 Qz740.
Import Qz18a2 Qz171a Qz18a4 Qz1597 Qz5f7 Qz1880 Qz60f Qz189a Qz36e Qz329 Qz328 Qze6f Qze34.
Import Qz8b4 Qze63 Qz473 Qz3df Qz49f.
Import Qz18ac Qz60d Qz60c Qz477.
Import Qz1732 Qz18ad Qz18a5 Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f Qz771 Qz36d Qz6b4 Qz18b3 Qz1731.
Import Qz18bd Qz3dc Qz18a0.
Import Qz188c Qz189f Qz188a Qz60b.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qzdf5 Qze19 Qz8b8 Qz957 Qzaff Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz877.
Import Qz88f Qz173 Qz7 Qz55 Qz4ff.
Import Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8.
Import Qz2db Qz2ac Qz453 Qz8d4 Qz6a6 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz8eb.
Import Qz8ea Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc88 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qzd5e.
Import Qzd5f Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qzcda Qzcbf Qzde6 Qzdef Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4c4 Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz1c Qz712 Qz1ca Qz1d2.
Import Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz2b5 Qze91.
Import Qze43 Qze50 Qzf52 Qzf53 Qzdbc Qzf55 Qze96 Qzf62.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872.

Import Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12e2 Qz12e7.


Import Qz12e9 Qz12cd.

Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8.
Import Qzf6e Qzf75 Qz4f5.
Import Qzf89.

Import Qzf90 Qzf8b.
Import Qze67 Qzf92 Qz150.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.
Import Qz1da Qz1b0 Qz1b3.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qze1 Qze3.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5d Qz1c5f.
Import Qz1 Qz4d Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzf0 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Import Qz2ee.
Import Qz6aa Qzd4 Qzef0 Qz1282 Qz1281 Qzc0c Qz54 Qzed2 Qz6a4 Qz159 Qzd60 Qz8c5 Qzebc.
Import Qz1c59 Qz1c4e Qz1c58 Qz2ef Qzbfc.
Import Qzf27.
Import Qzed Qzec Qz4b5.

Import Qz23 Qz1e Qz165f Qz130c Qz1af Qz1bf0 Qz3d2.
Import Qz68 Qz44f Qz5d5 Qz330 Qz63.
Import Qz1304.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.

Import Qz1bec Qz1bed Qz1c19 Qz1c1b Qz1c1d Qz1c1e Qz1b26.
Import Qz1cf8 Qz1bf1 Qz1c1f.
Import Qzf46 Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qz895 Qzf3b Qzf39 Qzf21.
Import Qz133d Qz1310 Qz130e Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899.
Import Qzeff Qzf79 Qz1c4d.
Import Qzebd Qzec2 Qzf76 Qzeed Qz6a5 Qz158 Qzc08 Qzd62 Qz4e8 Qz8b1.
Import Qz906 Qz184 Qz8c.
Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88 Qz127b Qz12c1.
Import Qz1296 Qz1299.
Import Qz8f2 Qz12bc Qz12de Qz127f Qz12e4.
Import Qz12e6 Qzdf2.
Import Qz18d.
Import Qzf84 Qz12e5.
Import Qz1cf9 Qz1b51 Qz1c5c.
Import Qzf6c Qz12fe Qzf72 Qzf26 Qz1305 Qz701 Qz185 Qz1cfb Qzef6 Qzf0c Qz679 Qzc14 Qze89 Qz491 Qz48f Qze05 Qz18e Qz4c6 Qz1a8 Qz1b27 Qz1300 Qze93.
Import Qzf19 Qz1288.

Import Qz1cfa Qz127d.
Import Qz127c Qz1289.
Import Qzd5d Qzdf6 Qzd65 Qz670.
Import Qz129b Qze97 Qz127e Qz12b0.
Import Qz129a.
Import Qz12b4 Qz12b3.
Import Qz12b2 Qz12b9 Qz12c0 Qz1c50 Qz1c5b Qz186f.
Import Qz8c3 Qze1c.
Import Qzddd Qze99 Qz1287 Qz12b1.
Import Qz8f3 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import Qz152a Qz138e Qz138f Qz138d Qz152b Qz1a9 Qzc84 Qzc85.
Import Qzcca.

Import Qz1cfc Qz1d04 Qz1d00 Qz1d01.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* ext_code_of on a high key keeps rj_inv: get_account then get_code, each discharged at callee level. *)
Theorem rj_ext_code_of input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
rj_inv o ev rec tail l bs tx msg fence first ef.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(rj_frame ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(get_account_rj_k input ctxt s0 k en z v1 lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)N Ien RMen Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(rj_frame z u1 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)as I1.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(rj_frame last1 ef o root stack ev rec tail l bs tx msg fence first N Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
pose proof(rj_frame u1 en2 o root stack ev rec tail l bs tx msg fence first N eq_refl I1)as Ien2.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(rj_get_code en2 z2 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first v2 N Ien2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz2.
apply(rj_frame last2 last1 o root stack ev rec tail l bs tx msg fence first N Ft2).
assert(Ck:checked_effects(effect_function stack_effect 1)(panLang.Return(panLang.Var Local(strlit "c")))=true)by(vm_compute;reflexivity).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
exact(checked_stack_keep u2 last2 o root stack ev rec tail l bs tx msg fence first _ 1 _ Ck(path_mapped _ _ _ _ Mx Next2)N
(rj_frame z2 u2 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz2)Tail2 Logic.I).
Qed.

Import Qz1cfa Qz127f Qz18d Qz12e6.
Local Opaque guest_table guestAst evaluate.
(* warm_address keeps the linked code cache. *)
Theorem warm_address_cache {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first buf r addr ret:
frame_record ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->linked_code_cache t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(linked_cache_frame s en _ _ C eq_refl eq_refl eq_refl eq_refl)(or_introl eq_refl)eq_refl S152 M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
exact(linked_cache_state_frame fin t _ _ FrT Cf).
Qed.

(* warm_after_charge keeps the linked code cache. *)
Theorem warm_after_charge_cache {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first buf r addr c ret:
frame_record ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->linked_code_cache t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(panLang.If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(linked_cache_state_frame u t _ _ EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(warm_address_cache en fin ev bs pl rows n bo arr tx log builder msg fence first buf r addr rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(linked_cache_frame s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Ev S168 S152 eq_refl WCall)as Cf.
exact(linked_cache_state_frame fin u _ _ Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact C.
Qed.

(* The BALANCE-family warm call keeps the linked code cache. *)
Lemma bal_warm_cache {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c buf:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->linked_code_cache s tx buf ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->linked_code_cache t tx buf.
Proof.
intros M(N & Ix & LF & LH)C Addr Cw E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,Cw;rewrite Addr,Cw in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(warm_after_charge_cache en z ev bs pl rows n bo arr tx log builder msg fence first buf a(ev+n2w 240)%w c rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(linked_cache_frame s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(linked_cache_state_frame z t _ _ Ft Cz).
Qed.

(* The access/warm/ext_code_of handler family with a checked charge and tail. *)
Theorem ext_tail_rj input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
storage_key_order bs tx ->
reached Qz1e.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(rj_frame l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(bal_mask_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(rj_frame l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(bal_access_step _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(rj_frame l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(checked_stack_keep u3 l3 h root stack ev rec tail l bs tx msg fence first chg 2 _ Cc M3 N I3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
pose proof(bal_warm_cache u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(block_key_address bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(rj_frame last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(checked_stack_keep u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(rj_frame z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

Definition size_tail:prog 64:=match site [nested;nested;nested;right_seq;right_seq](function_body guestFn_op_extcodesize) with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition size_charge:prog 64:=match site [nested;nested;nested](function_body guestFn_op_extcodesize) with panLang.Seq p _=>p|_=>panLang.Skip end.
Example op_extcodesize_shape:function_body guestFn_op_extcodesize=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq size_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]size_tail))))).
Proof. reflexivity. Qed.
Example size_checks:checked_effects(effect_function stack_effect 3)size_tail=true /\checked_effects(effect_function stack_effect 2)size_charge=true /\
keeps_local(strlit "addr")size_charge=true /\keeps_local(strlit "c")size_charge=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* EXTCODESIZE end to end at handler level. *)
Theorem extcodesize_rj input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
storage_key_order bs tx ->
reached Qz1e.entry_call start(function_body guestFn_op_extcodesize)h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_op_extcodesize,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Order.
destruct size_checks as(Ct & Cc & Ka & Kc).
exact(ext_tail_rj input ctxt s0 k _ size_charge size_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order).
Qed.

(* The simple-op post with BALANCE, EXTCODEHASH and EXTCODESIZE branches. *)



(* The joint consumer with SELFBALANCE, BALANCE, EXTCODEHASH and EXTCODESIZE discharged at handler level. *)
End Qz1d05.

Module Qz1d06.
Import asm.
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
Import Qz1c5b Qz1280 Qze6b Qz1cfc Qz1cff Qz1d02 Qz1cfd Qz1d03 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qz1c1f Qze05 Qz1889 Qz1d05 Qz44f Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz1aff Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qzdf7 Qz1374 Qz2c Qze6a Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz55 Qze3 Qz5 Qz1cf9 Qz1e Qz1895 Qz8f2 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.




Lemma operand_cell_step {F}(s t:state 64 F)ev rec x v:
frame_record ev ->operand_untouched ev x ->cellP s ev rec x v ->executing_stack_words t ev rec ->
operand_cells s t ev ->cellP t ev rec x v.
Proof.
intros(_ & Roof & _) A(_ & Bank & E) St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
assert(H:forall i,i=8 \/ i=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply W.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia|rewrite Off by lia;lia]. }
intros b c B C;rewrite H in B,C by auto;exact(Bank b c B C).
Qed.

Lemma high_cell_step {F}(s t:state 64 F)ev rec x v:
frame_record ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n x ->cellP s ev rec x v ->executing_stack_words t ev rec ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->cellP t ev rec x v.
Proof.
intros(_ & Roof & _) Gap A(_ & Bank & E) St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
intros b c B C;unfold gas_cell in B,C;rewrite W in B,C by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Bank b c B C).
Qed.

Theorem lookup_tail_cell (ext:bool) input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b x val0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->storage_key_order bs tx) ->
reached Qz1e.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
kept_class ev rec x ->operand_untouched ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_cells _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & _) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (K1 & _) & _ & _ & R1 & F1)].
{ exact(operand_cell_step h t ev rec x val0 Fr Unt Mh (proj1(proj1(proj1(proj2 Done)))) K). }
apply(cellP_data l1 t ev rec x val0 (f_equal (@memory_globals _) F1)).
pose proof(operand_cell_step h u1 ev rec x val0 Fr Unt Mh (proj1(proj1(proj1(proj2 B1)))) K1)as G1.
destruct(bal_mask_step_cells _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & _) & _ & A2 & _ & R2 & F2).
apply(cellP_data l2 l1 ev rec x val0 (f_equal (@memory_globals _) F2)).
pose proof(operand_cell_step u1 u2 ev rec x val0 Fr Unt G1 (proj1(proj1(proj1(proj2 B2)))) K2)as G2.
destruct(bal_access_step_cells _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & _) & _)|(u3 & l3 & c & S3 & M3 & B3 & (K3 & _) & _ & Loc3 & R3 & F3)].
{ exact(operand_cell_step u2 l2 ev rec x val0 Fr Unt G2 (proj1(proj1(proj1(proj2 Done)))) K). }
apply(cellP_data l3 l2 ev rec x val0 (f_equal (@memory_globals _) F3)).
pose proof(operand_cell_step u2 u3 ev rec x val0 Fr Unt G2 (proj1(proj1(proj1(proj2 B3)))) K3)as G3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(phrase_cell chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(phrase_cell chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(bal_warm_above u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(high_cell_step u4 u5 ev rec x val0 Fr Gap Rx G4 (proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n heap_limit)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(bal_warm_cache u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(block_key_address bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0 (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(phrase_cell T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
- destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0 (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(get_account_high_k input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(phrase_cell T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
Qed.
End Qz1d06.

Module Qz1d07.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qz1afc Qz1b08 Qzd4 Qz3c9 Qz189e Qz189f Qz1a9 Qz4a Qz8b1 Qz1ae9 Qz1582 Qz1aff Qz18 Qz1374 Qz2c Qzf0a Qz15af Qz81 Qz5 Qz1e Qz1895 Qzf2e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Import Qz188a Qz1889 Qzde Qz1b3 Qz10 Qzc Qz2ee Qze63 Qz54 Qz1b0 Qze6a Qze6b Qz473.

Lemma target_slot {F}(a:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
let x:=(ev+n2w 112)%w in
kept_class ev rec x /\handler_outside ev rec x /\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Sx x.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia. }
exact(conj Cls(conj Hd Cell)).
Qed.

Lemma target_checked_dispatch {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Check Fetch M Fr Gap St Call.
destruct(target_slot s ev rec Fr Gap St)as(Cls & Hand & Live).
set(a:=(ev+n2w 112)%w)in *;unfold gas_cell;fold a.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;unfold opcode_effect_check in Check.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(phrase_cell leaf en z ev rec fuel r a _ Check M Fr Gap Cls Live Run).
destruct r as[[| | | |rv|tag ex|evt]|];exact Good ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Lemma target_load_dispatch input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
(w2n op=53 \/exists c,w2n op=jump_byte c) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->executing_stack_state a ev rec ->evaluate(frame_dispatch_call,a)=(None,out) ->
bank_words a out ev rec /\gas_cell out ev 112=gas_cell a ev 112.
Proof.
intros D start Site Test Fetch M N Sx Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(target_slot a ev rec Fe Gap Sx)as(Cls & Hd & Cell).
set(x:=(ev+n2w 112)%w)in *.
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w).
{ intros i I Diff E;apply(f_equal w2n)in E;unfold x in E.
destruct Fe as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:scratchStart<=w2n x).
{ destruct Fe as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Low;unfold x;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:bank_words a out ev rec /\memory out x=memory a x).
{ destruct Test as[Data|(c & Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R & Fn).
exact(conj(calldata_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)
(nullary_cell input ctxt s0 k a out ev rec _ _ _ x D R Fn(calldata_cell_body input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))
Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(jump_frame_banks c a out ev rec Fetch M Fe Gap Sx Call)
(jump_frame_cell c a out ev rec x Fetch M Fe Gap Cls (Ne 0 ltac:(lia) ltac:(lia)) Hd Cell Call)). }
exact Post.
Qed.
End Qz1d07.

Module Qz1d08.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c28 Qz1c15 Qz1bf9 Qz1c10 Qz1c16 Qz1c11 Qz1c24 Qz3 Qz2b5 Qz1c2c Qz1899 Qz1388 Qz1531 Qzde Qz1c23 Qz1c2d Qz11ff Qz473 Qz1019 Qz1bef Qzf21 Qz18 Qzdf7 Qze89 Qz36e Qz123e Qz81 Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Import Qz2ac Qz1c2b Qz4a Qzd4 Qz4f5 Qze6b Qz1c48 Qz60c Qz1483 Qz1d06 Qz1895 Qz1d07 Qz55 Qz127b Qz477 Qz54 Qz31e Qz479.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Definition load_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").



Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Definition load_allowed f:=stack_effect f || arithmetic_reader 5 f || load_writers f.
Lemma load_allowed_ok:invariant_check neutral_statement load_allowed(function_body guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma high_target_banks {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
qbb origin ev rec s ->gas_cell s ev 112=gas_cell origin ev 112 ->
qbb origin ev rec t /\gas_cell t ev 112=gas_cell origin ev 112.
Proof.
intros Fr Gap G W Q Ptr;split;[exact(high_keys_banks origin s t ev rec Fr Gap G W (proj1 Q)(proj2 Q))|].
rewrite <-Ptr;unfold gas_cell;apply W.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition load_writer_run {F}(h x z:state 64 F):=
exists site f args body ls rt r,
load_writers f=true /\lreach(function_body guestFn_op_sload)h site x /\calls_here site f args /\
Qz81.entry_call x f args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(r,z) /\finish_or_error r.

Theorem sload_observe {F}(I:state 64 F->Prop)(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->I x ->I y) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation (function_body guestFn_op_sload) h (fun x=>qbb h ev rec x /\I x) site f args) ->
(forall x z,load_writer_run h x z ->qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->
I h ->qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
set(Q:=fun y:state 64 F=>qbb h ev rec y /\I y).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq D By (B & Ptr);split;[exact(qbb_data h x y ev rec Eq B)|exact(Keep x y Eq D By Ptr)]).
assert(Lift:forall x z,load_writer_run h x z ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->
qbb h ev rec x ->I x ->Q z).
{ intros x z Call G H B W;exact(conj(high_keys_banks h x z ev rec Fr Gap G H (proj1 B)(proj2 B))(High x z Call B W G H)). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move load_allowed _ M load_allowed_ok r t (conj Live Init) Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold load_allowed in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply lexical_invocation_from_reached;exact(StackStep site f args Stack Here).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W). }
pose proof Ch as Writer.
unfold load_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Saved) En Body Flow.
assert(Call:load_writer_run h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(Lift x z Call _ _ W Saved);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Saved) En Body Flow.
assert(Call:load_writer_run h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
refine(Lift x z Call _ _ W Saved);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
refine(Lift x z Call _ _ W Saved).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros addr A;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr (N.le_trans _ _ _ Floor A)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
refine(Lift x z Call _ _ W Saved).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.

Theorem sload_frame {F}(I:state 64 F->Prop)(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,memory_globals y=memory_globals x ->I x ->I y) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation (function_body guestFn_op_sload) h (fun x=>qbb h ev rec x /\I x) site f args) ->
(forall x z,qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->
I h ->qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
exact(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames (fun x y Eq _ _=>Keep x y Eq) StackStep
(fun x z _=>High x z) Init Live Run Good).
Qed.

Theorem sload_light {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\gas_cell t ev 112=gas_cell h ev 112.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
refine(sload_frame (fun x=>gas_cell x ev 112=gas_cell h ev 112) h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ eq_refl Live Run Good).
- intros x y Eq Ptr;unfold gas_cell;rewrite(f_equal (@fst _ _) Eq:memory y=memory x);exact Ptr.
- intros site f args Stack Here x b ls rt o z At (W & Ptr) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(target_slot x ev rec Fr Gap (proj1(proj1 W)))as(Clear & _ & Sx).
exact(eq_trans(proj2(proj2(packet_stack_writer _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x z W Ptr G H;exact(proj2(high_target_banks h x z ev rec Fr Gap G H W Ptr)).
Qed.
End Qz1d08.

Module Qz1d09.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz182f Qz1321 Qzdf7 Qze97 Qz670 Qz8f2 Qz159 Qz4f.
Open Scope N_scope.
Lemma buffer_reservations {F}(x y:state 64 F)(kb:word 64) bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=w2n heap_limit ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory y a=memory x a) ->
preserves_reservations x y bs tx msg fence first.
Proof.
intros(hp & old & fresh & warm & Layout) K88 Fit (Lo & Hi) G D B W.
pose proof Layout as(P & Al & Lim & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & Gr & _).
assert(Py:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite G;exact P).
refine(layout_reservations x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout
Py Al (conj(N.le_refl _)Lim) ltac:(now rewrite G) ltac:(now rewrite G) D B _).
intros a Cell;pose proof(lookup_layout_below x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a Cell)as End.
destruct Cell as[C|[C|[C|(r & b & len & I & S & C)]]];unfold contained_word in C;try solve[apply W;lia].
assert(Key:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away.
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early S)as Before.
unfold segment_apart in Away,Before;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia.
Qed.
End Qz1d09.

Module Qz1d0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qzd65 Qz184f Qz1837 Qz6aa Qz1787 Qzf7a Qz6a8 Qzd4 Qz3 Qz1 Qz1386 Qzed5 Qz18 Qzed2 Qzf7c Qzefe Qz11a9 Qz1829 Qze99 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qzf79 Qz6a5 Qzf83 Qz159 Qzc06 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.

(* The two message tables have different key widths. The record
   binding identifies the owner even after an array relocation. *)
Definition warm_binding {F}(s:state 64 F)msg r:Prop:=
gas_cell s msg 152=Word(table_address r) \/ gas_cell s msg 160=Word(table_address r).

Lemma warm_binding_spec {F}(s:state 64 F)msg r:
warm_binding s msg r ->
exists spec,List.In spec message_access_rows /\gas_cell s msg(record_offset spec)=Word(table_address r).
Proof.
intros [A|K].
- exists(Build_record_table 152 20 24 4);split;[now left|exact A].
- exists(Build_record_table 160 52 56 4);split;[right;now left|exact K].
Qed.

(* A scratch key need not be resident below the current heap pointer. *)
Import Qz66e Qz1378.

Definition warm_query r hp key :=
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) \/
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r).

Theorem warm_query_owned {F}(s t:state 64 F)bs tx msg fence first r hp key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
mutable_cells s t tx hp /\exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M (h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run.
pose proof(heap_fold s hp h0 H Ptr)as E;subst h0.
destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(reusable_address_unique s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(reusable_set_segment s t hp r key value ret (proj1 Row) H Max M ArgD Key Val Run)as Keep.
assert(Mutable:mutable_cells s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(journal_mutable_spec off I)as(specQ & InSpec & Mut & E);subst off.
destruct(row_binding_member s tx tx_rows fresh specQ Tx InSpec)as(preR & row & postR & Parts & (Sq & _)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(reusable_address_unique s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
rewrite Eq in Gr,ND.
destruct(setter_layout_globals s t hp ret M H A Max Run)as(_ & top & P & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Next:exists arrays,reusable_instance_group t top owns(front++replace_arrays r arrays::post) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ assert(Cases:truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order)).
{ destruct Q as[Regular|Resident].
- exact(public_set_supported_key s t hp r key (Word value) ret Row H A Max Regular M ArgD Key Val Run).
- exact(resident_query_truncate_result s t hp r key value ret Row H A Max Resident M ArgD Key Val Run). }
destruct Cases
as[Same|(ns & ord & stop & Ps & _ & Grown)].
- exists(table_arrays_at r);replace(replace_arrays r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(raise_row_bound _ _ _ _ Same(proj1 Span))as New.
exact(bounded_segment_member s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(heap_fold t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(relocated_segment_member s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays & Group & W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,fresh,(pre++replace_arrays r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(updated_row_bindings t msg _ pre r post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
*
replace ((old++fresh)++(pre++replace_arrays r arrays::post))with(front++replace_arrays r arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem warm_set_owned {F}(s t:state 64 F)bs tx msg fence first r hp key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
mutable_cells s t tx hp /\exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros B T F0 M Tables Slot Row H Q ArgD Key Val Run.
exact(warm_query_owned s t bs tx msg fence first r hp key value ret owns B T F0 M Tables Slot Row H
(or_introl Q) ArgD Key Val Run).
Qed.
End Qz1d0a.

Module Qz1d0b.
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
Import Qzd65 Qzdef Qz1d09 Qz1862 Qz182f Qz1d0a Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qzf18 Qz16a Qz1388 Qz1531 Qz138a Qzde Qzf20 Qz18 Qzdf7 Qzdf2 Qz67 Qz19a8 Qz40 Qz54 Qz6f5 Qz1659 Qze97 Qz5 Qzc08 Qz8f2 Qz6ac Qz1530 Qz6a5 Qz8f.
Import Qz137b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* The storage key already belongs to the message layout.  Use that
   separation to admit a resident query without ordering the warm tables. *)
Lemma packet_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
packet_reservations c t bs tx msg fence first (fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(gas_cell e msg 160=Word(table_address b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
assert(Q:warm_query b hp(block_key_address bs)).
{ right;refine(allocated_region_supplies_resident_query hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size (-> & ->) Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_ & _ & _ & _ & TF & FM & _).
pose proof(proj2 Order)as BT.
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Pre:preserves_reservations c e bs tx msg fence first).
{ refine(buffer_reservations c e (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rx
(N.le_refl 88) _ Order G1 D1 B1 (fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(packet_reservations_trans c e _ bs tx msg fence first (fun _ _=>True) (packet_reservations_low c e _ _ _ _ _ _ Pre _) _).
{ intros ptr LoP _;apply U1;right;lia. }
refine(packet_reservations_trans e u2 _ bs tx msg fence first (fun _ _=>True) _ (packet_reservations_frame u2 _ bs tx msg fence first (fun _ _=>True) Final)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X Re RX)as Tables.

assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(warm_query_owned e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables
(or_intror Field) Tb2 Hp Q T K V Run2)as(Post & Keep & _).
split;[exact(runtime_table_restriction u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc (or_intror Hit) Cell).
Qed.
End Qz1d0b.

Module Qz1d0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1d09 Qz1862 Qz1c14 Qz1c15 Qz1c24 Qz3 Qzf18 Qz1388 Qz1531 Qzde Qz11ff Qz473 Qz1019 Qz1bef Qz1d08 Qzf21 Qz18 Qzdf7 Qz9d Qze89 Qz2ac Qz123e Qz31e Qz81 Qz1d0b Qze97 Qz5 Qz1010 Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem packet_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>packet_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first)
by exact(proj1(P _ (proj1 Links))).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _ (lreach_reached _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->Pass x z).
{ intros G W;refine(packet_reservations_low x z _ _ _ _ _ _ (buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _) _).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold load_writers in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia) At Here En Body Flow)as(G & W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:evm_quiet_fn f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
refine(packet_reservations_trans x c z bs tx msg fence first _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
pose proof(packet_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia) Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order (rt_same x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl) Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post & Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+ exact(Get eq_refl v eq_refl).
Qed.
End Qz1d0c.

Module Qz1d0d.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1453 Qz19ed Qzc5b Qz3 Qz144e Qz1383 Qz1454 Qz11fd Qz31e Qz54 Qz5 Qz1010.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Definition before_storage_calls f:= List.existsb(fun n=>bool_decide(f=n))
(List.map strlit ["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"]).
Definition storage_binding:=bind_key(strlit "v").
Definition storage_phrase:=Eval vm_compute in match first_mark_before_call storage_binding (strlit "get_storage")
(function_body guestFn_op_sload) with Some p=>p|None=>Skip end.
Local Example before_storage_checked:contextual_prefix_check (fun _=>false) storage_binding before_storage_calls
(function_body guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

(* The witness cache can relocate inside get_storage. Only require the
   original cache and its separation properties up to the call site. *)
Theorem sload_before_get {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=guest_table ->P(state_frame h) ->
lexical_frame_calls (function_body guestFn_op_sload) h P before_storage_calls ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
P(state_frame x) /\site=storage_phrase.
Proof.
intros C Init Calls At Here.
destruct(first_mark_run storage_binding (strlit "get_storage") (function_body guestFn_op_sload)
storage_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) storage_binding before_storage_calls _ _ _ _ C
ltac:(intros p Bad;discriminate) Calls Prefix before_storage_checked (lr0 _ _) Init)as Ready.
unfold storage_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(b & ls & rt & v & u & _ & _ & _ & _ & Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End Qz1d0d.

Module Qz1d0e.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1453 Qz19ed Qzc5b Qz3 Qz144e Qz1383 Qz1454 Qz11fd Qz31e Qz54 Qz5 Qz1010.
Import Qz1d0d Qz320 Qz1577 Qz81 Qz18 Qz55 Qzde Qze93 Qz473 Qz477 Qz4f Qz1576.
Import Parameters.
Import Qze3 Qze6b.
Import Qz2ac.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Lemma load_exit_words {F}(h t x z:state 64 F) ev rec site args body ls rt r v:
mapped h ->frame_record ev ->startup_stack z ev rec ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall p,w2n p+8<=scratchStart ->memory t p=memory z p.
Proof.
intros M Fr St Run Good At Here En Body.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(mapped_preserved _ _ _ _ Body Mx)as Mz.
destruct(first_mark_run storage_binding (strlit "get_storage") (function_body guestFn_op_sload)
storage_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold storage_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(p & l & ty & w & u & _ & _ & _ & _ & Later)].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(storage_phrase,mid))as[out last]eqn:Exit.
destruct(caller_path_exit_memory _ _ _ _ _ Prefix out last Exit)as(end_ & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
cbn[calls_here]in Here;destruct Here as(_ & Ha);subst args.
destruct En as(vs & Args & Look & Left).
unfold storage_phrase in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_ && _)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in *;set(entry:=s)in * end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as <- <-.
destruct(stack_phrase_catalog_footprint tail entry y ev rec 5 result
ltac:(vm_compute;reflexivity) Mz Fr St Post ltac:(destruct result;[exact Good|contradiction]))as(_ & _ & Words).
intros p Hi;rewrite(f_equal fst Same:memory t=memory y);exact(Words p Hi).
- injection Exit as <- <-;destruct Good.
Qed.
End Qz1d0e.

Module Qz1d0f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1862 Qz1c28 Qz3 Qzde Qz473 Qz1bef Qz1c2b Qz1d08 Qzf21 Qz18 Qzdf7 Qz1c51 Qz31e Qz81 Qz1d0c Qz1828 Qz5 Qz1010 Qz1577 Qz8f2 Qz6ac Qz159.
Import Qz1d0e Qz1c2d Qze89 Qz123e Qz1377 Qz670 Qz55 Qzf0d Qz2ac.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition load_words {F}(x z:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):=
forall X,runtime_tables_owning x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->w2n msg+176<=w2n b ->contained_word b len addr ->
memory z addr=memory x addr.

Theorem packet_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>packet_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->load_words x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->
load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
(* Once get_storage returns, the suffix is stack-only. The second
    disjunct therefore records the final result without re-establishing
    a table invariant at the end of the storage lookup. *)
set(Done:=load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:I t).
2:{ destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(proj2(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (or_introl(packet_reservations_frame h h _ _ _ _ _ _ eq_refl)) Q Run Good)).
- intros x z E D B [Prior|Result];[left|now right].
refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior (packet_reservations_low x z _ _ _ _ _ _ _ _)).
+ intros owns R;refine(runtime_tables_heap_frame x z _ _ _ _ _ owns R D B _ _).
* intros k _;now rewrite(f_equal snd E:globals z=globals x).
* intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+ intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At (Bank & Prior) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj (proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior (packet_reservations_low x z _ _ _ _ _ _ _ (fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp & _ & _ & _ & Hp & A & Lim & _).
refine(owning_heap_frame x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z (site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow) Bank [Prior|Result] Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(high_keys_banks h x z ev rec Fr Gap Keys Words (proj1 Bank)(proj2 Bank))as Bz.
pose proof(load_exit_words h t x z ev rec site args body ls rt o v M Fr (proj1(proj1(proj1 Bz))) Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx & Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold contained_word in Cell;lia. }
left;refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior
(packet_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qz1d0f.

Module Qz1d10.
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
Import Qz1c6 Qz152a Qz3 Qz17c Qz450 Qz138d Qz1a9 Qz32a Qz23 Qz6ad Qz8d4 Qz8ec Qz152b Qz876 Qz6a3 Qz41a Qze0 Qz18 Qz2ac Qz320 Qz8eb Qze1 Qz81 Qz88f Qz330 Qz32b Qze3 Qz138e Qz5 Qz1e Qz890 Qz173 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition block_key_bounds {F}(s:state 64 F):=exists bs key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)evm_key_name=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem state_init_key_bounds {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
block_key_bounds t.
Proof.
intros M Base Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(A:reached Qz1e.entry_call start (allocate_global_bytes(strlit "bs")80) u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(block_allocation_evm_key start u (allocate_global_bytes(strlit "bs")80) M Base eq_refl A)as(ws & BaseW & AlW & _ & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact BaseW|];split;[exact AlW|];split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) eq_refl _ _ Init);cbn [snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.

Theorem initialized_block_key_bounds input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->block_key_bounds st.
Proof.
intros D start Site.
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_key_bounds start _ _ _ M (declaration_base _ _ _ D) E Run).
Qed.

Theorem initialized_dispatch_key_bounds input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->block_key_bounds s.
Proof.
intros D start Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_bounds input ctxt s0 k st D Reach)as(bs & ws & BaseW & Al & B & W & Room).
pose proof(path_code _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact BaseW|];split;[exact Al|];split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qz1d10.

Module Qz1d11.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.
Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189e Qz1ae8 Qz1582 Qzf33.
Import Qz1af5 Qz165f.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import lemmas.
Import Qz12c1 Qze63 Qz127b Qz12d3 Qz3c9 Qze70.
Import Qz1af8 Qz12d4 Qz1a9 Qz189e Qz12d2.
Open Scope N_scope.

(* frame_dispatch_call where the dispatcher either keeps the executing frame's banks and buffer, or returns into a launch L. *)
Lemma frame_call_split {F}(s t:state 64 F)ev rec op(L:state 64 F->Prop):
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
(bank_words s z ev rec /\buffered_stack z ev rec) \/(exists rv,r=Some(panSem.Return rv) /\L z)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(bank_words s t ev rec /\placed_frame_buffer t ev) \/(exists z,L z /\t=set_locals(locals s)z).
Proof.
intros Fetch M Fr Gap Action Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(grade & W).
destruct(frame_call_execution s t op grade (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as[(Bw & Bs)|(rv' & _ & Lz)].
+ left;split;[exact(bank_words_data s z _ ev rec eq_refl Bw)|exact(proj2(buffered_frame_transfer z(set_locals(locals s)z)ev rec eq_refl Bs))].
+ right;exists z;split;[exact Lz|reflexivity].
- destruct(Action z _ Run eq_refl)as[(Bw & Bs)|(rv' & E & _)];[|discriminate E].
left.
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct Bw as(Lz & Keep).
split.
+ split.
* exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
* intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
+ destruct(buffered_frame_transfer z entry ev rec eq_refl Bs)as((Ez & Cz & Bz & Sz) & Gz).
destruct(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
exact(proj2(buffered_frame_transfer u t ev rec End(conj(conj Et(conj Ct(conj Bt St)))(exception_buffer entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz)))).
Qed.
End Qz1d11.

Module Qz1d12.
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
Import Qz12d2 Qz1 Qz1a9 Qz127b Qz18 Qz2c Qz165f Qz12c1 Qz1c2c Qz1bef Qz1c5c Qz1d11 Qzde Qz188a Qz189e Qz81 Qz54 Qz55 Qz3 Qz5 Qz1e Qz1c2b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Theorem simple_dispatch_handler {F}(s t:state 64 F) ev rec op:
List.In op simple_ops ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
(forall h,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->mapped h ->qbb s ev rec h ->
forall u r,evaluate(function_body(simple_decl op),h)=(r,u) ->Qz473.finish_or_error r ->qbb s ev rec u) ->
evaluate(frame_dispatch_call,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Byte Fetch M Fe Gap Sx Bf WW Call.
pose proof(reached_dispatch_entry _ s s t(n2w op)(proj1 M)(reached_root frame_dispatch_call s) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(frame_call_split s t ev rec(n2w op)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_ & Bad & _)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(o,t') ->
state_frame z=state_frame t' ->Qz473.finish_or_error o ->bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
pose proof(qbb_frame s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(qbb_frame s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B & P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(handler_return_gen _ s (dispatch_entry s(n2w op)) z op _ _ rv(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(handler_exception_gen _ s (dispatch_entry s(n2w op)) z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
End Qz1d12.

Module Qz1d13.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbcb Qz1073 Qz1074 Qz31f Qz318 Qz11c3 Qze0 Qz81 Qze1 Qz32a Qz31e Qz173 Qz54 Qz3 Qz5 Qz1 Qzef Qzb04 Qz1187 Qz42 Qz44a Qz4f9.

Local Opaque evaluate guest_table.
Definition cache_reader_body:=function_body guestFn_ws_get_storage.
Definition cache_entry_mark (p:prog 64):bool:=
match p with
| Dec tab One (panLang.Load One(Op Add[Var Global ws;Const off]))(DecCall result(Comb[One;One])f _ _)=>
bool_decide(tab=strlit "t" /\ws=strlit "ws" /\off=n2w 32 /\result=strlit "m" /\f=strlit "htab_get")
|_=>false end.
Definition calls_storage_cache f:=bool_decide(f=strlit "ws_storage_trie").
Definition scoped_storage_cache_call (p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>calls_storage_cache f|_=>false end.
Definition storage_cache_use:prog 64:=
match cache_reader_body with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition storage_root_tail_read:prog 64:=
match cache_reader_body with DecCall _ _ _ _ q=>q|_=>Skip end.

Definition storage_cache_gate:prog 64:=
match storage_root_tail_read with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_cache_guard:prog 64:=
match storage_cache_gate with Seq g _=>g|_=>Skip end.
Definition cache_gate_mark (p:prog 64):bool:=
match p with Seq _ q=>scoped_storage_cache_call q|_=>false end.
Local Example storage_cache_gate_shape:storage_cache_gate=Seq storage_cache_guard storage_cache_use.
Proof. reflexivity. Qed.
Local Example root_reader_shape:cache_reader_body=
DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]storage_root_tail_read.
Proof. reflexivity. Qed.
Local Example incoming_witness_cache:
forallb(declaration_origin cache_entry_mark calls_storage_cache)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent cache_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent cache_entry_mark(fun _=>false))(fun _=>true)cache_reader_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_call_sites:
guest_sites scoped_storage_cache_call cache_reader_body=[storage_cache_use;storage_cache_use].
Proof. vm_compute;reflexivity. Qed.
Definition storage_read_prefix_helper f:=existsb(fun k=>bool_decide(f=k))storage_reader_names&&
negb(bool_decide(f=strlit "ws_get_storage")).
Local Example storage_cache_root_prefix:
forallb(excluded_entry scoped_storage_cache_call storage_read_prefix_helper)(functions guestAst)=true /\
forallb(excluded_entry cache_gate_mark storage_read_prefix_helper)(functions guestAst)=true /\
excludes_before_gate cache_gate_mark scoped_storage_cache_call storage_read_prefix_helper cache_reader_body=true /\
checked_marked_prefix cache_gate_mark storage_read_prefix_helper cache_reader_body=true /\
excludes_site scoped_storage_cache_call storage_read_prefix_helper storage_cache_guard=true /\
Qz42.framed(strlit "root")storage_cache_guard=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_gate_sites:
guest_sites cache_gate_mark cache_reader_body=[storage_cache_gate;storage_cache_gate].
Proof. vm_compute;reflexivity. Qed.

Local Lemma use_has_no_nested_cache {F}(s t:state 64 F):
forallb(excluded_entry scoped_storage_cache_call storage_read_prefix_helper)(functions guestAst)=true ->
code s=guest_table ->reached storage_cache_use s storage_cache_use t ->t=s.
Proof.
intros Closed C At.
destruct(reach_first _ _ _ _ At)as[(_ & <-)|(body & en & Step & Rest)];[reflexivity|].
exfalso.
pose proof(child_code _ _ _ _ C Step)as Ce.
assert(Safe:excludes_site scoped_storage_cache_call storage_read_prefix_helper body=true).
{ unfold storage_cache_use,cache_reader_body in Step.
cbn[function_body guestFn_ws_get_storage panLang.body]in Step.
inversion Step;subst;[|reflexivity].
eapply excluded_body;[exact Closed|exact C|eassumption|reflexivity]. }
pose proof(excluded_reach _ _ Closed _ _ _ _ Ce Safe Rest)as No.
change(true=false)in No;discriminate.
Qed.
Local Transparent guest_table.
Local Example root_reader_lookup:FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Local Lemma binding_path_step {F} mark target (u s:state 64 F) k sh f args tail:
mark(DecCall k sh f args tail)=false ->
caller_path mark target u (DecCall k sh f args tail)s ->
exists p ls rt rv done,
entry_call s f args p ls rt /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),done) /\
shape_of rv=sh /\caller_path mark target u tail(set_var k rv(set_locals(locals s)done)).
Proof.
intros Off Path;inversion Path;subst;[congruence|].
do 5 eexists;split;[eassumption|split;[eassumption|split;[first [eassumption|reflexivity]|eassumption]]].
Qed.

Local Lemma exact_cache_binding(root:word 64):
lookup_code guest_table(strlit "ws_storage_trie")[ValWord root]=
Some(cache_body,(FEMPTY |+ (strlit "root",ValWord root),One)).
Proof.
unfold lookup_code;rewrite cache_decl.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem returned_root_at_storage_cache {F}(s cache:state 64 F):
code s=guest_table ->
reached cache_reader_body s cache_body cache ->
exists (entry done:state 64 F)root,
state_frame entry=state_frame s /\
evaluate(storage_root_body,entry)=(Some(panSem.Return(ValWord root)),done) /\
has_word cache(strlit "root")root.
Proof.
intros C E;destruct incoming_witness_cache as(D & Parents & Root).
destruct(reached_incoming cache_entry_mark (fun _=>false) calls_storage_cache D Parents cache_reader_body s cache cache_body
C Root eq_refl E eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Lookup & _) & ->)]);[discriminate|].
assert(Mark:scoped_storage_cache_call site=true)
by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name).
pose proof(reached_selected _ _ _ _ _ C Site Mark)as Member.
rewrite storage_cache_call_sites in Member.
assert(SiteEq:site=storage_cache_use)by(destruct Member as[<-|[<-|[]]];reflexivity).
subst site.
destruct storage_cache_root_prefix as(Closed & Gates & Before & Prefix & Guard & Slots).
destruct(reaches_through_gate cache_gate_mark scoped_storage_cache_call storage_read_prefix_helper
Closed cache_reader_body s storage_cache_use caller C Before Site Mark)
as(gate & midpoint & Marked & At & GatePath).
pose proof(reached_selected _ _ _ _ _ C At Marked)as InGate.
rewrite storage_cache_gate_sites in InGate.
assert(G:gate=storage_cache_gate)by(destruct InGate as[<-|[<-|[]]];reflexivity).
subst gate.
pose proof(checked_mark_is_caller_prefix _ _ Gates _ s _ midpoint Prefix C At Marked)as Path.
rewrite root_reader_shape in Path.
destruct(binding_path_step _ _ _ _ _ _ _ _ _ eq_refl Path)
as(body & root_locals & rshape & val & done & (avs & _ & L & _) & Run & Typed & Tail).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C root_reader_lookup L)as ->.
destruct(shaped_one val Typed)as(root & ->).
pose proof(spine_slot_sound _ _ _ _ _ (strlit "root") Tail eq_refl)as Saved.
assert(Keep:has_word midpoint(strlit "root")root)
by(unfold has_word;rewrite Saved;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MidCode:code midpoint=guest_table)by exact(path_code _ _ C _ _ At).
rewrite storage_cache_gate_shape in GatePath.
destruct(reach_first _ _ _ _ GatePath)as[(Eq & _)|(q & en & Step & Rest)];[discriminate Eq|].
pose proof(child_code _ _ _ _ MidCode Step)as EnCode.
inversion Step;subst.
- pose proof(excluded_reach _ _ Closed _ _ _ _ MidCode Guard Rest)as No.
change(true=false)in No;discriminate.
- pose proof(use_has_no_nested_cache _ _ Closed EnCode Rest)as Same;subst en.
lazymatch goal with E:evaluate(storage_cache_guard,midpoint)=(None,caller) |- _=>
pose proof(framed_sound (strlit "root") storage_cache_guard Slots midpoint caller None E Logic.I)as Fin end.
assert(Arg:has_word caller(strlit "root")root)by(unfold has_word;now rewrite Fin).
change(strlit "ws_storage_trie"=fn /\[Var Local(strlit "root")]=args)in Here.
destruct Here as[<- <-].
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(path_code _ _ C _ _ Site),exact_cache_binding in Lookup.
pose proof(f_equal(fun x=>
match x with Some(_,(fields,_))=>FLOOKUP fields(strlit "root")|None=>None end) Lookup)as Key.
change(Some(ValWord root)=FLOOKUP ls(strlit "root"))in Key.
exists(set_locals root_locals(dec_clock s)),done,root.
exact(conj eq_refl(conj Run(eq_sym Key))).
Qed.
End Qz1d13.

Module Qz1d14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz76 Qz4f5 Qz1bf9 Qz1c16 Qz1c11 Qz1aa4 Qz3 Qz6a1 Qzcf3 Qz1388 Qz1531 Qz334 Qz11ff Qz18 Qze89 Qz2ac Qz123e Qz1024 Qz31e Qz81 Qz55 Qz60c Qz1483 Qz12c5 Qz5 Qz1010 Qz8e Qz63.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition storage_quiet f:=storage_calls f && evm_quiet_fn f.
Example storage_cursor_checks:
invariant_check neutral_statement storage_quiet(function_body guestFn_get_storage)=true /\
invariant_check neutral_statement storage_quiet(function_body guestFn_ws_get_storage)=true /\
invariant_check neutral_statement storage_quiet(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem storage_cursor_at {F}(s t:state 64 F)root sp q:
mapped s ->scratch_value sp(globals s) ->
invariant_check neutral_statement storage_quiet root=true ->
lreach root s q t ->scratch_value sp(globals t).
Proof.
intros M Ptr Test L.
refine(reflected_lexical_invariant root s (fun x=>scratch_value sp(globals x)) _ (proj1 M)
storage_quiet _ q t Test Ptr L).
- intros x y Eq H;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Ok Here x body ls rt r z At H En Run Flow.
apply andb_true_iff in Ok as[Good Quiet].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 Mx) Quiet En Run Flow)as(v & ->).
destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) storage_helpers storage_seed (storage_seed_env sp))as Env.
exact(Env f Good vs body ls rt Lookup (dec_clock x) z v Mx H Run).
Qed.

Definition world_body:=function_body guestFn_ws_get_storage.
Definition world_leaf f:=f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/
f=strlit "keccak256" \/f=strlit "trie_lookup".
Definition world_allow f:=evm_quiet_fn f && (arithmetic_reader 8 f ||
bool_decide(f=strlit "alloc" \/f=strlit "heap_release" \/f=strlit "rlp_decode_fully" \/world_leaf f)).
Example world_checked:invariant_check neutral_statement world_allow world_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_keeps_memory {F}(s t:state 64 F) args b ls rt v:
code s=guest_table ->Qz81.entry_call s(strlit "heap_release")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->memory t=memory s.
Proof.
intros C En Run.
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
cbn[function_body guestFn_heap_release body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
exact(proj1(ret_const _ _ _ _ Run)).
Qed.

Definition world_leaves {F}(s:state 64 F)(floor:N):=
forall site x f args b ls rt z v,
lreach world_body s site x ->calls_here site f args ->world_leaf f ->
Qz81.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
unchanged_above x z floor.

Theorem world_high {F}(s t:state 64 F)floor sp ret:
mapped s ->scratch_value sp(globals s) ->w2n sp<=floor ->
(forall site x args,lreach world_body s site x ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas x) ->
world_leaves s floor ->evaluate(world_body,s)=(Some(panSem.Return ret),t) ->
unchanged_above s t floor.
Proof.
intros M Ptr Bound Arena Leaves Run.
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
unchanged_above s x floor ->unchanged_above s y floor).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(checked_lexical_exit world_body s (fun x=>unchanged_above s x floor) Same world_allow _ M world_checked
_ t (fun _ _=>eq_refl) Run Logic.I).
intros site f args Check Here x b ls rt r z At H En Body Flow a High.
apply andb_true_iff in Check as[Quiet Check].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(quiet_call_finishes_as_return x z f args b ls rt r (proj1 Mx) Quiet En Body Flow)as(v & ->).
rewrite <-(H a High).
apply orb_true_iff in Check as[Read|Other].
- now rewrite(proj1(Qz1388.reader_entry x z f args b ls rt _ (proj1 Mx) Read En Body)).
- apply bool_decide_spec in Other as[->|[->|[->|Leaf]]].
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
rewrite(allocating_call_memory vs b ls rt (dec_clock x) z v Lookup (proj1 Mx) Body);reflexivity.
+ now rewrite(release_keeps_memory x z args b ls rt v (proj1 Mx) En Body).
+ destruct(Arena site x args At Here)as(hp & fp & top & P & O).
pose proof(storage_cursor_at s x world_body sp site M Ptr (proj1(proj2 storage_cursor_checks))At)as K.
unfold scratch_value,scratch_key in K;rewrite(proj2(proj2 P))in K;injection K as <-.
destruct(decoder_rlp_result x z (strlit "rlp_decode_fully") args b ls rt _ hp fp top (or_introl eq_refl) Mx P O En Body Logic.I)
as(_ & _ & _ & Keep).
exact(Keep a(N.le_trans _ _ _ Bound High)).
+ exact(Leaves site x f args b ls rt z v At Here Leaf En Body a High).
Qed.

Theorem world_read_at {F}(s:state 64 F) sp floor:
mapped s ->scratch_value sp(globals s) ->w2n sp<=floor ->
(forall x z v,reached read_storage_body s world_body x ->scratch_value sp(globals x) ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->
(forall site y args,lreach world_body x site y ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas y) /\
world_leaves x floor) ->
world_read_frame s floor.
Proof.
intros M Ptr Bound Sites site x args b ls rt z v L Here En Body.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(world_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Fn)as ->.
pose proof(storage_cursor_at s x read_storage_body sp site M Ptr (proj1 storage_cursor_checks)L)as K.
destruct(Sites (set_locals ls(dec_clock x)) z v
(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1024.call_child _ _ _ _ _ _ _ Here En)) K Body)as(A & W).
exact(world_high (set_locals ls(dec_clock x)) z floor sp v Mx K Bound A W Body).
Qed.
End Qz1d14.

Module Qz1d15.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz33d Qz341 Qz3 Qz1 Qzac Qz33e Qzab Qz353 Qz4a Qz18 Qz67 Qz40 Qz64 Qz5 Qz4d Qz8e Qz8f Qz63 Qz98 Qz62 Qzf5 Qz356 Qz65 Qz99 Qz66 Qz342 Qzb2 Qza7 Qz343 Qz60 Qz61.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

(* Only the predecessor links are needed here. The ranked decoder supplies
   the frame kinds and the lower bounds at each iteration. *)
Inductive below_stack (hi:N)(m:word64->word_lab 64):word64->Prop:=
| below_nil:below_stack hi m(n2w 0)
| below_push:forall q prev,w2n q+88<=hi ->m q=Word prev ->
below_stack hi m prev ->below_stack hi m q.

Lemma below_head hi m q:q<>n2w 0 ->below_stack hi m q ->
w2n q+88<=hi /\exists prev,m q=Word prev /\below_stack hi m prev.
Proof. intros NZ B;inversion B;subst;[contradiction|eauto]. Qed.

Lemma below_transfer fs m m' lo top hi:
witness_chain m lo scratchEnd top fs ->below_stack hi m top ->
(forall a,lo<=w2n a ->m' a=m a) ->below_stack hi m' top.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch B Keep.
- cbn[witness_chain]in Ch;subst;constructor.
- destruct Ch as(NZ & Low & _ & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ B)as(End & p & L & Rest).
rewrite Link in L;injection L as <-.
apply(below_push _ _ _ prev End);[rewrite Keep by lia;exact Link|].
eapply IH;[exact Tail|exact Rest|intros;apply Keep;lia].
Qed.

Definition ceiling_state {F}(s:state 64 F)hi:=
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=hi) /\
exists top,has_word s top_key top /\below_stack hi(memory s)top.

Lemma decode_cursor_le {F}(s t:state 64 F) hp fp sp root fs:
witness_configuration s hp fp sp root fs 1 ->evaluate(snd witness_loop,s)=(None,t) ->
exists q,FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\w2n q<=w2n sp.
Proof.
intros(M & Ptr & O & Top & Mode & Chain & Owners & _) E.
rewrite (enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct Post as [(Val & Pt & _)|[(child & Val & _ & Pt & _)|(f & New & _)]].
- rewrite Val in D;rewrite(child_decode_tail entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- rewrite Val in D;rewrite(child_decode_tail entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- destruct New as(q & Val & NZ & Floor & Room & Pt & Ot & Fields & Ch).
rewrite Val in D.
pose proof (record_decode_tail entry u q D Tail) as Install.
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert (Lim:w2n sp<=scratchEnd) by (destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install)
as(_ & _ & _ & _ & G & _).
exists q;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;exact(proj2(proj2 Pt))|lia].
Qed.

Lemma body_ceiling {F}(s t:state 64 F)hp fp sp root fs mode hi:
witness_configuration s hp fp sp root fs mode -> ceiling_state s hi ->
evaluate(snd witness_loop,s)=(None,t) -> ceiling_state t hi /\ unchanged_above s t hi.
Proof.
intros Config ((sp0 & Ptr & Bound) & r0 & T0 & Stack) Run.
pose proof Config as (M & P & O & Top & Md & Ch & Own & Kind).
rewrite(proj2(proj2 P))in Ptr;injection Ptr as <-.
pose proof(same_local_word s top_key root r0 Top T0)as <-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_ & H & L & R & _);lia).
destruct Kind as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(resolve_iteration_decreases s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(next & m & _ & Pt & _ & NewTop & _ & _ & Other & _).
destruct Ch as(NZ & Lo & Size & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ Stack)as(End & p & Lk & Rest).
rewrite Link in Lk;injection Lk as <-.
assert(Offset:w2n(root+n2w 80)%w=w2n root+80)by(rewrite frame_slot_offset by lia;lia).
assert(Outside:unchanged_above s t(w2n root+88))by
(intros a H;apply Other;[lia|intros ->;lia]).
split;[|intros a H;apply Outside;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists root;split;[exact NewTop|].
apply(below_push _ _ _ prev End).
+ rewrite Other;[exact Link|lia|intros E;apply(f_equal w2n)in E;lia].
+ eapply below_transfer;[exact Tail|exact Rest|exact Outside].
- destruct fs as[|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top)in Run.
destruct(assignment_state _ _ _ _ Run)as(w & _ & ->).
split;[|intros a H;reflexivity].
split;[exists sp;exact(conj(proj2(proj2 P))Bound)|].
exists(n2w 0);split;[|constructor].
unfold has_word,top_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top.
+ pose proof Ch as(NZ & Lo & Size & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ Stack)as(End & p & Lk & Rest).
rewrite Link in Lk;injection Lk as <-.
destruct f as[|slot].
* destruct(extension_iteration_link s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia) Cap Ch Run)
as(q & L & T & Keep).
rewrite Link in L;injection L as <-.
destruct(extension_iteration_decreases s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia) Cap Ch Run)
as(_ & _ & _ & _ & Pt & _).
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists prev;split;[exact T|].
eapply below_transfer;[exact Tail|exact Rest|intros;apply Keep;lia].
* destruct(proj1 Own)as(br & Br & Fit).
destruct(branch_iteration_decreases s t hp fp sp scratchEnd br root child slot fs 0
M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as(_ & _ & _ & _ & _ & Pt & _).
pose proof(branch_iteration_frame s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as Keep.
pose proof(branch_iteration_link s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as L.
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
pose proof(below_transfer fs _ (memory t) _ _ _ Tail Rest Keep)as Old.
unfold cursor_link in L;destruct(slot <? 15).
-- destruct L as[T K];exists root;split;[exact T|].
apply(below_push _ _ _ prev End);[rewrite K;exact Link|exact Old].
-- destruct L as(q & Eq & T);rewrite Link in Eq;injection Eq as <-;exists prev;auto.
- destruct(decode_cursor_le s t hp fp sp root fs Config Run)as(next & PtrNext & LE).
destruct(decode_iteration_slice s t hp fp sp root fs M P O Top Md Ch Own Run)as(High & Cases).
pose proof(below_transfer fs _ (memory t) _ _ _ Ch Stack High)as Old.
split;[|intros a H;apply High;lia].
split;[exists next;split;[exact PtrNext|lia]|].
destruct Cases as[(_ & T)|(q & T & _ & Link & Room & _)].
+ exists root;auto.
+ exists q;split;[exact T|eapply below_push;[lia|exact Link|exact Old]].
Qed.

Theorem prefix_ceiling {F}(entry last:state 64 F)rank hi:
witness_ranked entry rank -> ceiling_state entry hi ->
witness_prefix entry last -> unchanged_above entry last hi.
Proof.
intros Ranked Start Trace.
assert(Inv:(exists n,witness_ranked last n) /\ ceiling_state last hi /\ unchanged_above entry last hi).
{ induction Trace as [|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exact Start|intros a H;reflexivity]].
- destruct IH as ([n [(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)]] & Safe & Mem).
+ change(eval s (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stop in Guard;injection Guard as <-;contradiction.
+ destruct(witness_body_progress (dec_clock s) t h fp sp root fs mode C Run) as (k & _ & Next).
destruct(body_ceiling (dec_clock s) t h fp sp root fs mode hi C Safe Run)as(End & Keep).
split;[exists k;exact Next|split;[exact End|]].
intros a Fit;rewrite(Keep a Fit);exact(Mem a Fit). }
exact(proj2(proj2 Inv)).
Qed.


Theorem witness_decoder_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n sp<=w2n a ->
return_cell s (function_body guestFn__decode_witness_node_body) a (memory s a).
Proof.
intros M P O Fit;apply declarations_cell.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold return_cell.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry) by constructor.
destruct(evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as Eq _;subst res;destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [Bad _];discriminate Bad.
- destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [_ Path].
assert(Safe:ceiling_state entry (w2n sp)).
{ split;[exists sp;exact(conj(proj2(proj2 P))(N.le_refl _))|].
exists(n2w 0);split;[unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]. }
pose proof(prefix_ceiling entry u _ _ Rank Safe Path a Fit)as Kept.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact Kept.
Qed.

Lemma mpt_wrapper_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n sp<=w2n a ->return_cell s (function_body guestFn__decode_witness_node_mpt) a (memory s a).
Proof.
intros M P O Fit v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply return_local_state in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact (witness_decoder_high entry hp fp sp a M P O Fit _ _ Run) end.
Qed.

Lemma witness_node_high {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(mpt_wrapper_high entry hp fp sp a M Ptr Ord Fit _ _ Run) as Kept end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End Qz1d15.

Module Qz1d16.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1d15 Qz3 Qz1 Qzac Qz358 Qz353 Qz4a Qz50 Qz156 Qz42 Qz18 Qz67 Qz40 Qz1c Qz887 Qz64 Qz90 Qz5 Qz4d Qz8f Qz63 Qz98 Qz62 Qzf5 Qz356 Qz65 Qzf0 Qz4f Qz34f Qz96 Qz359 Qz885 Qzb2 Qz9a Qza7 Qz9f Qz343 Qz60 Qz61.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition heap_root {F} (s:state 64 F) := has_word s go_key (n2w 0) /\
has_word s empty_mode(n2w 0) /\ exists c,has_word s(strlit "result")c /\ w2n c+32<=scratchStart.
Lemma exit_heap_root {F} (s t:state 64 F) hp fp sp root fs mode:
witness_configuration s hp fp sp root fs mode ->has_word s go_key(n2w 1) ->
evaluate(snd witness_loop,s)=(None,t) -> has_word t go_key(n2w 1) \/ heap_root t.
Proof.
intros C Go Run;pose proof C as (_ & _ & Ord & Top & Md & Ch & _ & Cases).
destruct Cases as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- left;rewrite(enter_resolution s Md) in Run;unfold has_word;rewrite(framed_sound go_key resolve_arm eq_refl s t None Run I);exact Go.
- destruct fs as [|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top) in Run.
destruct(assignment_state _ _ _ _ Run) as (w & [= <-] & ->);right.
unfold heap_root,has_word,empty_mode,go_key in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|destruct Ord as(_ & Bound & _);lia]]].
+ left;rewrite(enter_resume s root Md Top (proj1 Ch)) in Run;unfold has_word;rewrite(framed_sound go_key resume_nonempty eq_refl s t None Run I);exact Go.
- left;rewrite(enter_decode s Md) in Run;unfold has_word;rewrite(framed_sound go_key decode_arm eq_refl s t None Run I);exact Go.
Qed.
Theorem scan_root_high {F} rank (s t:state 64 F) hp a:
witness_ranked s rank ->heap_mark s hp ->has_word s go_key(n2w 1) ->
scratchStart<=w2n a ->evaluate(witness_scan,s)=(None,t) ->
exists child next,has_word t(strlit "result")child /\ a<>(child+n2w 24)%w /\
heap_mark t next /\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as [rank IH] using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Fit E.
destruct Ranked as [(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)].
- pose proof(same_local_word s _ _ _ Go Stop) as Eq;discriminate.
- assert(H:heap_mark s h) by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as <-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
change(eval s(fst witness_loop)) with(eval s(Cmp NotEqual (Var Local go_key)(panLang.Const(n2w 0)))) in E.
cbn [eval] in E;rewrite Go in E;cbn [word_cmp ValWord] in E.
destruct(clock s=?0) eqn:NoClock;[discriminate E|].
destruct(evaluate(snd witness_loop,dec_clock s)) as [[res|] u] eqn:B.
+ pose proof(witness_ordinary _ _ _ B) as Ok;destruct res;try contradiction;discriminate E.
+ destruct(body_heap_frame (dec_clock s) u hp fp sp root fs mode C B) as ([next [U Rise]] & _).
destruct(exit_heap_root (dec_clock s) u hp fp sp root fs mode C Go B) as [On|(Off & Md & child & Res & Room)].
* destruct(witness_body_progress (dec_clock s) u hp fp sp root fs mode C B) as (k & Lt & R).
destruct(IH k Lt u t next R U On Fit E) as (child & final & Result & Other & End & More).
exists child,final;repeat split;assumption || lia.
* change(evaluate(witness_scan,u)=(None,t)) in E;rewrite(stopped_witness u Off) in E;injection E as <-.
exists child,next;repeat split;[exact Res|intros Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by (assert(scratchStart<=dimword 64)by(vm_compute;discriminate);lia);lia|exact U|exact Rise].
Qed.
Theorem decoder_return_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
scratchStart<=w2n a ->
return_cache s (function_body guestFn__decode_witness_node_body) hp a.
Proof.
intros M P O Fit;apply declarations_cache.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold return_cache.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry) by constructor.
destruct(evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as Eq _;subst res;destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [Bad _];discriminate Bad.
- destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [_ Path].
assert(Go:has_word entry go_key(n2w 1)) by(unfold entry,go_key,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(scan_root_high _ entry u hp a Rank (proj1 P) Go Fit L) as (child & next & Res & Other & Ptr & Rise).
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Res in E;destruct(_<=?_) in E;[injection E as <- <-|discriminate].
exists child,next;repeat split;assumption || reflexivity.
Qed.
Lemma mpt_wrapper_bound {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
scratchStart<=w2n a ->return_cache s (function_body guestFn__decode_witness_node_mpt) hp a.
Proof.
intros M P O Fit v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(decoder_return_high entry hp fp sp a M P O Fit _ _ Run) as (child & next & Val & Other & Ptr & Rise) end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_ => destruct(returned_cached_local st _ (strlit "nd") child _ ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) as (-> & ->) end.
exists child,next;repeat split;assumption || reflexivity.
Qed.

Lemma witness_node_bound {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
scratchStart<=w2n a ->exists child next,v=ValWord child /\ a<>(child+n2w 24)%w /\ heap_mark t next /\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(mpt_wrapper_bound entry hp fp sp a M Ptr Ord Fit _ _ Run) as (child & next & Val & Other & Hp & Rise) end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_ => destruct(returned_cached_local st _ (strlit "nd") child _ ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Finish) as (-> & ->) end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
Lemma install_hash_high {F} (s t:state 64 F) hp fp sp root a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> scratchStart<=w2n a -> a<>(root+n2w 24)%w ->
evaluate(install_root_hash,s)=(None,t) -> memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & [= <-] & L & Run & Body & ->).
rewrite (proj1 M) in L.
destruct(alloc_array_call (n2w 32) pc ls rt (dec_clock s) z hp fp sp v (proj1 M) P O L Run)
as (-> & Room & Pt & Ot & Mem).
destruct(seq_done _ _ _ _ Body) as (mid & Copy & Store).
set(start:=set_var (strlit "h") (ValWord hp) (set_locals (locals s) z)) in *.
assert(H:has_word start (strlit "h") hp) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=guest_table) by exact(proj1(mapped_preserved _ _ _ _ Run M)).
change(w2n hp+32<=w2n(heap_next hp (n2w 32))) in Room.
destruct(copy_call_range start mid (Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32)) hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp (n2w 32)));lia) Copy) as (Loc & Preserve).
assert(R':has_word mid (strlit "nd") root) by (unfold has_word;rewrite Loc;exact R).
assert(H':has_word mid (strlit "h") hp) by (unfold has_word;rewrite Loc;exact H).
destruct(stored_word mid u _ (Var Local(strlit "h")) _ _ (increment_eval _ _ _ _ R') H' Store) as (_ & _ & Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by (right;destruct Ot as(_ & Bound & _);lia).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma cache_return_high {F} (s t:state 64 F) hp fp sp root a v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> scratchStart<=w2n a -> a<>(root+n2w 24)%w ->
evaluate(Seq cache_if (panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall (u z:state 64 F) w,evaluate(cache_if,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(falls_through_sound cache_if eq_refl _ _ _ R). }
destruct(seq_return_after _ _ _ _ _ Fall E) as (mid & Prefix & Ret).
apply return_local_state in Ret;subst t;change(memory mid a=memory s a).
unfold cache_if in Prefix;rewrite evaluate_eqn in Prefix;cbn [evaluate_body] in Prefix.
destruct(eval s _) as [[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(install_hash_high s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as <-;reflexivity.
Qed.

Theorem public_decoder_high {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M P O E Fit.
assert(HighAddr:scratchStart<=w2n a)by(destruct O as(_ & _ & B & C & _);lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:Qz90.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
exact(proj2(proj2(proj2(proj2 Post))) a Fit).
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
pose proof(witness_node_high node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit) as Keep.
destruct(witness_node_bound node_entry parsed hp fp sp nd a M1 P1 O1 R2 HighAddr) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Nd:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(cache_return_high start u2 h fp sp root a v (mapped_preserved _ _ _ _ R2 M1) Pt Ot Nd ltac:(lia) Other Cache) as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(High a Fit).
Qed.
End Qz1d16.

Module Qz1d17.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1c08 Qz11c1 Qzc0d Qzeff Qz10e4 Qz1d16 Qzc08 Qz4f5 Qz55 Qz1388 Qz18 Qz63 Qz1000 Qz150f Qz123d Qz1c6 Qzfbb Qz8e Qz5 Qz4a Qz3 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem storage_trie_high {F}(e t:state 64 F) hp fp sp ws item v:
mapped e ->arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
sourceBase<=w2n ws ->witness_storage_cache e hp ws item ->
evaluate(function_body guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
unchanged_above e t (w2n sp).
Proof.
intros M P O Ws Cache Run a High.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[function_body]in Run.
destruct(dec_peel _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(table_address item))e)in *.
destruct(returning_local_binding _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:memory_globals n1=memory_globals e)by(unfold n1,memory_globals;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=guest_table)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
subst t u;change(memory u1 a=memory e a).
rewrite (f_equal fst Du:memory u1=memory n1);rewrite(f_equal fst Mn1:memory n1=memory e);reflexivity.
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _ |-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as <-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(returning_local_binding _ _ _ _ _ n1 last v Tail1)as(b2 & ls2 & rt2 & nv & mid2 & last2 & En2 & G2 & Edge2 & Tail2 & Elast).
destruct(checked_scalar_call_argument n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2 & Eb2 & _ & _);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in *.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:arena_pointers e2 hp fp sp)by(unfold arena_pointers in *;rewrite Ge2;exact P).
assert(Cache2:witness_storage_cache e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(decoder_retains_witness_cache e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop & Pstop & Span & CacheM).
pose proof(mapped_preserved _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in * end.
assert(Cn2:code n2=guest_table)by exact(proj1 Mm2).
pose proof(fun Hf=>returning_sequence _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3 & Dc & Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & Eu3).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot & Eb3 & Eot & Hot);subst b3.
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok & _ & Eok & Hok).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov & _ & _ & Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(table_address item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
cbn[eval lookup_kvar]in Eot;rewrite Lt in Eot;injection Eot as <-.
set(e3:=set_locals ls3(dec_clock n2))in *.
assert(Me3:mapped e3)by exact Mm2.
destruct(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM)as(_ & _ & _ & _ & Ready).
assert(Bound:w2n heap_limit<=w2n a)by
(change(scratchStart<=w2n a);destruct O as(_ & _ & Fp & Sp & _);lia).
pose proof(reusable_set_high e3 z3 stop item ok ov v3
(fresh_instance_is_reusable e3 stop item Ready) Pstop (proj2 Span)
Me3 Hot Hok Hov Run3 a Bound)as Keep.
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(mapped_preserved _ e3 _ _ Run3 Me3)))Rt)as Dr end.
subst t u last u3.
change(memory last2 a=memory e a);rewrite(f_equal fst Dr:memory last2=memory(set_locals(locals n2)z3)).
change(memory z3 a=memory e a);rewrite Keep.
change(memory mid2 a=memory e a);rewrite(public_decoder_high e2 mid2 hp fp sp nv a Me2 P2 O G2 High).
exact(f_equal (fun m=>m a)(f_equal fst Mn1:memory n1=memory e)).
Qed.
End Qz1d17.

Module Qz1d18.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz67 Qz40 Qz2ef Qz4f Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz62a Qzef Qz4d Qzde Qzdf Qza1 Qz8f Qz3bc Qz414 Qz9d.
Import Parameters.

Import Qz62b Qz62c.
Definition outside_header (frame:heap_assertion)(base:word 64)(size:N):=
forall a,cells frame a ->w2n a < w2n base \/ w2n base+size<=w2n a.

Definition separated_header_tail {F} (header:mlstring) size names p:=
forall (s t:state 64 F) base hp ret frame,
code s=guest_table ->has_word s header base ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
outside_header frame base size ->holds frame(memory s) ->holds frame(memory t).

Lemma separated_tail_decl {F} header size names key e p:
key<>header ->@separated_header_tail F header size (key::names) p ->
@separated_header_tail F header size names (Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(returned_scalar_declaration _ _ _ _ _ _ Run) as(w & u & Tail & Mem);rewrite Mem.
apply(Next (set_var key(ValWord w)s) u base hp ret frame C
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars) Hp Floor Limit Tail Below Saved).
Qed.
Lemma separated_tail_alloc {F} header size names key args p:
key<>header ->@separated_header_tail F header size (key::names) p ->
@separated_header_tail F header size names (DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run) as (fresh & bytes & alloc & u & H & Fit & High & M & Ca & G & Arg & Tail & ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc) in *;set(entry:=set_var key(ValWord hp)v) in *.
change(holds frame(memory u)).
apply(Next entry u base (heap_next hp bytes) ret frame Ca
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(heap_next hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma separated_tail_store {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@separated_header_tail F header size names p ->
@separated_header_tail F header size names (Seq (Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(scalar_value _ _ _ Scalar Names) as (v & V).
assert(A:eval s (Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w)) by exact(increment_eval s header base off Ptr).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (Store(Op Add[Var Local header;Const off])e) eq_refl) Run)
as (u & Store & Tail).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite A,V in Store.
cbn [ValWord flatten mem_stores] in Store;unfold mem_store in Store.
destruct(classical_dec _) in Store;[injection Store as <-|discriminate Store].
set(u:=set_memory(combin.UPDATE (base+off)%w v (memory s))s) in *.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _ ) as [Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt heap_limit);lia].
Qed.
Lemma separated_tail_return {F} header size names e:@separated_header_tail F header size names (panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _ <-;exact Hold.
Qed.

Lemma separated_tail_clamp {F} header size names key g (constant:word 64) p:
key<>header ->@separated_header_tail F header size names p ->
@separated_header_tail F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
destruct(eval s g) as [[[w]| | ]|];try discriminate Run.
destruct(negb _) in Run.
- rewrite(evaluate_eqn(Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
destruct(is_valid_value _ _ _ _) in Run;[|discriminate].
assert(Scalars:scalar_bindings names(set_var key(ValWord constant)s)).
{ intros k In;apply(scalar_local_put names key s constant Names k);right;exact In. }
exact(Next (set_var key(ValWord constant)s)t base hp ret frame C
(header_local_put _ _ _ _ _ Diff Ptr) Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip) in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.

Lemma separated_header_constructor {F} header names bytes tail (s t:state 64 F) hp ret frame:
@separated_header_tail F header (w2n bytes) names tail ->
code s=guest_table ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp (w2n bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run)
as (base & size & mid & fin & H & Fits & Hi & Mem & Code & G & Args & Tail & ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size]) in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid) in *;set(entry:=set_var header(ValWord hp)v) in *.
change(holds frame(memory fin)).
apply(Frame entry fin hp (heap_next hp bytes) ret frame Code);try assumption.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(scalar_local_put names header v hp Names k);right;exact In.
- unfold entry,v;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
Lemma separated_table_fields {F}:
@separated_header_tail F (strlit "t") (w2n table_header_bytes)[strlit "key_len";strlit "cap"] fresh_table_fields.
Proof.
cbv [fresh_table_fields function_body guestFn_htab_new body].
repeat first[solve[apply separated_tail_return]|
apply separated_tail_clamp;[discriminate|]|
apply separated_tail_decl;[discriminate|]|
apply separated_tail_alloc;[discriminate|]|
apply separated_tail_store;[vm_compute;discriminate || reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem fresh_table_frames_outside {F} (s t:state 64 F) hp key_len cap ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->has_word s(strlit "key_len")key_len ->has_word s(strlit "cap")cap ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp (w2n table_header_bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(separated_header_constructor (strlit "t") [strlit "key_len";strlit "cap"] table_header_bytes fresh_table_fields s t hp ret frame
separated_table_fields C);try assumption.
intros k [<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End Qz1d18.

Module Qz1d19.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz515 Qz676 Qz5b2 Qz66f Qz672 Qz5b0 Qz8f Qz19d2.
Import list.
Import extra.
Local Opaque evaluate guest_table.
Definition first_written_insert(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "written");e;Const(n2w 1)].

Theorem first_written_effect {F}(s t:state 64 F) tab stop e:
mapped s ->has_word s(strlit "written")tab ->created_table s tab stop 20 24 ->
evaluate(first_written_insert e,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\heap_ptr_at t stop /\
owned_heap_table t stop tab 20 24 (separated_segments no_segments tab 24) /\
forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory t a=memory s a.
Proof.
intros M W (Hp & Al & Size & New) Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(Qzef.shaped_one val(eq_sym Shape))as(k & ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(T:has_word en(strlit "t")tab /\has_word en(strlit "key")k /\has_word en(strlit "value")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T & K & V).
destruct(first_owned_table_insert en u tab stop 20 24 no_segments k (n2w 1) rv New ltac:(intros b len H;contradiction) Hp (proj2 Size) M T K V Body)
as(Ptr & Ready & _).
destruct New as(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep).
assert(Ix:w2n(n2w 1:word 64)<=2*half)by(change(1<=2*half);lia).
assert(Pos:w2n(n2w 0:word 64)<2*half)by(change(0<2*half);lia).
pose proof(proj1(empty_table_set_ready en u tab _ 20 24 ks ns ord _ _ (Word(n2w 1)) rv M T V Empty Head Ix Pos Lay Body))as G.
split;[exact G|split;[reflexivity|split;[exact Ptr|split;[exact Ready|]]]].
intros addr Outside;apply(empty_setter_outside en u tab _ 20 24 ks ns ord _ _ (Word(n2w 1)) rv M T V Empty Head Ix Pos Lay Body).
unfold outside_table;lia.
Qed.
End Qz1d19.

Module Qz1d1a.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Theorem authorization_table_constructor {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence (w2n first-w2n fence) ->heap_ptr_at s hp ->sourceBase<=w2n hp ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 8) ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
rv=ValWord hp /\(exists stop,created_table t hp stop 20 24) /\ scan t /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own H Low K C Run.
pose proof(proj1(proj1 Gr))as(h & os & fs & warm & Ptr & A & Hi & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(returned_record_constructor s t hp 20 24 4 rv M H Low Hi A ltac:(vm_compute;reflexivity) K C Run)
as(Id & top & New).
pose proof New as(End & Al & Size & _).
pose proof(constructor_heap_prefix s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact Id|split;[now exists top|split;[|intros a [Before|After];[exact(Keep a Before)|]]]].
2:{ exact(fresh_table_frames_outside s t hp _ _ rv (word_points_to a (memory s a)) (proj1 M) H Hi K C Run (fun x Eq=>or_intror (eq_ind_r (fun y=>w2n hp+88<=w2n y) After Eq)) eq_refl). }
refine(registered_scan_message_field s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp top 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own H End Al ltac:(lia) _ D B _).
- intros key InK;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(run_keeps_key key _ Closed (_,s)(proj1 M) Checked _ _ Run).
- intros a Fit _;exact(Keep a Fit).
Qed.

Import list.
Import extra.
Definition authorization_table_args:list(exp 64):=[Const(n2w 20);Const(n2w 8)].

Local Opaque evaluate guest_table.
Lemma authorization_table_entry {F}(s:state 64 F)p ls rt:
code s=guest_table ->Qz81.entry_call s(strlit "htab_new")authorization_table_args p ls rt ->
p=function_body guestFn_htab_new /\has_word (set_locals ls(dec_clock s))(strlit "key_len")(n2w 20) /\
has_word (set_locals ls(dec_clock s))(strlit "cap")(n2w 8).
Proof.
intros C (vs & Args & Look & _).
cbn[authorization_table_args extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite C in Look. rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as P L R. subst p ls rt.
split;[reflexivity|split];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Theorem authorization_table_call {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan (set_locals ls(dec_clock s)) ->owns fence (w2n first-w2n fence) ->
Qz81.entry_call s(strlit "htab_new")authorization_table_args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists hp stop,heap_ptr_at s hp /\rv=ValWord hp /\created_table t hp stop 20 24 /\scan t /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own Enter Run.
destruct(authorization_table_entry s p ls rt (proj1 M) Enter)as(-> & K & C).
pose proof(proj1(proj1 Gr))as(hp & os & fs & warm & Ptr & _).
destruct(runtime_builder_write_counts _ bs tx msg fence first owns (proj1(proj1 Gr)))
as(h & row & d & ac & sc & H & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(reusable_table_contents_segments _ hp _ _ _ _ Rep Base Wide (table_address row)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
match type of Run with evaluate(_,?en)=_ =>
destruct(authorization_table_constructor en t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv
M Gr Own Ptr ltac:(lia)
K C Run)as(Id & (stop & New) & Scan & Keep) end.
exists hp,stop;exact(conj Ptr(conj Id(conj New(conj Scan Keep)))).
Qed.
End Qz1d1a.

Module Qz1d1b.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz1d1a Qz48f Qz491 Qze01.
Local Opaque evaluate guest_table.
Local Example constructor_safe:evm_safe_callee 4(strlit "htab_new")=true.
Proof. vm_compute;reflexivity. Qed.

Definition authorization_catalog_names {F}(s t:state 64 F):=
forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.

Theorem authorization_table_binding {F} root (start s t:state 64 F) key q raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
let binding:=DecCall key One(strlit "htab_new")authorization_table_args q in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->reached root start binding s ->
evaluate(binding,s)=(preparation_outcome raised ret,t) ->
exists hp stop next last,heap_ptr_at s hp /\has_word next key hp /\created_table next hp stop 20 24 /\scan next /\
reached root start q next /\evaluate(q,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\(forall k,k<>key ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan binding M Seed Own At Run.
destruct(finished_bind_to_frame raised root start s t key One _ _ q ret (proj1 M)
(evm_safe_callee_sound 4 _ constructor_safe) At Run)as(vs & p & ls & rt & val & mid & last & Args & Look & Call & E & Next & Tail & Frame).
assert(Tick:clock s<>0).
{ intro Z;unfold binding in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;destruct raised;discriminate. }
assert(Ent:Qz81.entry_call s(strlit "htab_new")authorization_table_args p ls rt)by(exists vs;auto).
set(en:=set_locals ls(dec_clock s)) in *.
assert(Same:forall (x y:state 64 F),mapped x ->memory y=memory x ->globals y=globals x ->
memaddrs y=memaddrs x ->be y=be x ->scan x ->scan y).
{ intros x y Mx Mem G D B;exact(registered_scan_same_data x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mx Mem G D B Own). }
destruct(authorization_table_call s mid bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt val
M (Same s en M eq_refl eq_refl eq_refl eq_refl Seed) Own Ent E)as(hp & stop & H & -> & New & Gr & Keep).
set(next:=set_var key(ValWord hp)(set_locals(locals s)mid))in *.
exists hp,stop,next,last;split;[exact H|split].
- unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split;[exact New|split;[exact(Same mid next (mapped_preserved _ en _ _ E M) eq_refl eq_refl eq_refl eq_refl Gr)|]].
split;[exact Next|split;[exact Tail|split;[exact Frame|split]]].
+ destruct(authorization_table_entry s p ls rt (proj1 M) Ent)as(-> & _).
intros k I;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys k I)as Q.
apply Bool.andb_true_iff in Q as[A B];exact(run_keeps_key k _ A (_,en)(proj1 M) B _ _ E).
+ split;[|exact Keep].
intros k Ne;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz1d1b.

Module Qz1d1c.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz515 Qz676 Qz5b2 Qz66f Qz672 Qz5b0 Qz8f Qz19d2.
Import list.
Import extra.
Import Qz1d19 Qz1d1b Qz662 Qz5ad Qzcd5 Qz1840 Qzd6f Qz1393 Qz16 Qz17b.
Local Opaque evaluate guest_table.
Definition prefix_base:word 64:=n2w 88.
Definition auth_table_state {F}(s:state 64 F) tab:=table_state s prefix_base tab 20 24.
Lemma owned_auth_state {F}(s:state 64 F) tab stop:
heap_ptr_at s stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->sourceBase<=w2n tab ->
owned_heap_table s stop tab 20 24(separated_segments no_segments tab 24) ->auth_table_state s tab.
Proof.
intros Hp Al Hi Base (ks & ns & ord & half & pos & next & _ & Ready & Range & Count & Min & Ak & An & Ao & End).
apply(owned_to_state s stop prefix_base tab 20 24);try assumption.
exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End)))))))].
intros b len(-> & ->);pose proof Ready as(((Ranges & KeyStart & KeyEnd & _) & _) & _).
destruct Ranges as(NodeStart & NodeEnd & OrderEnd).
unfold table_outside_segment,segment_apart;change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia.
Qed.
Theorem authorization_table_insert {F}(s t:state 64 F) tab ptr e:
mapped s ->has_word s(strlit "written")tab ->eval s e=Some(ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
auth_table_state s tab ->evaluate(first_written_insert e,s)=(None,t) ->
auth_table_state t tab /\ authorization_catalog_names s t /\ locals t=locals s /\
(exists hp top,heap_ptr_at s hp /\heap_ptr_at t top /\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/ w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M W Key Lower Upper State Run.
assert(Fit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
assert(Cover:forall a,query_words ptr 20 a ->contained_word prefix_base(w2n tab-w2n prefix_base)a).
{ intros a(j & J & ->);unfold contained_word;rewrite (query_cell_address ptr 20 j Fit J);change(w2n prefix_base)with 88;
change sourceBase with 2701131776 in Lower;pose proof(N.div_mod (w2n ptr+j) 8 ltac:(discriminate));
pose proof(N.mod_lt (w2n ptr+j) 8 ltac:(discriminate));lia. }
destruct(table_insert_step s t (strlit "written")e prefix_base tab ptr 20 24 3 M Run W Key ltac:(lia)
(access_key_width _ (or_introl eq_refl)) eq_refl ltac:(lia) (N.le_refl 88) ltac:(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Lower;lia)
Fit Cover State)as(St & Low & Grow & Loc & Dom & Byte & Code & Names).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W,Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as P L R;subst p ls rt.
match type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(T:has_word en(strlit "t")tab /\has_word en(strlit "key")ptr /\has_word en(strlit "value")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T & K & V).
split;[exact St|split].
- intros k InK;destruct InK as[<-|[<-|[<-|[<-|[]]]]];try(apply Names;unfold decoder_catalog_globals;cbn[List.In];tauto).
apply(set_frames_withdrawal_globals en u rv (proj1 M) Body);unfold withdrawal_globals;cbn[List.map List.In];tauto.
- split;[exact Loc|split;[exact Grow|]].
intros a [Below|High].
+ destruct(N.le_gt_cases 88(w2n a))as[InRange|Out].
* apply Low;unfold contained_word;change(w2n prefix_base)with 88;lia.
* assert(Bad:~memaddrs en a).
{ change(~memaddrs s a);rewrite(proj2 M);intros Inside;pose proof(proj1(ordinary_cell a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia. }
exact(guest_unmapped_cell en u _ _ a (proj1 M) Bad (checked_fun_lookup _ _ _ _ Fn) Body).
+ destruct State as(hp & ar & H & Al & Lim & Ct & Sep).
destruct Ct as(Min & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Range & Count)]).
* apply(empty_setter_outside en u tab (n2w 1) 20 24 (array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (array_capacity ar) (Word(n2w 1)) rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia) ltac:(change(0<2*array_half ar);lia) Lay Body);unfold outside_table;lia.
* pose proof Ready as(((Ranges & _) & _) & _);destruct Ranges as(Lo & Mid & Hi).
exact(public_set_high_cell en u tab hp _ _ _ pos 20 24 _ next (Word(n2w 1)) ptr rv Ready (proj1 Range)(proj2 Range)
ltac:(lia) ltac:(change(2<=2*array_half ar);lia) H ltac:(lia) Lim M T V K (access_key_width _ (or_introl eq_refl))Body a High).
Qed.
End Qz1d1c.

Module Qz1d1d.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz19d2 Qz1d1c Qz6a4 Qzc08 Qzc09 Qzd5b Qzc06 Qz670 Qz5ad Qz159 Qz4f Qz4a.
Open Scope N_scope.
Definition auth_row tab a:=Build_table_instance tab 20 3 a.
Definition authorization_tables {F}(s:state 64 F) written second:=
exists hp a b,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
instance_group s hp (below_owns prefix_base written) [auth_row written a;auth_row second b].

Theorem authorization_tables_initial {F}(s:state 64 F)written second stop:
sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in s prefix_base written 20 24 second ->created_table s second stop 20 24 ->
authorization_tables s written second.
Proof.
intros Base Order (hp & a & H & Al & Max & First & Apart & End) New.
pose proof(created_state s prefix_base second stop 20 24 New ltac:(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia))
as(hp2 & b & H2 & _ & _ & Second & _).
unfold heap_ptr_at in H,H2;rewrite H in H2;injection H2 as <-.
set(x:=auth_row written a);set(y:=auth_row second b);exists hp,a,b;split;[exact H|split;[exact Al|split;[exact Max|]]].
change(instance_group s hp (below_owns prefix_base written)[x;y]).
assert(Wid:table_key_width 20)by exact(access_key_width _ (or_introl eq_refl)).
assert(Wide:8<=24)by lia.
assert(B2:sourceBase<=w2n second)by lia.
assert(X:instance_ready s hp x)by exact(conj Base(conj Wid(conj Wide First))).
assert(Y:instance_ready s hp y)by exact(conj B2(conj Wid(conj Wide Second))).
assert(Ax:apart_from(below_owns prefix_base written)x).
{ apply(proj2(apart_as_segments _ _));intros d k (-> & ->);exact Apart. }
assert(Lo:w2n prefix_base<=w2n written)by(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia).
assert(Ay:apart_from(below_owns prefix_base written)y).
{ intros d k c len (-> & ->) Seg;left;pose proof(proj1(instance_span s hp y c len Y Seg))as Low;change(w2n second<=w2n c)in Low;lia. }
assert(XY:apart_from(instance_segments x)y).
{ intros d k c len Sd Sc;left;pose proof(End d k Sd);pose proof(proj1(instance_span s hp y c len Y Sc))as Low;change(w2n second<=w2n c)in Low;lia. }
split.
- intros z [<-|[<-|[]]];auto.
- intros z v [<-|[<-|[]]][<-|[<-|[]]] Ne;try contradiction;auto using apart_instances.
Qed.

Theorem authorization_tables_frame {F}(s t:state 64 F)written second hp top:
authorization_tables s written second ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n written<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n written<=w2n second ->authorization_tables t written second.
Proof.
intros(h & a & b & H & A & Cap & Gr) Hp Top Al Sz Dom Byte Mem Order.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists top,a,b;split;[exact Top|split;[exact Al|split;[lia|]]].
apply(group_data_frame s t hp top _ _ Gr (proj1 Sz) Dom Byte).
intros row d k cell Row Seg (Lo & Hi);pose proof(proj1(proj1 Gr row Row))as Ready.
destruct(instance_span s hp row d k Ready Seg)as(Low & End).
apply Mem;[|lia];destruct Row as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia.
Qed.

Lemma authorization_tables_floor {F}(s:state 64 F)written second hp:
authorization_tables s written second ->heap_ptr_at s hp ->w2n written+88<=w2n hp.
Proof.
intros(h & a & b & H & A & Cap & Gr) Hp;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exact(proj2(instance_span s hp (auth_row written a) written 88
(proj1(proj1 Gr _ (or_introl eq_refl)))(or_introl(conj eq_refl eq_refl)))).
Qed.
End Qz1d1d.

Module Qz1d1e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzfbb Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefe Qz64c Qze97 Qz16fc Qz55 Qz54 Qz123d Qz5 Qz81 Qze98 Qze96 Qze1.
Import lemmas.
Import Qz17cc Qzf0d Qzd60 Qzc0c Qz184 Qz6a5 Qz8c5 Qzd65 Qz1542 Qze05 Qz48e Qz48f Qz1218.

Import Qz1be0 Qz2db Qz2f2 Qz332 Qz31b Qz319 Qz31e Qz1646 Qz5be Qz7c1 Qz3ab Qz197 Qz318 Qz44a Qz454 Qz1483 Qz1010 Qz2ac Qze3 Qz81.

Definition witness_optional:=function_body guestFn_ws_get_account_optional.
Example witness_frontier_checks:
check_marks [] witness_optional=true /\ writes_other_heap witness_optional=true /\
excludes_site mem_init_mark after_memory_init witness_optional=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem witness_heap_frontier {F}(s t:state 64 F) hp out:
code s=guest_table ->base_addr s=n2w sourceBase ->heap_ptr_at s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(witness_optional,s)=(out,t) ->heap_resumes out ->
exists top,heap_ptr_at t top /\ aligned 3 top /\ w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C Base H Low A Cap Run Resume.
destruct witness_frontier_checks as(Marks & Pure & No).
assert(Init:heap_in_range s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:releases_in_range_from witness_optional s 0).
{ apply(all_release_values_valid witness_optional s C Marks);intros lower Old key sh tail st Visit Bound.
exact(reached_heap_observer witness_optional s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(heap_run_post witness_optional s 0 C Base Rel (witness_optional,s) (reached_root _ _)Pure _ t Run Resume (N.le_0_l _)Init)
as(top & Top & _ & _ & Al).
assert(Floor:allocated_through (w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(resuming_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h & Ptr & Size).
rewrite Top in Ptr;injection Ptr as <-;exists top;auto.
Qed.
End Qz1d1e.

Module Qz1d1f.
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
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b8 Qz16b9 Qz16b6 Qz167d Qz16b5 Qz156a Qzc08 Qz670 Qz1321 Qze99 Qzefe Qzebc Qzeed Qz11ab Qz1386 Qze97 Qz1ba Qzd52 Qz18 Qzf79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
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
Import Qz101f Qz16f6 Qz16b4 Qz4f5 Qze68 Qzea0 Qz479 Qz473 Qz18 Qz17a Qz1ba Qzd52 Qzddd Qz100c Qze1 ProtectedGlobal Qz1386.
Import Qz1388 Qz150a Qz16f4 Qz16f5.
Import Qz167d Qz16b5 Qz16b6 Qze3.
Import Qz16f8.
Import Qz1bfb Qz1bfc Qz16f7 Qzfd7 Qze8f Qz60c Qz49 Qz4c3 Qz4c2 Qz9a Qz4f Qz1262 Qz478 Qz477 Qz8f Qze89.
Import combin.
Local Opaque guest_table guestAst evaluate.
(* A memory frame relative to a snapshot m0 on the protected words Fp, with the heap pointer kept in [h0, heap_limit]. *)
Definition mq {F}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(x:state 64 F):Prop:=
(forall a,Fp a->memory x a=m0 a) /\exists h,heap_ptr_at x h /\aligned 3 h /\w2n h0<=w2n h<=w2n heap_limit.
(* Leaves without children whose effect on the frame is checked here (stores need placement). *)
Definition mq_leaf(p:prog 64):bool:=match p with
|Assign Global k _=>negb(bool_decide(k=strlit "heap_ptr"))
|panLang.Store _ _=>true|StoreByte _ _=>true|panLang.Return _=>true|Raise _ _=>true|_=>false end.








(* Catch handlers that never finish normally: an mpt_fail call, or a statement call followed by a re-raise. *)




Lemma standalone_no_return {F}(x z:state 64 F) g a v:evaluate(panLang.Call(Some(None,None))g a,x)<>(Some(panSem.Return v),z).
Proof. intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E. Qed.




Section MF.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.


(* Placement of the stores reached in this activation. *)
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.


Theorem mq_alloc site args:preserves_invocation root start Q site(strlit "alloc")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct create_facts as(Qa & _ & Dal).
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- pose proof En as(vs & Args & Lk & _).
unfold lookup_code in Lk;rewrite(proj1 M),Dal in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection Lk as <- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct y as[[w]| |];cbn in Sh;try discriminate Sh.
set(e:=set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "n",One)],[ValWord w]))(dec_clock s))in Run.
assert(Hn:has_word e(strlit "n")w)by(unfold e,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return e t w v(proj1 M)Hn Run)as(hp & Hp & Room & Upper & _ & Mt & Gt).
destruct Live as(K & h & H & A & B).
assert(Ee:FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by reflexivity.
rewrite Ee in Hp;change(heap_ptr_at s hp)in Hp;pose proof(heap_fold s h hp H Hp)as ->.
split;[intros a Fa;rewrite Mt;exact(K a Fa)|exists(heap_next h w);split;[|split;[unfold heap_next;apply aligned_align|pose proof(Room(proj2 B));split;[lia|exact Upper]]]].
unfold heap_ptr_at;rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)].
- subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ args _ ls rt(proj1 M)En Qa)_ _ Run exn eq_refl).
Qed.
Theorem mq_trap site args:preserves_invocation root start Q site(strlit "trap_with")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(ep_entry_body s _ args p ls rt(proj1 M)En)as Eb.
assert(Bd:ep_bodyof(strlit "trap_with")=function_body guestFn_trap_with)by(vm_compute;reflexivity).
rewrite Bd in Eb;subst p.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- exfalso;exact(trap_excludes_return _ _ _ Run).
- subst tag;exfalso;exact(trap_excludes_evm(set_locals ls(dec_clock s))t exn(proj1 M)Run).
Qed.
Hypothesis RelP:forall site a x p ls rt,reached root start site x ->calls_here site(strlit "heap_release")a ->Q x ->
Qz81.entry_call x(strlit "heap_release")a p ls rt ->
forall w,has_word(set_locals ls(dec_clock x))(strlit "m")w ->aligned 3 w /\w2n h0<=w2n w<=w2n heap_limit.


(* A handled call whose handler cannot finish normally behaves like a plain call. *)




(* Closure over a call family: every function whose body passes checked2 with mq_leaf, given the boundary functions. *)




(* One stage: a function whose body passes the check with aborting handled calls into the family. *)


End MF.
End Qz1d1f.

Module Qz1d20.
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
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b8 Qz16b9 Qz16b6 Qz167d Qz16b5 Qz156a Qzc08 Qz670 Qz1321 Qze99 Qzefe Qzebc Qzeed Qz11ab Qz1386 Qze97 Qz1ba Qzd52 Qz18 Qzf79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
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
Import Qz101f Qz16f6 Qz16b4 Qz4f5 Qze68 Qzea0 Qz479 Qz473 Qz18 Qz17a Qz1ba Qzd52 Qzddd Qz100c Qze1 ProtectedGlobal Qz1386.
Import Qz1388 Qz150a Qz16f4 Qz16f5.
Import Qz167d Qz16b5 Qz16b6 Qze3.
Import Qz16f8.
Import Qz1bfb Qz1bfc Qz16f7 Qzfd7 Qze8f Qz60c Qz49 Qz4c3 Qz4c2 Qz9a Qz4f Qz1262 Qz478 Qz477 Qz8f Qze89.
Import Qz1d1f Qz150f Qz1c6 Qzfbb.
Import combin.
Local Opaque guest_table guestAst evaluate.
Definition leaf_shape:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")])
(DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")[panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]);Var Local(strlit "h")]
(Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "r"))))))).
Definition wsB0:=gallow["alloc";"trap_with"].
Example leaf_facts:ep_bodyof(strlit "ws_account_leaf")=leaf_shape /\ep_bodyof(strlit "heap_mark")=panLang.Return(Var Global(strlit "heap_ptr")) /\
ep_bodyof(strlit "heap_release")=function_body guestFn_heap_release /\
FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One)) /\
evm_quiet_fn(strlit "ws_account_leaf")=true /\
writes_or_reads(effect_function2 mq_leaf wsB0 6)(strlit "keccak256")=true /\writes_or_reads(effect_function2 mq_leaf wsB0 6)(strlit "trie_lookup")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof effect_function2.
(* heap_release(mark) with an in-range mark keeps the frame. *)


Lemma mark_run {F}(x z:state 64 F) b ls rt v:code x=guest_table ->Qz81.entry_call x(strlit "heap_mark")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "heap_ptr")=Some v /\memory_globals z=memory_globals x.
Proof.
intros C En Run;destruct leaf_facts as(_ & Bm & _).
pose proof(ep_entry_body x _ _ b ls rt C En)as Eb;rewrite Bm in Eb;subst b.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval lookup_kvar]in Run.
destruct(FLOOKUP(globals _)_)as[g|]eqn:G in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as -> <-|discriminate Run].
split;[exact G|reflexivity].
Qed.
Section Leaf.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Lemma W0 site f args:wsB0 f=true ->calls_here site f args ->preserves_invocation root start Q site f args.
Proof.
intros Bf Hc;unfold wsB0,gallow in Bf;simpl in Bf.
repeat(apply orb_true_iff in Bf as[Bf|Bf];[apply bool_decide_spec in Bf;subst f|]);try discriminate Bf.
- exact(mq_alloc Fp m0 h0 root start Ms site args).
- exact(mq_trap Fp m0 h0 root start Ms site args).
Qed.
(* ws_account_leaf restores the heap to its own mark, which the frame keeps in [h0, heap_limit]. *)


End Leaf.
End Qz1d20.

Module Qz1d21.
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
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b8 Qz16b9 Qz16b6 Qz167d Qz16b5 Qz156a Qzc08 Qz670 Qz1321 Qze99 Qzefe Qzebc Qzeed Qz11ab Qz1386 Qze97 Qz1ba Qzd52 Qz18 Qzf79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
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
Import Qz101f Qz16f6 Qz16b4 Qz4f5 Qze68 Qzea0 Qz479 Qz473 Qz18 Qz17a Qz1ba Qzd52 Qzddd Qz100c Qze1 ProtectedGlobal Qz1386.
Import Qz1388 Qz150a Qz16f4 Qz16f5.
Import Qz167d Qz16b5 Qz16b6 Qze3.
Import Qz16f8.
Import Qz1bfb Qz1bfc Qz16f7 Qzfd7 Qze8f Qz60c Qz49 Qz4c3 Qz4c2 Qz9a Qz4f Qz478 Qz477 Qz8f Qze89.
Import Qz1d1f Qz16 Qz150f Qz1c6 Qz1262 Qz11ab Qz1522.
Local Opaque guest_table guestAst evaluate.
(* Every witness-footprint cell lies below the heap pointer. *)
Lemma wit_below {F}(s:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->heap_ptr_at s hp ->
wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n hp.
Proof.
intros Before After Live H Fp.
pose proof Live as(rn & prior & L & N & Cap & D & Tg & R & O & E & Cv).
pose proof R as(hq & old & fresh & warm & Lay).
pose proof Lay as(Hq & Al & Lim & BsTx & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq H Hq)as Eq;subst hq.
destruct Fp as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]];[unfold contained_word in C;lia..|].
unfold contained_word in C.
destruct Lr as[(hp' & o' & f' & w' & L' & Lay' & Ie & I)|[(hp' & off & H' & Io & Gc & Tr)|(hp' & outer & rws & Dir & Ir)]].
- pose proof Lay' as(H'' & _);pose proof(heap_fold s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' & _).
destruct(proj1(proj1 Gr' r I))as(Bq & Wq & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Sg)as(_ & _ & B3);lia.
- pose proof(heap_fold s hp hp' H H')as Eq;subst hp'.
pose proof(row_segments_below s hp r b len Tr Sg);lia.
- pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO & _ & Rows & _).
destruct Ir as[->|I];[pose proof(row_segments_below s hp outer b len TrO Sg);lia|].
pose proof(row_segments_below s hp r b len(proj1(Rows r I))Sg);lia.
Qed.
(* A successful word store into ordinary memory at or above dst leaves every word below dst untouched. *)
Lemma stores_above ws:forall(dst:word 64) m m' y,mem_stores dst ws ordinaryDomain m=Some m' ->w2n y+8<=w2n dst ->misses_words y dst ws.
Proof.
induction ws as[|w ws IH];intros dst m m' y E Ab;cbn[mem_stores misses_words]in *;[exact Logic.I|].
unfold mem_store in E;destruct(classical_dec _)as[Dd|];[|discriminate E].
destruct(ordinary_cell dst Dd)as(Lo & Hi);change heapEnd with 33806089704 in Hi.
split;[intro Eq;subst y;lia|].
apply(IH _ _ _ y E).
assert(W:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64).
rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
rewrite W;lia.
Qed.
Lemma store_above_frame {F}(x z:state 64 F) de dv:evaluate(panLang.Store de dv,x)=(None,z) ->memaddrs x=ordinaryDomain ->
locals z=locals x /\globals z=globals x /\memaddrs z=memaddrs x /\be z=be x /\
forall y,(forall dst,eval x de=Some(ValWord dst) ->w2n y+8<=w2n dst) ->memory z y=memory x y.
Proof.
intros E Dm;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x de)as[vv|]eqn:De;[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl as[dst].
destruct(eval x dv)as[v|]eqn:Dv;[|discriminate E].
destruct(mem_stores _ _ _ _)as[m|]eqn:Ms;[|discriminate E];injection E as <-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
intros y Ab;cbn[set_memory memory].
rewrite Dm in Ms;exact(misses_words_sound y dst _ _ _ _(stores_above _ dst _ _ y Ms(Ab dst eq_refl))Ms).
Qed.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.


(* acct_new keeps rollback_live outright: its four stores land in the block it has just allocated above the footprint. *)
End Qz1d21.

Module Qz1d22.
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
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b8 Qz16b9 Qz16b6 Qz167d Qz16b5 Qz156a Qzc08 Qz670 Qz1321 Qze99 Qzefe Qzebc Qzeed Qz11ab Qz1386 Qze97 Qz1ba Qzd52 Qz18 Qzf79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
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
Import Qz101f Qz16f6 Qz16b4 Qz4f5 Qze68 Qzea0 Qz479 Qz473 Qz18 Qz17a Qz1ba Qzd52 Qzddd Qz100c Qze1 ProtectedGlobal Qz1386.
Import Qz1388 Qz150a Qz16f4 Qz16f5.
Import Qz167d Qz16b5 Qz16b6 Qze3.
Import Qz16f8.
Import Qz1bfb Qz1bfc Qz16f7 Qzfd7 Qze8f Qz60c Qz49 Qz4c3 Qz4c2 Qz9a Qz4f Qz1262 Qz478 Qz477 Qz8f Qze89.
Import Qz1d1f Qz1d20.
Local Opaque guest_table guestAst evaluate.












Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof effect_function2.
Section Ws.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Placement inside the witness account read entered at e (heap pointer hp): stores and byte stores miss the witness footprint of e. *)




End Ws.
Section Upgrade.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* get_account's caller conditions with the witness account read reduced to its placement facts. *)






(* get_account with the witness account read verified: remaining conditions are the htab_set row facts and store placements. *)


End Upgrade.
End Qz1d22.

Module Qz1d23.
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
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz16b8 Qz16b9 Qz16b6 Qz167d Qz16b5 Qz156a Qzc08 Qz670 Qz1321 Qze99 Qzefe Qzebc Qzeed Qz11ab Qz1386 Qze97 Qz1ba Qzd52 Qz18 Qzf79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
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
Import Qz101f Qz16f6 Qz16b4 Qz4f5 Qze68 Qzea0 Qz479 Qz473 Qz18 Qz17a Qz1ba Qzd52 Qzddd Qz100c Qze1 ProtectedGlobal Qz1386.
Import Qz1388 Qz150a Qz16f4 Qz16f5.
Import Qz167d Qz16b5 Qz16b6 Qze3.
Import Qz16f8.
Import Qz1bfb Qz1bfc Qz16f7 Qzfd7 Qze8f Qz60c Qz49 Qz4c3 Qz4c2 Qz9a Qz4f Qz1262 Qz478 Qz477 Qz8f Qze89.
Import Qz1d1f Qz150f Qz1c6 Qzfbb.
Import combin.
Import Qz1d20 Qz1d21 Qz697 Qz416 Qz414 Qz9d Qz123d Qz1720.
Local Opaque guest_table guestAst evaluate.
Definition nib_args:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global(strlit "mpt_nib_scratch")].
Definition walk_call:prog 64:=TailCall(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)].
Example lookup_facts:ep_bodyof(strlit "trie_lookup")=Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")nib_args)walk_call /\
FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One)) /\
arithmetic_reader 8(strlit "trie_walk")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
(* trie_lookup only writes the 64 nibble bytes at mpt_nib_scratch. *)
Lemma trie_lookup_frame {F}(s t:state 64 F) ret dst:code s=guest_table ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst) ->
w2n dst+64<=w2n heap_limit ->
evaluate(Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")nib_args)walk_call,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n dst+64<=w2n a ->memory t a=memory s a.
Proof.
intros C G Lim Run;destruct lookup_facts as(_ & Dk & Rw).
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Fill & Walk).
destruct(call_none _ _ _ _ Fill)as(body & ls & rt & value & mid & Enter & Body & ->).
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nib_args body ls rt _ _ _ 2%nat(strlit "out")(Var Global(strlit "mpt_nib_scratch"))C Enter Dk eq_refl eq_refl)
as(d & -> & Addr & Dst).
cbn[eval]in Addr;rewrite G in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nib_args _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))C Enter Dk eq_refl eq_refl)
as(nn & _ & [= <-] & Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(nibble_output_range _ mid dst(n2w 32)value Dst Len ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)
as(Globals & Outside).
assert(Cu:code(set_locals(locals s)mid)=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Body)as Cm;cbn[set_locals code]in Cm|-*;exact(eq_trans Cm C). }
unfold walk_call in Walk;rewrite evaluate_eqn in Walk;cbn[evaluate_body]in Walk.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Walk;[|discriminate Walk].
destruct(lookup_code _ _ _)as[[b[ls2 rt2]]|]eqn:Lk in Walk;[|discriminate Walk].
destruct(clock _=?0)eqn:Tick in Walk;[discriminate Walk|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Walk.
assert(En2:Qz81.entry_call(set_locals(locals s)mid)(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)]b ls2 rt2)
by(exists vs;auto).
destruct(evaluate(b,set_locals ls2(dec_clock(set_locals(locals s)mid))))as[[r|]z]eqn:E in Walk;[destruct r|];try discriminate Walk.
destruct(negb _)in Walk;[discriminate Walk|].
injection Walk as _ <-.
destruct(reader_entry _ z _ _ b ls2 rt2 _ Cu Rw En2 E)as(Mz & Gz & _).
cbn[empty_locals set_locals memory globals]in Mz,Gz|-*.
split;[rewrite Gz;exact Globals|].
intros a Ab;rewrite Mz;apply Outside;right;change(w2n dst+64<=w2n a);lia.
Qed.
Local Transparent ep_bodyof.


Local Opaque ep_bodyof.


(* ws_account_leaf keeps any protected words lying in [bs, h) where h is its entry heap pointer: the sponge state and padding
   sit below bs, the digest goes to its fresh block at h, the nibbles below bs, and it releases back to h. *)


Import Qz1d22 Qzbcc Qzbce Qzd03 Qz63 Qz126b Qz55.






Local Transparent ep_bodyof.


Local Opaque ep_bodyof.
Section WsDirect.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Facts at the entry of the witness account read: the static sponge and nibble buffers end below bs, the arenas are ordered,
   and the witness footprint lies at or above bs. *)




End WsDirect.
End Qz1d23.

Module Qz1d24.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1c28 Qz1c11 Qz1d14 Qz3 Qz1899 Qz138b Qz1d23 Qz11ff Qzd13 Qz18 Qz1024 Qze1 Qz31e Qz81 Qz12c5 Qze3 Qz5 Qz1010 Qz1e Qz8e Qz63 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.

Lemma world_trie_frame input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys world_body s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
forall site x,lreach world_body s site x ->
Qz81.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
unchanged_above x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _ L))as Site.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(initialized_system_nibble_order input ctxt s0 k sys site x D Sys Site)as(bs' & nib & B & N & Bound).
destruct(sys_key_address input ctxt s0 k sys D Sys)as(base & Bg & All).
rewrite G in Bg;injection Bg as <-.
destruct(All _ _ Site)as(Bx & _);rewrite B in Bx;injection Bx as <-.
assert(Fn:FLOOKUP guest_table(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(function_body guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(trie_lookup_frame (set_locals ls(dec_clock x))t v nib C N ltac:(lia) Run)as(_ & Keep).
intros a A;change scratchStart with (w2n heap_limit)in A;exact(Keep a ltac:(lia)).
Qed.


Definition world_pending {F}(x:state 64 F) (floor:N):=
(forall site y args,lreach world_body x site y ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas y) /\
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
Qz81.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Definition world_sites {F}(h:state 64 F)(rec:word 64):=
forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->
world_pending x (w2n rec).

Theorem initialized_read_frames input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
world_sites h rec ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run (Ms & _) Bank.
destruct(proj1(proj2(proj1 Bank)))as(base & cap & top & _ & _ & Ptr & Bound & _).
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Ms) En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(world_read_at (set_locals ls(dec_clock s))top (w2n rec) Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena & Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call (or_introl Root) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_introl Trie)) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_intror Hash)) Entry Body).
- intros a A;exact(world_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _ (executing_stack_floor s ev rec(proj1 Bank))A)).
Qed.
End Qz1d24.

Module Qz1d25.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz459 Qz1d14 Qz1d24 Qz3 Qz318 Qz1383 Qz18 Qz5d5 Qz5f7 Qz454 Qz31e Qz81 Qz8b8 Qz12c5 Qze3 Qz5 Qz1010 Qz1e Qz8e.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.



Definition rlp_site:=is_call_to(strlit "rlp_decode_fully").
Example rlp_excluded:
forallb(excluded_entry rlp_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry rlp_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition world_writers {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
Qz81.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.


Theorem world_sites_from_writers {F}(start h:state 64 F)rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(function_body guestFn_op_sload,h))) ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
(forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
world_writers x(w2n rec)) ->
world_sites h rec.
Proof.
intros M Base H Time U P Writers x z v sp At Ptr Low Run.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
split;[|exact(Writers x z v sp At Ptr Low Run ltac:(lia))].
intros site y args L Here.
pose proof(lreach_reached _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(reached_return_time _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:rlp_site site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(paired_source_arena rlp_site start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz1d25.

Module Qz1d26.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d25 Qz1d14 Qz3 Qz1bdc Qz17b Qz1020 Qz101d Qz1bc7 Qze1 Qz31e Qz81 Qze3 Qz5 Qz1010 Qz12a6 Qz1e Qz8e Qz17a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Local Opaque guestAst.



Theorem world_hash_high input ctxt s0 k en p s args b ls rt t v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start world_body en ->
lreach world_body en p s ->calls_here p(strlit "keccak256")args ->
Qz81.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
unchanged_above s t scratchStart.
Proof.
intros D start Origin Lex Here Enter Run addr High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=guest_table)by exact(path_code _ _ C0 _ _ Origin).
pose proof(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))as At.
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
pose proof Enter as(vs & Av & _).
destruct(Qz1bc7.entry3 s _ _ _ _ _ args vs b ls rt Cs k_decls Av Enter)as(src & nw & out & -> & -> & _).
assert(W:table_writes_separate (function_body guestFn_keccak256)(set_locals ls(dec_clock s))addr).
{ refine(initialized_hash_writes input ctxt s0 k p s args _ ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- exact(kc_const_len world_body en s p args 32 eq_refl ltac:(vm_compute;reflexivity) Lex Here _ nw Av eq_refl).
- refine(ptracker_site(strlit "keccak256")2 world_body en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(initialized_allocation_room input ctxt s0 k y sh xs tl u D
(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Alloc)))as(hp & Ptr & Lo & Hi & Al).
exists hp;auto. }
exact(run_memory_cell _ (set_locals ls(dec_clock s)) addr Cs W
(function_body guestFn_keccak256,set_locals ls(dec_clock s))(reached_root _ _)ltac:(vm_compute;reflexivity) _ t Run).
Qed.

Definition world_state_reads {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie") ->
Qz81.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Theorem world_read_writers input ctxt s0 k x floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start world_body x ->scratchStart<=floor ->
world_state_reads x floor ->world_writers x floor.
Proof.
intros D start At Low Reads site y f args b ls rt z v L Here [R|[T| ->]] En Run.
- exact(Reads site y f args b ls rt z v L Here (or_introl R) En Run).
- exact(Reads site y f args b ls rt z v L Here (or_intror T) En Run).
- intros a A;exact(world_hash_high input ctxt s0 k x site y args b ls rt z v D At L Here En Run a(N.le_trans _ _ _ Low A)).
Qed.
End Qz1d26.

Module Qz1d27.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qzd7f Qz2e9 Qzfc Qz5fa.
Import Qz164a Qz1656.
Section Stages.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation tables:=(ordinary_fresh_tables bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s /\block_receipt_rows s bs bo arr).










End Stages.
End Qz1d27.

Module Qz1d28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qzd65 Qz118e Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.


Import Qz15c1 Qz15bc Qz1394 Qzf0d Qz118d Qz159.
Import Qz15be Qz15c3 Qz15c2 Qze3.
Theorem ordinary_wrapper_registered_return {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,let more:=add_interval owns packet stop in
let Inv:=fun u=>runtime_tables_owning u bs tx msg fence first more /\
runtime_registered_packet u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) in
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\table_heap_frame s en packet stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en /\
(Inv mid ->Inv t /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(ordinary_wrapper_result_path s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room & Layout & Span96 & Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(wrapper_prefix_registered s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(registered_message_frame mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr & Cat).
destruct(wrapper_results_keep_registered_packet post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell dir floor msg fence first more (w2n stop-w2n packet)
(fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result) as(G & C & Words).
split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
intros a End;change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qz1d28.

Module Qz1d29.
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

Import Qz15c2 Qz15c3 Qzf0d Qz15bc Qzd66 Qz118e Qzd62.

Theorem wrapper_registered_route {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=Word ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route last stop,
reached message_wrapper s route_site route /\evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word route(strlit "msg")msg /\gas_cell route msg 24=Word ptr /\
has_word route(strlit "out")packet /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
table_heap_frame s route packet stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\runtime_tables_owning route bs tx msg fence first(add_interval owns packet stop) /\
runtime_registered_packet route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E)).
injection Ret as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H).
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(reached_domain _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
exact(wrapper_prefix_registered s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End Qz1d29.

Module Qz1d2a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz1e Qze1 Qze3 Qz54 Qz1 Qz382 Qz175 Qz164a Qz1d27 Qz1659 Qz1d28 Qzd65 Qzf0d Qzd66 Qzd62 Qz3b3 Qz4a2 Qz8b7 Qz13ac Qz118e Qz15bc Qz1394 Qz140e Qzd57 Qzd5d Qzd4f Qzd5e Qz378 Qzddd Qz159 Qz81 Qz8f2 Qzd52 Qzd4 Qz1656 Qz1615 Qzccc Qz1da Qz1393.
Import Qz1620 Qz4a Qz6ac Qz8b8 Qz23 Qzf7.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1d29 Qz15c3.
Import Qz670 Qz107e.
Open Scope N_scope.

Definition wrapper_saved_word pl bo a:=system_early_catalog_cells pl bo a \/contained_word bo 72 a.

Section Wrapper.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).

Definition wrapper_entry_layout (s:state 64 F) msg ptr tx log buf dir floor fence first :=
has_word s(strlit "msg")msg /\allocated_region s msg /\gas_cell s msg 24=Word ptr /\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
system_builder_geometry s bs tx arr buf floor /\
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
message_tables_owning s bs tx msg fence first(regions tx log buf fence first) /\
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Definition wrapper_packet_origin p (en:state 64 F) msg packet:=
exists site ls ret,let entry:=set_locals ls(dec_clock site)in
reached Qz1e.entry_call start invoke_message site /\
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord packet)),ret) /\lower<=clock ret /\
has_word entry(strlit "msg")msg /\heap_ptr_at entry packet /\reached message_wrapper entry p en.







Definition registered_process_returns_at_for (entry:state 64 F) msg tx log buf dir floor fence first (regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin process_body en msg packet ->reached Qz1e.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->registered mid /\forall a,watch a ->memory mid a=memory en a.




Definition registered_creation_returns_at_for (entry:state 64 F) msg tx log buf dir floor fence first (regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin route_site route msg packet ->reached Qz1e.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->registered last /\forall a,watch a ->memory last a=memory route a.




Theorem registered_wrapper_execution (site:state 64 F) ls ret msg ptr packet tx log buf dir floor fence first (owns:word 64->N->Prop)(watch:word 64->Prop):
let s:=set_locals ls(dec_clock site)in
mapped start ->reached Qz1e.entry_call start invoke_message site ->
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=Word ptr ->
(ptr=n2w 0 \/sourceBase<=w2n ptr) ->heap_ptr_at s packet ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->registered_process_returns_at_for s msg tx log buf dir floor fence first owns watch) ->
registered_creation_returns_at_for s msg tx log buf dir floor fence first owns watch ->
exists stop,runtime_tables_owning ret bs tx msg fence first(add_interval owns packet stop) /\
runtime_registered_packet ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\
forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process Create.
assert(Visit:reached Qz1e.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached message_wrapper s p en ->wrapper_packet_origin p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(wrapper_registered_route s ret msg (n2w 0) packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Layout & Keys & Init).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop (Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)
End ltac:(lia) Msg Target Out Room Span Before Layout Keys To Init)as(Last & Keep).
destruct(registered_message_frame last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr & Scan).
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(state_frame ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(ordinary_wrapper_registered_return s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns
Cover Ms Named Region Cell Low Tables Cat Run)
as(en & mid & frame & stop & To & Body & Msg & Room & Span & Layout & Keys & Init & Finish).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop
(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To) Body ltac:(lia) Msg Room Span Layout Keys Init)as(End & Keep).
destruct(Finish End)as((Returned & Scan) & Tail).
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.












End Wrapper.
End Qz1d2a.

Module Qz1d2b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf31 Qze50 Qz4a Qz8b1 Qz54 Qze3 Qz4f Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.




Import Qz170e Qz16af Qz170b Qzf0d Qz159 Qz150a Qz1d2a Qz140e Qz670.
End Qz1d2b.

Module Qz1d2c.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz3b3.
Import Qzab Qz75 Qz2e9 Qz1bf Qz1c1 Qz74 Qzc3 Qz42.
Import alignment.
Import list.
Import Qzc6c Qze79 Qzef Qz74 Qz1b57.
Local Opaque evaluate.

Definition narrow(x:varname):bool:=existsb(fun n=>bool_decide(n=x))[strlit "v";strlit "w";strlit "data"].
Definition small(x:varname)(sh:shape):bool:=negb(narrow x) || (panProps.is_wf_shape_nil sh && (size_of_shape sh <=? 24)).
Lemma guest_small:forallb(function_good small)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma shaped_decl {F} name sh e p (s t:state 64 F):
evaluate(Dec name sh e p,s)=(None,t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(None,u) /\t=leave_local s u name.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body]. destruct (eval s e) as [v|];[|discriminate].
destruct (bool_decide _) eqn:B;[|discriminate]. apply bool_decide_spec in B. destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists v,u;auto.
Qed.
Lemma shaped_bind {F} name sh f es p (s t:state 64 F):
evaluate(DecCall name sh f es p,s)=(None,t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh /\
evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\t=leave_local s u name.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool eqn:Ok;[|discriminate]. apply andb_true_iff in Ok as(O1 & _);apply bool_decide_spec in O1.
destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.

Lemma stores_below (ws:list (word_lab 64)) addr m m':
mem_stores addr ws ordinaryDomain m=Some m' ->forall a,w2n addr+8*list.LENGTH ws<=w2n a ->m' a=m a.
Proof.
revert addr m;induction ws as [|v ws IH];intros addr m E a Above;cbn [mem_stores] in E.
- injection E as <-;reflexivity.
- unfold mem_store in E;destruct (classical_dec (pred_set.IN addr ordinaryDomain)) as [inside|];[|discriminate].
destruct (ordinary_cell _ inside) as [_ room];change (w2n addr+8<=33806089704) in room.
cbn[list.LENGTH]in Above.
assert (Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8).
{ unfold word_add;rewrite w2n_n2w;change (w2n (byte.bytes_in_word:word 64)) with 8;rewrite N.mod_small;[lia|change (w2n addr+8<18446744073709551616);lia]. }
rewrite (IH _ _ E a ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM;destruct (decide _) as [->|];[lia|reflexivity].
Qed.
Lemma store_region {F}(s t:state 64 F) e value addr v:
mapped s ->eval s e=Some(ValWord addr) ->eval s value=Some v ->evaluate(Store e value,s)=(None,t) ->
globals t=globals s /\forall a,w2n addr+8*list.LENGTH(flatten v)<=w2n a ->memory t a=memory s a.
Proof.
intros M A V E;split;[exact(proj2(store_keeps_bindings _ _ _ _ E))|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,V in E.
cbn [ValWord] in E;rewrite (proj2 M) in E.
destruct (mem_stores _ _ _ _) as [mem|] eqn:W;[injection E as <-|discriminate];exact (stores_below _ _ _ _ W).
Qed.

Lemma store_value {F}(s t:state 64 F) e value:evaluate(Store e value,s)=(None,t) ->exists v,eval s value=Some v.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[a]| |]|];try discriminate E;destruct(eval s value)as[v|];[eauto|discriminate E].
Qed.
Definition field_region_step {F}(pr:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->good_locals small s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->
arena_pointers t hp fp sp /\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.

Lemma field_read {F} p:read_only no_reads p=true ->@field_region_step F p.
Proof.
intros Q s t tx hp fp sp M W P O T Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma len_app{A}(l m:list A):list.LENGTH(l++m)=list.LENGTH l+list.LENGTH m.
Proof. induction l as[|x l IH];cbn[list.LENGTH app];[reflexivity|rewrite IH;lia]. Qed.
Lemma flat_len_mem(vs:list(panSem.v 64))(x:panSem.v 64):In x vs ->list.LENGTH(flatten x)<=list.LENGTH(flatten(RStruct vs)).
Proof.
induction vs as[|y vs IH];intros I;[destruct I|];cbn[flatten list.MAP]in *;cbn[List.concat];rewrite len_app.
destruct I as[<-|I];[lia|specialize(IH I);lia].
Qed.
Lemma narrow_len {F}(s:state 64 F) x(v:panSem.v 64):good_locals small s ->narrow x=true ->FLOOKUP(locals s)x=Some v ->list.LENGTH(flatten v)<=24.
Proof.
intros W N X;pose proof(W x v X)as Sm;unfold small in Sm;rewrite N in Sm;cbn[negb orb]in Sm.
apply andb_true_iff in Sm as(Wf & Sz);apply N.leb_le in Sz;rewrite(length_flatten_eq_size_of_shape v Wf);exact Sz.
Qed.
Lemma field_store_var {F} off x:off+192<=400 ->narrow x=true ->
@field_region_step F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(Var Local x)).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(store_value _ _ _ _ E)as(v & X);change(FLOOKUP(locals s)x=Some v)in X.
destruct(store_region s t _ (Var Local x)(tx+n2w off)%w v M(increment_eval _ _ _ _ T)X E)as(G & Keep).
pose proof(narrow_len s x v W Nx X)as Len.
split;[unfold arena_pointers;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma field_store_field {F} off x i:off+192<=400 ->narrow x=true ->
@field_region_step F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(RField i(Var Local x))).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(store_value _ _ _ _ E)as(c & V).
pose proof V as V';cbn[eval]in V';destruct(FLOOKUP(locals s)x)as[d|]eqn:X;[|discriminate V'].
destruct d as[w0|vs|nm fl];try discriminate V'.
destruct(i<?list.LENGTH vs)eqn:Li in V';[injection V' as <-|discriminate V'].
apply N.ltb_lt in Li.
pose proof(narrow_len s x _ W Nx X)as Len.
assert(LL:N.of_nat(length vs)=list.LENGTH vs)by(clear;induction vs as[|y vs IH];cbn[length list.LENGTH];[reflexivity|rewrite<-IH;lia]).
assert(Ln:(N.to_nat i<length vs)%nat)by lia.
assert(Cl:list.LENGTH(flatten(EL i vs))<=24).
{ rewrite EL_nth by exact Li;pose proof(flat_len_mem vs _(nth_In vs ARB Ln))as Q;lia. }
destruct(store_region s t _ _ (tx+n2w off)%w _ M(increment_eval _ _ _ _ T)V E)as(G & Keep).
split;[unfold arena_pointers;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma field_seq {F} p q:Qz42.framed tx_key p=true ->decls_good small p=true ->
@field_region_step F p ->@field_region_step F q ->@field_region_step F (Seq p q).
Proof.
intros K D L R s t tx hp fp sp M W P O T Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M W P O T Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(Qz42.framed_sound _ _ K _ _ _ Part Logic.I);exact T).
pose proof(run_good_locals small guest_small(p,s)(proj1 M)D W _ _ Part)as Wu.
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Wu Pu O Tu Room End) as (Pt & Ct).
split;[exact Pt|intros a L1 L2;rewrite(Ct a L1 L2);apply Cu;assumption].
Qed.
Lemma field_if {F} e p q:@field_region_step F p ->@field_region_step F q ->@field_region_step F(If e p q).
Proof.
intros L R s t tx hp fp sp M W P O T Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M W P O T Room E)|apply(R _ _ _ _ _ _ M W P O T Room E)].
Qed.
Lemma field_decl {F} key sh e p:key<>tx_key ->small key sh=true ->@field_region_step F p ->@field_region_step F(Dec key sh e p).
Proof.
intros Ne Sk IH s t tx hp fp sp M W P O T Room E;destruct(shaped_decl _ _ _ _ _ _ E) as (v & u & _ & Sh & Run & ->).
assert(Wv:good_locals small(set_var key v s))by(apply(gl_update small _ key v W);rewrite<-Sh;exact Sk).
apply(IH (set_var key v s) u tx hp fp sp M Wv P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact Room|exact Run].
Qed.
Lemma field_framed_call {F} key f args:@frame_call F f ->@field_region_step F(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Pure s t tx hp fp sp M W P O T Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz90.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a L1 L2;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.
Lemma field_bind {F} key shape f args q:key<>tx_key ->small key shape=true ->@frame_call F f ->@field_region_step F q ->
@field_region_step F(DecCall key shape f args q).
Proof.
intros Ne Sk Callee IH s t tx hp fp sp M W P O T Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Sh & Body & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz90.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call) as (Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid)) in *.
assert(Tb:has_word bound tx_key tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
assert(Wb:good_locals small bound)by(apply(gl_update small _ key val W);rewrite Sh;exact Sk).
destruct(IH bound last tx hp fp sp Mm Wb Q O Tb Room Body) as (Pt & Clean).
split;[exact Pt|intros a L1 L2;change(memory last a=memory s a);rewrite(Clean a L1 L2);apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Theorem checked_field_region {F}:@field_region_step F(before_mark mark_access after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name mark_access rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply field_read;reflexivity|apply field_store_var;[vm_compute;congruence|reflexivity]|
apply field_store_field;[vm_compute;congruence|reflexivity]|
apply field_seq;[reflexivity|vm_compute;reflexivity| |]|apply field_if|apply field_decl;[discriminate|vm_compute;reflexivity|]|
apply field_framed_call;first [exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]|
apply field_bind;[discriminate|vm_compute;reflexivity|exact(@bytes_item_frame F)|]].
Qed.
End Qz1d2c.

Module Qz1d2d.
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
Import Qzaa3 Qz5 Qz3 Qz81 Qze1 Qz18 Qz173 Qz2ac Qze3 Qz54 Qz67 Qz477 Qz473 Qz123e Qz16f7 Qz378 Qz31e Qz4f Qz159 Qz19d2 Qz107e Qz19cc Qz16a Qz1c Qz17c Qz1 Qz4a Qze0 Qz23.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma dispatch_alloc_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(dispatch_alloc,s)=(r,t) ->launch_flow r ->
exists b ls rt val z last,Qz81.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "daddr")val(set_locals(locals s)z)in
child_run dispatch_alloc s dispatch_alloc_tail mid /\
evaluate(dispatch_alloc_tail,mid)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M E Flow;unfold dispatch_alloc in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
destruct(evaluate(dispatch_alloc_tail,_))as[o last]eqn:Rest in E;injection E as <- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply continuation_run;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.

Lemma dispatch_copy_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(dispatch_alloc_tail,s)=(r,t) ->launch_flow r ->
exists b ls rt v z mid,Qz81.entry_call s(strlit "memcpy")dispatch_copy_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\state_frame mid=state_frame z /\
evaluate(dispatch_copy,s)=(None,mid) /\evaluate(dispatch_copy_rest,mid)=(r,t).
Proof.
intros M E Flow;unfold dispatch_alloc_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(dispatch_copy,s))as[o mid]eqn:C in E.
assert(Out:launch_flow o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
pose proof C as Run;unfold dispatch_copy in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call s(strlit "memcpy")dispatch_copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];injection Run as <- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Import Qze0d Qz9d.
Theorem dispatch_allocated_copy {F}(s t:state 64 F) hp r:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(dispatch_alloc,s)=(r,t) ->launch_flow r ->
exists mid last,reached dispatch_alloc s dispatch_copy_rest mid /\has_word mid(strlit "daddr")hp /\
evaluate(dispatch_copy_rest,mid)=(r,last) /\state_frame t=state_frame last /\
heap_ptr_at mid(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s /\be mid=be s /\unchanged_around_bytes s mid (w2n hp) 20.
Proof.
intros M H Max Eval Flow.
destruct(dispatch_alloc_flow s t r M Eval Flow)as(b & ls & rt & val & z & last & En & Alloc & Edge & Tail & End).
destruct(alloc_call_frame s z _ b ls rt val (proj1 M) En Alloc)as(dst & nb & Hd & Arg & -> & Mem & Dom & Byte & Code & Keys & Top & Fit & Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as <-;injection Arg as N;subst nb.
set(entry:=set_var(strlit "daddr")(ValWord hp)(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) Edge)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Me.
destruct(dispatch_copy_flow entry last r Me Tail Flow)as(p & loc & sh & v & fin & mid & Call & Copy & Fr & Copied & Rest).
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Call as(vs & A & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn Look)as ->.
pose proof(memcpy_globals (set_locals loc(dec_clock entry))fin _ (proj1 Me) Copy)as G.
assert(Gl:globals mid=globals z)by(exact(eq_trans(f_equal (@globals _ _)Fr)G)).
pose proof(evaluate_invariants _ _ _ _ Copy)as(D & _ & B & _).
assert(Reached:reached dispatch_alloc s dispatch_copy_rest mid)by(eapply reached_child;[exact Path|exact(seq_right_run _ _ _ _ Copied)]).
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Dst:has_word entry(strlit "daddr")hp)by(unfold has_word,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Named:has_word mid(strlit "daddr")hp)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Copied));exact Dst).
exists mid,last;split;[exact Reached|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold heap_ptr_at;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[exact(eq_trans(f_equal (@memaddrs _ _)Fr)(eq_trans D Dom))|split;[exact(eq_trans(f_equal (@be _ _)Fr)(eq_trans B Byte))|]]].
destruct(delegation_copy_frame entry mid hp Me Dst ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copied)as(_ & _ & Around).
intros a Away;rewrite(Around a Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qz1d2d.

Module Qz1d2e.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz479 Qz478 Qz55 Qz81 Qze1 Qz31e Qz5 Qz3.
Import Qz5f3 Qz365.
Import Qz18 Qz1e Qze3 Qz54 Qz2ac Qz7ca.
Fixpoint site_invariant_check (leaf:prog 64->bool)(callee:prog 64->funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>site_invariant_check leaf callee a &&site_invariant_check leaf callee b
|While _ b=>ordinary_with_bytes b &&site_invariant_check leaf callee b
|Dec _ _ _ b=>site_invariant_check leaf callee b
|DecCall _ _ f _ b=>callee p f &&site_invariant_check leaf callee b
|Call(Some(dst,None))f _=>local_destination dst &&callee p f
|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Variables (leaf:prog 64->bool)(callee:prog 64->funname->bool).
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee p f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Theorem site_invariant_check_sound p:site_invariant_check leaf callee p=true ->preserves_phrase root start P p.
Proof.
induction p;cbn [site_invariant_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q) eqn:H;[intro;exact(leaves q H)|] end;try discriminate.
- intro Q;apply preserves_decl;[exact same|auto].
- rewrite andb_true_iff;intros(A & B);apply preserves_seq;auto.
- rewrite andb_true_iff;intros(A & B);apply preserves_if;auto.
- rewrite andb_true_iff;intros(K & B);apply preserves_ordinary_while;[exact same|exact K|auto].
- lazymatch goal with |-context[match ?kind with _=>_ end]=>destruct kind as[[dst [handler|]]|] end;try discriminate.
rewrite andb_true_iff;intros(L & K);apply preserves_plain_call;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K & Q);apply preserves_bound_call;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.

Theorem mapped_site_invariant_check {F} root(start:state 64 F)(P:state 64 F->Prop) leaf allow p:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->preserves_phrase root start P q) ->
(forall site f args,allow site f=true ->calls_here site f args ->preserves_invocation root start P site f args) ->
site_invariant_check leaf allow p=true ->preserves_phrase root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun x:state 64 F=>exists u,mapped u /\P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Live x ->Live y).
{ intros x y G (u & Mu & Pu & Du & Bu & Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At (u & Mu & Pu & Du & Bu & Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:preserves_phrase root start Live p).
{ refine(site_invariant_check_sound root start Live Same _ _ _ _ p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t (mapped_preserved _ _ _ _ E Mx)).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Leaves q Leaf x r t At (Get q x At Prior) E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Calls q f args Test Here x b ls rt r t At (Get q x At Prior) Enter E Flow). }
intros x r t At Px E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Run x r t At (Pack x Mx (reached_byte_order _ _ _ _ At) Px) E Flow)as(u & Mu & Pu & Du & Bu & G).
apply(Move u t Mu G);[rewrite Du,(proj2 M),(proj2(mapped_preserved _ _ _ _ E Mx));reflexivity|
rewrite Bu;exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At))|exact Pu].
Qed.
End Qz1d2e.

Module Qz1d2f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz873 Qz1e Qz81 Qze1 Qz18 Qz31e Qz8c Qz2ac Qz3 Qz5 Qz8f Qze89 Qz473 Qz477 Qz890.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition dispatch_set_call field:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")(table_arguments field).
Definition matches_dispatch_set field (q:prog 64):bool:=match q with
|panLang.Call(Some(None,None)) f args=>bool_decide(f=strlit "htab_set") &&matches_table field args
|_=>false end.
Definition dispatch_set_site q:=existsb(fun field=>matches_dispatch_set field q)[transaction_reads;block_reads;transaction_code;warm_addresses].
Lemma dispatch_set_site_exact q:dispatch_set_site q=true ->exists field,q=dispatch_set_call field.
Proof.
intros Pass;apply existsb_exists in Pass as(field & _ & P);exists field.
unfold matches_dispatch_set in P;repeat match type of P with context[match ?v with _=>_ end]=>destruct v;try discriminate P end.
apply andb_true_iff in P as(Fn & Args);apply bool_decide_spec in Fn;apply matched_arguments in Args;subst;reflexivity.
Qed.
Lemma dispatch_set_exit {F} tab (s t:state 64 F) r:
code s=guest_table ->evaluate(dispatch_set_call tab,s)=(r,t) ->launch_flow r ->
exists p ls rt rv z,Qz81.entry_call s(strlit "htab_set")(table_arguments tab)p ls rt /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\t=set_locals(locals s)z.
Proof.
intros C E Flow.
assert(Norm:normal_or_return r).
{ destruct r as[[| | | |v|tag v|]|];try contradiction;try exact I.
change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_free_sound (dispatch_set_call tab,s) C ltac:(destruct tab;vm_compute;reflexivity) _ _ E v eq_refl). }
destruct(ordinary_call_exit _ _ _ _ _ E Norm)as(vs & p & ls & rt & rv & z & A & L & B & -> & End).
exists p,ls,rt,rv,z;split;[exists vs;split;[exact A|split;[exact L|exact(returned_discard_has_clock _ _ _ _ E)]]|auto].
Qed.
End Qz1d2f.

Module Qz1d30.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzddd Qzd4 Qz4a.
Open Scope N_scope.

Definition ordinary_recipient_cells {F}(s:state 64 F)(msg bs:word 64):=
exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\
gas_cell s msg 24=Word ptr /\gas_cell s msg 32=Word ptr.

Lemma ordinary_recipient_cells_frame {F}(s t:state 64 F) msg bs hp stop:
ordinary_recipient_cells s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->
ordinary_recipient_cells t msg bs.
Proof.
intros(ptr & Lo & Hi & A & B) Frame Room;exists ptr;split;[exact Lo|split;[exact Hi|]].
unfold gas_cell in *;split;rewrite(table_older_words _ _ _ _ Frame);
try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1d30.

Module Qz1d31.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz1e Qz81 Qze1 Qz18 Qz31e Qz8c Qz2ac Qz3 Qz5 Qz8f Qze89 Qz473 Qz477 Qz890.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz873 Qz1d2f Qzcde Qzcdf Qz8c3 Qz32b Qz330 Qz6fb Qzdee Qze3 Qz1 Qz173 Qz17c ProtectedGlobal Qz2b5 Qz150.
Import Qz44a Qz323 Qzef Qzd77 Qz382 Qz149 Qz1d30 Qz621 Qzdc8 Qzdc7 Qz8da Qzcc6 Qz61b Qz318 Qz620 Qz42 Qz4f9 Qz4a Qz51 Qzd4 Qz60e Qzdc6 Qz8b1.
Definition recipient_call_mark (q:prog 64):=match q with
|DecCall _ _ name [Var Local k] _=>bool_decide(k=strlit "recipient") &&
(bool_decide(name=strlit "is_account_alive") ||bool_decide(name=strlit "ext_code_of"))
|_=>false end.
Definition recipient_reads:=DecCall(strlit "vz")One(strlit "u256_is_zero")[dispatch_value_load]
(Seq(If live_guard live_arm panLang.Skip)recipient_code_site).
Example recipient_reads_scoped:
forallb(excluded_entry recipient_call_mark dispatch_member)(functions guestAst)=true /\
scoped_slot(strlit "recipient")recipient_call_mark dispatch_member recipient_reads=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem dispatch_recipient_call_key {F}(en u:state 64 F) ev msg bs q f args:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->ordinary_recipient_cells en msg bs ->
reached dispatch_body en q u ->calls_here q f args ->recipient_call_mark q=true ->
exists ptr,has_word u(strlit "recipient")ptr /\sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs.
Proof.
intros C Ev D Link (ptr & Low & High & Target & Dest) Visit Here Mark.
rewrite dispatch_reads_message in Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & _)|(p & t & First & Tail)];[contradiction|].
inversion First;subst;pose proof(frame_slot_read en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _ |- _=>rewrite Read in E;injection E as <- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s;apply bind_same).
assert(Zero:forall w,eval s route_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal message_target_load(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & T);unfold has_word in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(gas_cell en msg 24=Word v)in T;rewrite Target in T;injection T as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0054.Qzdc8.past_skipped_branch _ _ _ _ _ _ _ _ Zero Here Tail)as(R1 & _).
destruct(reach_first _ _ _ _ R1)as[(<- & _)|(b & cur & Bind & R2)];[contradiction|].
inversion Bind;subst.
lazymatch goal with Sh:One=shape_of ?x,E:eval _ recipient_load=Some ?x |- _=>
destruct(shaped_one x(eq_sym Sh))as(w & ->);destruct(frame_operand_cell s _ 32 w E)as(m & Word' & Cell)end.
unfold has_word in M,Word';rewrite M in Word';injection Word' as <-.
change(gas_cell en msg 32=Word w)in Cell;rewrite Dest in Cell;injection Cell as <-.
exists ptr;split;[|auto];unfold has_word.
rewrite(scoped_slot_sound(strlit "recipient")recipient_call_mark dispatch_member(proj1 recipient_reads_scoped)
recipient_reads(proj2 recipient_reads_scoped) (set_var(strlit "recipient")(ValWord ptr)s) u q C R2 Mark).
apply bind_same.
Qed.
End Qz1d31.

Module Qz1d32.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz42 Qz318.
Local Opaque guest_table evaluate.

Import words.
Import extra.
Import Qzcf0 Qz1d2f Qz873 Qz621 Qz2ef Qz1 Qz651 Qz18 Qz1e Qz32b Qz173.
Local Abbreviation addr:=(strlit "addr").
Definition read_mark q:=matches_dispatch_set Qz873.transaction_reads q ||matches_dispatch_set block_reads q.
Definition read_helpers:=map strlit ["ext_code_of";"is_account_alive";"get_account";"get_account_optional";
"get_pre_state_account";"get_pre_state_account_optional";"record_pre_state_read";"account_has_storage";"account_deployable"].
Definition read_helper f:=existsb(fun k=>bool_decide(k=f))read_helpers.
Definition outside_read f:=(dispatch_member f || deploy_member f) &&negb(read_helper f).
Definition read_arg (args:list(exp 64)):=match args with
|[Var Local k]=>bool_decide(k=addr) |_=>false end.
Definition read_edge f args:=outside_read f || (read_helper f &&read_arg args).
Fixpoint read_path_check (p:prog 64) :=
match p with
| Dec name _ _ q=>negb(bool_decide(name=addr)) &&read_path_check q
| Seq a b=>framed addr a &&read_path_check a &&read_path_check b
| If _ a b=>read_path_check a &&read_path_check b
| While _ b=>framed addr b &&read_path_check b
| DecCall name _ f args q=>negb(bool_decide(name=addr)) &&read_edge f args &&read_path_check q
| Call(Some(_,Some _)) _ _=>false
| Call _ f args=>read_edge f args
|_=>true end.

Example read_helpers_closed:forallb(excluded_entry read_mark outside_read)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition check_read_helper f:=match FLOOKUP guest_table f with
|Some([(key,One)],(p,sh))=>bool_decide(key=addr) &&read_path_check p
|_=>false end.
Example read_helpers_checked:forallb check_read_helper read_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma read_helper_lookup f:read_helper f=true ->exists p sh,
FLOOKUP guest_table f=Some([(addr,One)],(p,sh)) /\read_path_check p=true.
Proof.
intros Name;unfold read_helper in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof read_helpers_checked as All;rewrite forallb_forall in All;specialize(All f In).
unfold check_read_helper in All.
destruct(FLOOKUP guest_table f)as[[params [p sh]]|];try discriminate All.
destruct params as[|[key shape] rest];try discriminate All;destruct rest;destruct shape;try discriminate All.
apply andb_true_iff in All as[Eq Check];apply bool_decide_spec in Eq;subst key;eauto.
Qed.
Lemma passed_read_key {F}(x:state 64 F) f body ls rt w key:
code x=guest_table ->has_word x key w ->read_helper f=true ->
Qz81.entry_call x f [Var Local key] body ls rt ->
read_path_check body=true /\has_word(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name(vs & A & L & Tick).
destruct(read_helper_lookup f Name)as(p & sh & Fn & Check).
cbn[extra.OPT_MMAP eval]in A;rewrite Word in A;injection A as <-.
rewrite C in L;destruct(unary_entry_value f addr _ body ls rt p sh Fn L)as(v & E & Local & ->).
injection E as <-;exact(conj Check Local).
Qed.
Lemma read_helper_entry {F}(x:state 64 F) f args body ls rt w:
code x=guest_table ->has_word x addr w ->read_helper f=true ->read_arg args=true ->
Qz81.entry_call x f args body ls rt ->
read_path_check body=true /\has_word(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name Arg;destruct args as[|e rest];[discriminate Arg|].
destruct e;try discriminate Arg.
cbn[read_arg]in Arg;match type of Arg with context[match ?where_ with _=>_ end]=>destruct where_;try discriminate Arg end.
destruct rest;try discriminate Arg.
apply bool_decide_spec in Arg;subst;exact(passed_read_key x f body ls rt w addr C Word Name).
Qed.
Lemma read_edge_step {F}(x:state 64 F) f args body ls rt w:
code x=guest_table ->has_word x addr w ->read_edge f args=true ->
Qz81.entry_call x f args body ls rt ->
excludes_site read_mark outside_read body=true \/(read_path_check body=true /\has_word(set_locals ls(dec_clock x))addr w).
Proof.
intros C Name E En;apply orb_true_iff in E as[Out|Known].
- left;exact(excluded_body _ _ read_helpers_closed _ _ _ _ _ _ C En Out).
- apply andb_true_iff in Known as[H A];right;exact(read_helper_entry x f args body ls rt w C Name H A En).
Qed.
Theorem read_key_at_site {F} root(start:state 64 F) w:
code start=guest_table ->read_path_check root=true ->has_word start addr w ->
forall target s,reached root start target s ->read_mark target=true ->has_word s addr w.
Proof.
intros Code Checked Named target s Reach Observe.
assert(Path:excludes_site read_mark outside_read target=true \/
(read_path_check target=true /\has_word s addr w)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(path_code _ _ Code _ _ Visit) as C.
destruct IH as[Closed|[Check Bound]];[left;exact(exclusion_step _ _ read_helpers_closed _ _ _ _ C Step Closed)|].
destruct Step;cbn [read_path_check] in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. unfold has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true) by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound] end.
- right;tauto.
- destruct Check as[[Fr _] Q];right;split;[exact Q|]. unfold has_word in *;rewrite(framed_sound _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- destruct kind as[[dst [handler|]]|];[discriminate Check| |];eapply read_edge_step;eauto.
- eapply read_edge_step;[exact C|exact Bound| |eassumption];tauto.
- right;split;[tauto|exact Bound].
- right;split;[cbn [read_path_check];apply andb_true_iff;tauto|].
unfold has_word in *;rewrite(framed_sound _ _ (proj1 Check) _ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. unfold has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true) by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound] end. }
destruct Path as[Closed|[_ Eq]];[pose proof(excluded_reach _ _ read_helpers_closed target s target s (path_code _ _ Code _ _ Reach) Closed (reached_root _ _));congruence|exact Eq].
Qed.

Example deploy_read_path:read_path_check (function_body guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1d32.

Module Qz1d33.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1 Qz173 Qzaa3 Qz1d32 Qz81 Qze1 Qz1d2f Qz873 Qz61b Qz318 Qz5 Qz3 Qzd62 Qz673 Qze2a Qz621 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition delegated_key_call(q:prog 64):=match q with
|DecCall _ _ name [Var Local k] _=>bool_decide(k=strlit "daddr") &&bool_decide(name=strlit "ext_code_of")
|_=>false end.
Example delegated_key_call_check:
forallb(excluded_entry delegated_key_call dispatch_member)(functions guestAst)=true /\
scoped_slot(strlit "daddr")delegated_key_call dispatch_member dispatch_copy_rest=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_call_key {F}(copied u:state 64 F) q key:
code copied=guest_table ->has_word copied(strlit "daddr")key ->
reached dispatch_copy_rest copied q u ->delegated_key_call q=true ->has_word u(strlit "daddr")key.
Proof.
intros C Word At Mark;unfold has_word.
rewrite(scoped_slot_sound(strlit "daddr")delegated_key_call dispatch_member(proj1 delegated_key_call_check)
dispatch_copy_rest(proj2 delegated_key_call_check)copied u q C At Mark);exact Word.
Qed.

Theorem delegated_read_query {F}(copied u a:state 64 F) q body ls rt tab key top owns:
code copied=guest_table ->has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n top ->
reached dispatch_copy_rest copied q u ->delegated_key_call q=true ->
Qz81.entry_call u(strlit "ext_code_of")[Var Local(strlit "daddr")]body ls rt ->
reached body (set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=transaction_reads \/tab=block_reads) ->
has_word a(strlit "addr")key /\owned_query 20 (add_interval owns key top)key.
Proof.
intros C D Al Fit At Mark En It Cases.
pose proof(delegated_call_key copied u q key C D At Mark)as Word.
pose proof(path_code _ _ C _ _ At)as Cu.
destruct(passed_read_key u (strlit "ext_code_of")body ls rt key (strlit "daddr")Cu Word eq_refl En)as(Check & Bind).
split.
- apply(read_key_at_site body (set_locals ls(dec_clock u))key Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
- split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top owns Al Fit)].
Qed.
End Qz1d33.

Module Qz1d34.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf31 Qze50 Qz4a Qz8b1 Qz54 Qze3 Qz4f Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d2b Qz1c6c Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz670 Qz621 Qz870 Qzaa2 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qz159 Qzc09 Qzc0c Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Definition dispatch_scan_leaf p:=pure_statement p || (dispatch_message_write p ||dispatch_frame_write p).
Definition dispatch_scan_name f:=dispatch_mutates f ||bool_decide(f=strlit "alloc") ||arithmetic_reader 8 f.
Definition outside_copy f:=dispatch_scan_name f &&negb(bool_decide(f=strlit "memcpy")).
Definition copy_leaf (p:prog 64):=dispatch_alloc_mark p &&bool_decide(p=dispatch_alloc).



Definition dispatch_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Definition fee_names_check p:=forallb(fun key=>call_global_check key(preserves_key key 4)p)(strlit "heap_ptr"::dispatch_names).
Example fee_names_checked:fee_names_check(function_body guestFn_charge_gas)=true /\fee_names_check(function_body guestFn_charge_state_gas)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma dispatch_fee_names {F}(x z:state 64 F) f args body ls rt r:
code x=guest_table ->fee_entry f=true ->Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->forall key,List.In key (strlit "heap_ptr"::dispatch_names) ->
FLOOKUP(globals z)key=FLOOKUP(globals x)key.
Proof.
intros C Fee (vs & Args & Lookup & Tick) Run key I.
assert(Check:fee_names_check body=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- pose proof(mapped_body x _ _ _ _ _ _ _ _ C (eq_refl:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) Lookup)as ->;exact(proj1 fee_names_checked).
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;exact(proj2 fee_names_checked). }
unfold fee_names_check in Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 4) body (Check key I)(set_locals ls(dec_clock x))z r C Run).
Qed.

Import Qz1d2e Qz1d31 Qz1d33.
Definition plain_dispatch_read(q:prog 64):=match q with
|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition copied_warm_call(q:prog 64):=match q with
|Call _ name [Var Local k]=>bool_decide(name=strlit "warm_address") &&bool_decide(k=strlit "daddr")
|_=>false end.
Definition dispatch_outer_site q f:=negb(dispatch_data_writer f) || bool_decide(f=strlit "compute_jumpdests") ||
recipient_call_mark q ||plain_dispatch_read q.
Definition dispatch_buffer_site q f:=negb(dispatch_data_writer f) ||delegated_key_call q ||copied_warm_call q.
Example dispatch_phase_plans:
site_invariant_check(fun q=>copy_leaf q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&dispatch_outer_site q f)dispatch_body=true /\
site_invariant_check(fun q=>false ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&dispatch_buffer_site q f)dispatch_copy_rest=true.
Proof.
vm_compute;split;try reflexivity.
match goal with |-context[?d (?left = ?right)]=>destruct(d(left=right));[reflexivity|congruence]end.
Qed.







Import Qz9d Qz1659 Qzd62.
End Qz1d34.

Module Qz1d35.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.

Fixpoint phrase_tree_check (phrase:prog 64->bool)(leaf:funname->bool)(fuel:nat) f:bool:=
if leaf f then true else if arithmetic_reader 8 f then true else match fuel with
|O=>false
|S n=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check (fun q=>phrase q ||pure_statement q) (phrase_tree_check phrase leaf n) body
|None=>false end end.

Theorem checked_phrase_tree {F} root(start:state 64 F)(P:state 64 F->Prop) lower phrase leaf:
mapped start ->
(forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached root start q u ->evaluate(q,u)=(r,z) ->launch_flow r ->lower<=clock z ->P u ->P z) ->
(forall q f xs u b ls rt r z,leaf f=true ->reached root start q u ->calls_here q f xs ->
Qz81.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z) ->
forall fuel q f xs u b ls rt r z,phrase_tree_check phrase leaf fuel f=true ->reached root start q u ->
calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z.
Proof.
intros M Same Atom Terminal;induction fuel as[|n IH];intros q f xs u b ls rt r z Pass At Here Enter call Eval Flow Cut Live;
cbn[phrase_tree_check]in Pass;destruct(leaf f)eqn:Base in Pass;
try solve[exact(Terminal _ _ _ _ _ _ _ _ _ Base At Here Enter Eval Flow Cut Live)].
all:pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs & Args & Look & Tick);rewrite(proj1 Mu)in Look.
all:destruct(arithmetic_reader 8 f)eqn:Read in Pass;
try solve[destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same call z Mu (arithmetic_reader_sound 8 f Read _ _ _ _ Look call z r (proj1 Mu) Eval) D B Live)].
- discriminate Pass.
- destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(entry_reached root start q u f xs p ls rt At Here Enter)as Root;fold call in Root.
assert(Plan:preserves_phrase p call P p).
{ refine(mapped_invariant_check p call P _ (phrase_tree_check phrase leaf n) p Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test (reached_trans _ _ _ _ _ _ Root V)Run Out ltac:(lia) Old). }
pose proof(path_mapped p call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) D B Old).
- intros a name args Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached p call a s name args body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(IH _ _ _ _ _ _ _ _ _ Good (reached_trans _ _ _ _ _ _ Root V) H En Run Out ltac:(lia)
(Same s entry (path_mapped p call _ _ Mu V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow || contradiction.
Qed.
Definition call_tree_check:=phrase_tree_check(fun _=>false).
Definition checked_call_tree {F} root(start:state 64 F) P lower leaf M Same:=
checked_phrase_tree root start P lower (fun _=>false) leaf M Same (fun q u r z Bad=>ltac:(discriminate)).
End Qz1d35.

Module Qz1d36.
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
Import Qzcdf Qzc01.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qzdef Qz9d.
Lemma premessage_scratch_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->unchanged_around_bytes s t (w2n(block_key_address bs))52 ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr Member base Off Slot R Grow Dom Byte Lo Roof Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof(seed_runtime_group s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & Eq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|]];unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);[left|right];lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len a Seg [L Top];pose proof(Apart _ _ _ _ (active_key_region bs pl rows n bo arr tx log builder) Seg)as Sep.
unfold segment_apart in Sep;apply Keep;lia.
Qed.
Theorem premessage_scratch_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->unchanged_around_bytes s t (w2n(block_key_address bs))52 ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Lo Roof Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(premessage_scratch_field s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Lo Roof Keep)as(Cs & Cr).
destruct(premessage_scratch_field s t bs pl rows n bo arr tx log builder hp stop false (Build_record_table 8 20 24 32) a G H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Lo Roof Keep)as(As & Ar).
destruct(premessage_scratch_field s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Lo Roof Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qz1d36.

Module Qz1d37.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Lemma premessage_block_peers {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp q r spec:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec tx_rows ->leaf_table_slot s tx(record_offset spec)(table_address q) ->
truncate_row s hp q ->leaf_table_slot s bs 72(table_address r) ->truncate_row s hp r ->
apart_from(instance_segments q)r /\w2n bs+80<=w2n(table_address r).
Proof.
intros(h & old & fresh & H & Al & Lim & BsLo & TxLo & BG & TG & Block & Tx & ND & Group & Bounds) Ptr In Sq Rq Sr Rr.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(pre & ab & post & Eo & Sb & _).
destruct(row_binding_member s tx _ fresh spec Tx In)as(pr & aq & ps & Ef & Sa & _).
assert(Ib:List.In ab(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Iq:List.In aq fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In aq(old++fresh))by(apply in_or_app;auto).
pose proof(seed_runtime_group s hp _ _ Group)as Gr.
destruct(proj1 Gr ab Ib)as(Rb & Away).
assert(Eb:r=ab)by(apply(reusable_address_unique s hp hp r ab(proj1 Rr)Rb);pose proof(proj2 Sr);pose proof(proj2 Sb);change(record_offset account_index_table)with 72 in *;congruence).
assert(Ea:q=aq)by(apply(reusable_address_unique s hp hp q aq(proj1 Rq)(proj1(proj1 Gr aq Ia)));pose proof(proj2 Sq);pose proof(proj2 Sa);congruence).
subst r q;split.
- apply(proj2 Gr ab aq Ib Ia);intro Same.
assert(Cut:old++fresh=pre++ab::(post++fresh))by(rewrite Eo,<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address ab) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[L|L];change(w2n(n2w 88:word 64))with 88 in *;destruct Rb as(Base & _);unfold sourceBase in Base;lia.
Qed.
End Qz1d37.

Module Qz1d38.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf84 Qzebc Qzd65.
Import Qzef0 Qzed5 Qzf14 Qzf83 Qzf79 Qzf13.
Theorem older_key_read_mark {F}(s t:state 64 F)owner hp item off name key:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner off(table_address item) ->
truncate_row s hp item ->w2n key+table_bytes item+7<=w2n(table_address item) ->
has_word s(strlit name)key ->evaluate(mark_read_call off name,s)=(None,t) ->
exists stop out,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address out=table_address item /\table_bytes out=table_bytes item /\truncate_row t stop out.
Proof.
intros M H Al Lim Ts Slot Row Older Key Run.
destruct(returning_mark_read s t _ name owner (table_address item)key (proj1 M) Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
pose proof(truncate_row_frame s en hp item Entry Row)as Re.
destruct(setter_layout_globals en fin hp rv Me He Al Lim Body)as(_ & stop & P & A & Span).
assert(Pt:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact P).
destruct(public_set_relative_key en fin hp item key _ rv Re He Al Lim (or_introl Older) Me T K V Body)as[Same|(ns & ord & endp & Hp & _ & Grown)].
- exists stop,item;split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(widen_truncate_row t hp stop item(proj1 Span)(truncate_row_frame fin t hp item Exit Same)).
- unfold heap_ptr_at in Hp;rewrite P in Hp;injection Hp as <-.
exists stop,(relocated_row item hp ns ord);split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(truncate_row_frame fin t stop _ Exit Grown).
Qed.
End Qz1d38.

Module Qz1d39.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz1d37 Qzde4 Qz129a Qzf14 Qzed5 Qz1287.
Theorem premessage_block_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros M G (hc & c & Hc & Sc & Rc & Wc & Floor) ((ha & a & Ha & Sa & Ra & Wa) & hp & r & H & Sr & R & Width) Low High Addr Run.
pose proof G as(h & old & fresh & Pg & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds).
unfold heap_ptr_at in Pg,Hc,Ha;rewrite H in Pg,Hc,Ha;injection Pg as <-;injection Hc as <-;injection Ha as <-.
destruct(premessage_block_peers s bs pl rows n bo arr tx log builder hp a r (Build_record_table 8 20 24 32) G H (or_introl eq_refl) Sa Ra Sr R)as(AwayA & Base).
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(premessage_block_peers s bs pl rows n bo arr tx log builder hp c r _ G H Cin Sc Rc Sr R)as(AwayC & _).
destruct(mark_active_block_read s t bs pl rows n bo arr tx log builder addr ret M G Low High Addr Run)as(Gt & Outer).
destruct(returning_block_mark s t bs (table_address r)ret (proj1 M) BG Sr Run)as(en & fin & rv & key & Entry & Exit & Key & T & K & V & Body).
unfold has_word in Key,Addr;rewrite Addr in Key;injection Key as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
pose proof(truncate_row_frame s en hp r Entry R)as Re.
destruct(setter_layout_globals en fin hp rv Me He Al Lim Body)as(_ & stop & Pf & As & Span).
assert(Pt:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Pf).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment en fin hp r addr (n2w 1) rv (proj1 Re) He Lim Me T K V Body)as Keep.
assert(Peer:forall q,truncate_row s hp q ->apart_from(instance_segments q)r ->truncate_row t stop q).
{ intros q Rq Away;apply(widen_truncate_row t hp stop q (proj1 Span));apply(truncate_row_segments s t hp q Rq Dom Byte).
intros b len cell Seg Word;pose proof Rq as((BaseQ & W & Str & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep BaseQ Str b len Seg)as(L & Nn & End).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(Keep b len cell L Nn End (proj1(apart_as_segments _ _)Away b len Seg) Word). }
assert(TxSlot:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Off (D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite(Outer tx 72 _ (or_intror(conj eq_refl eq_refl)));[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
split;[exact Gt|split].
- exists stop,c;split;[exact Pt|split;[exact(TxSlot 40 _ ltac:(lia) Sc)|exact(conj(Peer c Rc AwayC)(conj Wc Floor))]].
- split;[exists stop,a;exact(conj Pt(conj(TxSlot 8 _ ltac:(lia) Sa)(conj(Peer a Ra AwayA) Wa)))|].
assert(Bslot:leaf_table_slot t bs 72(table_address r)).
{ destruct Sr as(D & Cell);split;[now rewrite Dom|].
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
unfold gas_cell in *;rewrite(Outer _ _ _ O);[exact Cell|unfold contained_word;change(w2n(n2w 88:word 64))with 88;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Older:w2n addr+table_bytes r+7<=w2n(table_address r))by(rewrite Width;lia).
destruct(public_set_relative_key en fin hp r addr (Word(n2w 1)) rv Re He Al Lim (or_introl Older) Me T K V Body)as[Same|(ns & ord & endp & Pe & _ & Grow)].
+ exists stop,r;exact(conj Pt(conj Bslot(conj(widen_truncate_row t hp stop r (proj1 Span)(truncate_row_frame fin t hp r Exit Same))Width))).
+ unfold heap_ptr_at in Pe;rewrite Pf in Pe;injection Pe as <-;exists stop,(relocated_row r hp ns ord);exact(conj Pt(conj Bslot(conj(truncate_row_frame fin t stop _ Exit Grow) Width))).
Qed.
End Qz1d39.

Module Qz1d3a.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Lemma premessage_field_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof(seed_runtime_group s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & Eq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| |]];unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
intros b len a Seg [L Top];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(First & Width & End).
destruct(Apart _ _ _ _ O Seg)as[Hi|Hi];change(w2n(n2w 88:word 64))with 88 in Hi;apply Keep;lia.
Qed.
Theorem premessage_indexes_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(premessage_field_words s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(premessage_field_words s t bs pl rows n bo arr tx log builder hp stop false (Build_record_table 8 20 24 32) a G H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(premessage_field_words s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qz1d3a.

Module Qz1d3b.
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
Import Qz1d3a Qz127e Qz129a.
Theorem premessage_witness_indexes input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->linked_code_cache en tx(block_key_address bs) ->read_indexes en bs tx ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
linked_code_cache last tx(block_key_address bs) /\read_indexes last bs tx.
Proof.
intros D start Sys Site U P G Cache Indexes Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(premessage_indexes_words en last bs pl rows n bo arr tx log builder hp next G Hp H (proj1 Span) Cache Indexes Dom Byte Old).
Qed.
End Qz1d3b.

Module Qz1d3c.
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
Import Qz1d39 Qz1d3b Qz127e Qz129a Qz1280.
Definition indexed_transaction_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
active_block_transaction_tables s bs pl rows n bo arr tx log builder /\linked_code_cache s tx(block_key_address bs) /\read_indexes s bs tx.
Lemma indexed_transaction_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
state_frame t=state_frame s ->indexed_transaction_tables s bs pl rows n bo arr tx log builder ->indexed_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros E(G & Cache & Ix);split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite E|exact(conj(linked_cache_state_frame s t _ _ E Cache)(read_indexes_state_frame s t _ _ E Ix))].
Qed.
Theorem indexed_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
indexed_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
indexed_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- exact(indexed_transaction_frame st last bs pl rows n bo arr tx log builder Eq G).
- destruct(indexed_transaction_frame st en bs pl rows n bo arr tx log builder Entry G)as(MarkG & Cache & Ix).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(premessage_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Cache Ix Low High Key Mark)as Fin.
destruct(indexed_transaction_frame fin before bs pl rows n bo arr tx log builder Next Fin)as(Gw & Cw & Iw).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(active_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
pose proof(premessage_witness_indexes input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Cw Iw Floor Read ltac:(lia))as Both.
exact(indexed_transaction_frame done_ last bs pl rows n bo arr tx log builder Exit(conj Gt Both)).
Qed.
End Qz1d3c.

Module Qz1d3d.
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
Import Qzddb Qzdef Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz1d37 Qzde4 Qz129a Qzf14 Qzed5 Qz1287.
Import Qz1d38 Qz1d3c Qzdf0.
Theorem premessage_code_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->indexed_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
indexed_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros M (G & (hc & c & Hc & Sc & Rc & Wc & Floor) & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Key Run.
pose proof G as(hp & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds).
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
set(buf:=block_key_address bs)in *.
assert(Fit:w2n buf+64<=dimword 64).
{ pose proof(proj1 Rc)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((Off & Nn & Or) & _ & _ & _) & _).
change(w2n buf+64<=18446744073709551616);change(w2n hp<=2952790016)in Lim;lia. }
destruct(mark_active_code_key s t bs pl rows n bo arr tx log builder M G Fit Key Run)as(Gt & Outer).
destruct(older_key_read_mark s t tx hp c 40 "k" buf M H Al Lim TG Sc Rc ltac:(rewrite Wc;lia) Key Run)as(stop & out & P & Al0 & Grow & Same & Size & Ro).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Record:forall base len off tab,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base len ->off+8<=len ->leaf_table_slot s base off tab ->leaf_table_slot t base off tab).
{ intros base len off tab O Off (D & V);split;[now rewrite Dom|unfold gas_cell in *;rewrite(Outer base len _ O);[exact V|unfold contained_word;destruct(Bounds _ _ O)as(_ & _ & Top);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
assert(TxO:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx tx 72)by(right;auto).
assert(BO:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
destruct(returning_mark_read s t 40 "k" tx (table_address c)buf (proj1 M) TG Sc Key Run)as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
pose proof(reusable_set_segment en fin hp c buf (n2w 1)rv (proj1(truncate_row_frame s en hp c Entry Rc)) He Lim Me T K V Body)as Keep.
pose proof(seed_runtime_group s hp _ _ Group)as Gr.
assert(Member:forall base specs items spec q,(forall x,List.In x items ->List.In x(old++fresh)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->List.In q(old++fresh)).
{ intros base specs items spec q Side Re In Slot R.
destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & E & S0 & _).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite E;apply in_elt).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)(proj1(proj1 Gr actual I)));pose proof(proj2 Slot);pose proof(proj2 S0);congruence).
now rewrite Eq. }
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(L:forall q,List.In q old ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
assert(Ri:forall q,List.In q fresh ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
pose proof(Member tx tx_rows fresh _ c Ri Tx Cin Sc Rc)as Ic.
assert(Peer:forall q,List.In q(old++fresh) ->truncate_row s hp q ->table_bytes q=20 ->truncate_row t stop q).
{ intros q Iq Rq Width;assert(Ne:table_address c<>table_address q)by(intro Eq;pose proof(reusable_address_unique s hp hp c q(proj1 Rc)(proj1 Rq)Eq)as ->;lia).
apply(widen_truncate_row t hp stop q(proj1 Grow));apply(truncate_row_segments s t hp q Rq Dom Endian);intros base len cell Seg Cont.
pose proof Rq as((B & W & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep B Str base len Seg)as(Low & Bytes & End).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(Keep base len cell Low Bytes End(proj1(apart_as_segments _ _)(proj2 Gr c q Ic Iq Ne)base len Seg)Cont). }
split;[exact Gt|split].
- exists stop,out;split;[exact P|rewrite Same;split;[exact(Record tx 72 40 _ TxO ltac:(lia) Sc)|exact(conj Ro(conj(eq_trans Size Wc) Floor))]].
- split.
+ exists stop,a;exact(conj P(conj(Record tx 72 8 _ TxO ltac:(lia) Sa)(conj(Peer a (Member tx tx_rows fresh (Build_record_table 8 20 24 32) a Ri Tx (or_introl eq_refl) Sa Ra) Ra Wa) Wa))).
+ exists stop,b;exact(conj P(conj(Record bs 80 72 _ BO ltac:(lia) Sb)(conj(Peer b (Member bs _ old _ b L Block Bin Sb Rb) Rb Wb) Wb))).
Qed.
End Qz1d3d.

Module Qz1d3e.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & Ptr & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(active_table_frame s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qz1d36 Qz1d3d Qz1d3c Qz129a Qz127e Qz1280.
Lemma indexed_transaction_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
indexed_transaction_tables s bs pl rows n bo arr tx log builder ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->indexed_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros(G & C & I)Data Dom Byte;pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
exact(conj(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)(conj(linked_cache_frame s t _ _ C Gl Dom Byte Mem)(read_indexes_data s t _ _ I Gl Dom Byte Mem))).
Qed.
Theorem premessage_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->indexed_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->indexed_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Ready Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(indexed_transaction_data s t bs pl rows n bo arr tx log builder Ready Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(indexed_transaction_data s en bs pl rows n bo arr tx log builder Ready Before De Be)as Ren.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
destruct(indexed_transaction_frame en entry bs pl rows n bo arr tx log builder eq_refl Ren)as(Ge0 & Ce & Ie);pose proof Ge0 as(hp & _ & _ & H & _);
assert(Hz:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite Gz;exact H);
pose proof(premessage_scratch_indexes entry z bs pl rows n bo arr tx log builder hp hp Ge0 H Hz (N.le_refl _) Ce Ie (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Lo Floor Around)as Both;
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(premessage_code_mark u mid bs pl rows n bo arr tx log builder Mu (indexed_transaction_frame z u bs pl rows n bo arr tx log builder eq_refl (conj Gz0 Both)) Key Write)as Gm.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(indexed_transaction_data mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qz1d3e.

Module Qz1d3f.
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
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz127f.
Import Qzef0.
Import Qz6aa Qzd5e Qzc0c Qz8cb Qz6a6 Qz1282 Qz1281 Qzc0b Qze96.
Import Qzebd Qza9f Qz1409.
Theorem first_mark_linked_row {F}(s t:state 64 F)owner hp tab stop row name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
sourceBase<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp<=w2n heap_limit ->
record_offset row+8<=72 ->row_compatible row ->stored_record_table s owner tab stop row ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
globals t=globals s /\exists item,leaf_table_slot t owner(record_offset row)(table_address item) /\
table_address item=tab /\table_bytes item=record_key_size row /\truncate_row t hp item.
Proof.
intros M Ts H Base Gap Lim Off Compat Stored Key Run.
destruct(ProofBatch0048.Qza9f.confined_first_mark s t owner hp tab stop row name key M Ts H ltac:(unfold sourceBase in Base;lia) Gap Lim Off Stored Key Run)as(G & SlotT & _).
destruct Stored as(Slot & Span & Empty).
destruct(empty_row_instance s tab stop row ltac:(lia) Compat Empty)as(item & Addr & Size & Str & Before).
destruct(returning_mark_read s t _ name owner tab key (proj1 M) Ts Slot Key Run)as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(R:reusable_instance_ready en stop item).
{ change(instance_ready(state_frame s)stop item)in Before;rewrite <-Entry in Before;destruct Before as(B & W & Wide & C);split;[exact B|split;[exact W|split;[exact Wide|now apply fresh_contents_reusable]]]. }
assert(Root:root_known_empty en(table_address item)).
{ rewrite Addr;change(root_known_empty(state_frame en)tab);rewrite Entry;destruct Empty as(ks & ns & ord & half & _ & _ & Root & _);exact Root. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
rewrite <-Addr in T.
destruct(empty_linked_set en fin stop item _ rv R Root Me T V Body)as(_ & Row).
split;[exact G|exists item;split;[now rewrite Addr|split;[exact Addr|split;[exact Size|]]]].
apply(widen_truncate_row t stop hp item (proj1 Lim));exact(truncate_row_frame fin t stop item Exit Row).
Qed.
End Qz1d3f.

Module Qz1d40.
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
Import Qzd58 Qz1281.
Import Qz1282 Qz127e Qz129a Qzce0 Qz8cb.
Import Qz54 Qz8c3 Qz6a5 Qz1d3f Qzd17 Qz6a6 Qzc0c Qzd5e Qz8c5 Qz1409.
Theorem first_mark_lookup_rows {F}(start sys mid mark after:state 64 F)target lower bs:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
sourceBase<=w2n bs ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
exists tx,FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\linked_code_cache after tx(block_key_address bs) /\read_indexes after bs tx.
Proof.
intros M B At U S Time Base Init (h & Ph & Floor) New E Key Mark.
destruct(fresh_call_block_frame start sys mid lower M B At U S Time New)as(tx & Ptr & Ts & Gbs & Dmid & _ & Older).
change(heap_ptr_at sys h)in Ph;unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
pose proof(proj1(proj2 Init))as LowKey.
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & _ & Step & To & Hp & Al & Lim & Rows).
rewrite Ts in To;injection To as <-.
assert(MarkM:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact(mapped_preserved _ _ _ _ New(path_mapped _ _ _ _ M At))).
assert(Tm:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord tx));rewrite E;exact Ts).
assert(Hm:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
change(records_in_order(state_frame mid)tx (heap_next tx(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & stop & Start & Stored & Bound & More).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(first_mark_linked_row mark after tx hp src stop row "addr" target MarkM Tm Hm ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(8+8<=72);lia) (Qzd5e.tx_row_compatible row In) Stored Key Mark)as(Gl & item & Slot & Addr & Width & R).
assert(Ha:heap_ptr_at after hp)by(unfold heap_ptr_at;rewrite Gl;exact Hm).
assert(Ta:FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))by(now rewrite Gl).
destruct(fresh_first_rows start sys mid mark after target M B At New E Key Mark)as(o & top & src2 & end2 & _ & _ & Before & Span & _ & T2 & H2 & _ & _ & Later).
rewrite Ta in T2;injection T2 as <-;unfold heap_ptr_at in H2;rewrite Ha in H2;injection H2 as <-.
set(codeRow:=Build_record_table 40 52 56 8).
assert(Member:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow Member ltac:(cbv[codeRow record_offset];lia))as(ct & ce & Code & Gap & End).
assert(One:records_in_order after tx ct ce [codeRow])by(exists ct,ce;repeat first[exact Code|split|apply N.le_refl]).
destruct(ordered_linked_row after tx ct ce hp [codeRow] codeRow ltac:(lia) End (Qzd5e.tx_row_compatible _ (or_intror Member)) (or_introl eq_refl) One)as(c & Sc & Rc & Wc & Lc).
assert(Ib:initial_block_tables mid bs)by(apply(initial_block_tables_frame sys mid bs Init Dmid);intros a Lo Fit;apply Older;[unfold sourceBase in Base;lia|lia]).
change(initial_block_tables(state_frame mid)bs)in Ib;rewrite <-E in Ib.
destruct(fresh_mark_block_frame start sys mid mark after target tx M B At New E Key Mark Ts ltac:(unfold sourceBase in Base;lia))as(_ & D & _ & Keep).
assert(Ia:initial_block_tables after bs)by(apply(initial_block_tables_frame mark after bs Ib D);intros a Lo Fit;apply Keep;[unfold sourceBase in Base;lia|lia]).
exists tx;split;[exact Ta|split].
- exists hp,c;split;[exact Ha|split;[exact Sc|split;[exact Rc|split;[exact Wc|lia]]]].
- split;[exists hp,item;exact(conj Ha(conj Slot(conj R Width)))|apply(fresh_block_lookup_row after bs hp);[pose proof(proj1 Init);lia|lia|exact Ha|exact Ia]].
Qed.
End Qz1d40.

Module Qz1d41.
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
Import Qzd58 Qz1281.
Import Qz1282 Qz127e Qz129a Qzce0 Qz8cb.
Import Qz54 Qz8c3 Qz6a5 Qz1d3f Qzd17 Qz6a6 Qzc0c Qzd5e Qz8c5 Qz1409.
Import Qz5ad Qz66f Qzc08 Qz670 Qz1d40 Qz1d38 Qzd64 Qzddf Qza9e Qzc06 Qzde.
Theorem second_mark_lookup_rows {F}(start sys mid mark after second t:state 64 F)target lower bs pl rows n bo arr tx log builder:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
sourceBase<=w2n bs ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->active_block_transaction_tables second bs pl rows n bo arr tx log builder ->
96<=w2n target ->w2n target+24<=w2n bs ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros M Base At U S Time Low Init Floor New E Key Mark Frame G L Fit Addr Run.
destruct(first_mark_lookup_rows start sys mid mark after target lower bs M Base At U S Time Low Init Floor New E Key Mark)as(o & To & _ & Acc & _).
destruct(fresh_first_rows start sys mid mark after target M Base At New E Key Mark)as(owner & hp & src & edge & Ma & _ & Before & Span & Limit & Ts & H & Slot & Live & Later).
pose proof G as(h & _ & _ & Hg & Al & _ & Bg & Tg & _ & Tx & _).
change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord tx))in Tx;rewrite Frame in Tx;change(FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in Ts,To;injection Ts as <-;injection To as <-.
change(heap_ptr_at(state_frame second)h)in Hg;rewrite Frame in Hg;change(heap_ptr_at after h)in Hg;unfold heap_ptr_at in Hg;rewrite H in Hg;injection Hg as <-.
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Ma).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord tx));rewrite Frame;exact Tx).
assert(Hs:heap_ptr_at second hp)by(change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H).
destruct(account_reads_frame after second tx Frame Acc)as(h & item & Ptr & Si & Row & Width);unfold heap_ptr_at in Ptr;rewrite Hs in Ptr;injection Ptr as <-.
assert(Src:leaf_table_slot second tx 8 src)by(change(leaf_table_slot(state_frame second)tx 8 src);rewrite Frame;exact Slot).
assert(Ai:table_address item=src)by(pose proof(proj2 Si)as X;pose proof(proj2 Src)as Y;congruence).
destruct(older_key_read_mark second t tx hp item 8 "addr" target Ms Hs Al Limit Ts2 Si Row ltac:(rewrite Ai,Width;lia) Addr Run)as(stop & out & P & _ & Grow & Aout & Wout & R).
destruct(mark_active_address second t bs pl rows n bo arr tx log builder target Ms G L ltac:(lia) Addr Run)as(Gt & Keep).
assert(Sout:leaf_table_slot t tx 8(table_address out)).
{ rewrite Aout;destruct Si as(D & V);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|unfold gas_cell in *;rewrite(Keep tx 72 _ (or_intror(conj eq_refl eq_refl)));[exact V|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
set(codeRow:=Build_record_table 40 52 56 8).
assert(In:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow In ltac:(cbv[codeRow record_offset];lia))as(ct & ce & Code & Gap & End).
assert(Cs:stored_record_table second tx ct ce codeRow)by(change(stored_record_table(state_frame second)tx ct ce codeRow);rewrite Frame;exact Code).
assert(Ls:live_heap_table second edge src 20 24)by(change(live_heap_table(state_frame second)edge src 20 24);rewrite Frame;exact Live).
pose proof(live_mark_keeps_later_row second t tx hp src edge ct ce 20 24 codeRow "addr" target Ms Ts2 Hs ltac:(unfold sourceBase in Low;lia) Before Gap ltac:(lia) ltac:(cbv[codeRow record_offset];lia) Src Ls ltac:(unfold table_key_width;lia) Span Cs Addr Run)as Ct.
assert(One:records_in_order t tx ct ce [codeRow])by(exists ct,ce;repeat first[exact Ct|split|apply N.le_refl]).
destruct(ordered_linked_row t tx ct ce stop [codeRow] codeRow ltac:(lia) ltac:(lia) (Qzd5e.tx_row_compatible _ (or_intror In)) (or_introl eq_refl) One)as(c & Sc & Rc & Wc & Lc).
destruct(fresh_two_marks_frame start sys mid mark after second t target lower tx hp M Base At New E Key Mark Frame Addr Run Ts2 Hs U S Time)as(H0 & Old).
destruct Floor as(h & Ph & Bound);unfold heap_ptr_at in H0;rewrite Ph in H0;injection H0 as ->.
destruct(Old ltac:(unfold sourceBase in Low;lia))as(_ & Dom & _ & Mem).
assert(It:initial_block_tables t bs)by(apply(initial_block_tables_frame sys t bs Init Dom);intros a Lo BoundA;apply Mem;[unfold sourceBase in Low;lia|lia]).
assert(Co:w2n(block_key_address bs)+59<=w2n(table_address c))by lia.
split;[exact Gt|split;[exists stop,c;exact(conj P(conj Sc(conj Rc(conj Wc Co))))|split]].
- exists stop,out;exact(conj P(conj Sout(conj R(eq_trans Wout Width)))).
- apply(fresh_block_lookup_row t bs stop);[pose proof(proj1 Init);lia|lia|exact P|exact It].
Qed.
End Qz1d41.

Module Qz1d42.
Import Qz8f2.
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
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qz1760.
Import Qz1d41 Qz129a Qz127e.
Theorem returning_system_indexed_lookup input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
exists st last rv target tx log builder,has_word sys(strlit "target")target /\memory st target=memory sys target /\reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\linked_code_cache st tx(block_key_address bs) /\read_indexes st bs tx /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial Floor;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st target=memory sys target)by(exact(system_marks_operand_word start sys mid mark after second st target lower tx h M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) ltac:(lia) ltac:(lia) ltac:(lia))).
assert(Fsite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(second_mark_lookup_rows start sys mid mark after second st target lower bs pl rows n bo arr tx log builder M (declaration_base _ _ _ D) Fsite U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Base Initial Floor Fresh Frame Addr Mark Entry Gs Low High SecondAddr Second)as(_ & Cache & Indexes).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High (conj Post (conj Cache(conj Indexes(ex_intro _ result (conj Final Cont)))))))))))).
Qed.
End Qz1d42.

Module Qz1d43.
Import Qz8f2.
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
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qz1761 Qz13bf Qz1196 Qzcca.
Import Qz1d3c Qz1d3a Qz1d42.
Theorem returning_indexed_code_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
exists lookup codefin cv target tx log builder,has_word sys(strlit "target")target /\memory codefin target=memory sys target /\reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\indexed_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor BlockOrder.
destruct(returning_system_indexed_lookup input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & Cache & Ix & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(indexed_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P (conj G(conj Cache Ix)) Floor Addr Low ltac:(lia) Read End)as After.
destruct(indexed_transaction_frame last result bs pl rows n bo arr tx log builder Final After)as(Gr & Cr & Ir).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv target (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At CodeAt)) Gl Buf BlockOrder KeyEnd Code ltac:(lia) ltac:(lia)),(Keep target ltac:(lia));change(memory(state_frame result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(active_block_lookup_operand input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
pose proof(premessage_indexes_words result lookup bs pl rows n bo arr tx log builder hp next Gr Ptr Hn (proj1 Span) Cr Ir Dom Byte (fun a _=>Keep a))as Both.
exact(conj(conj Gl Both)Done).
Qed.
End Qz1d43.

Module Qz1d44.
Import Qzd65 Qzd61 Qzddd.
Import Qz8f2.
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
Import Qz906 Qzef Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz1762 Qz13ae Qz13af Qzcc1 Qz8cc.
Import Qz1d3e Qz1d43 Qz1d3c Qz1d3a Qz127e Qz129a Qze97 Qz6f5 Qzd7b.
Definition wrapper_lookup_facts {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\ linked_code_cache s tx(block_key_address bs) /\read_indexes s bs tx) /\
(w2n bs<=w2n(load_table(memory s)msg 152) /\w2n bs<=w2n(load_table(memory s)msg 160)).
Theorem returning_wrapper_lookup_facts input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper target=memory sys target /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first /\wrapper_lookup_facts wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(returning_indexed_code_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof(proj1 Group)as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(premessage_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
destruct(indexed_transaction_frame codefin ready bs pl rows n bo arr tx log builder Frame Fin)as(Gr & Cr & Ir).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(recover_relative_route _ _ _ _ (function_body guestFn_process_unchecked_system_transaction) start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M) At W)as(par & Self & Path).
pose proof(system_body_same_entry sys par (proj1 Ms) Self)as <-.
assert(Twarg:has_word wrapper(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Target).
pose proof(system_message_target_binding start wrapper msg target lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(state_frame ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
split;[exact Active|split;[split;[exact(seed_runtime_message wrapper bs pl rows n bo arr tx log builder msg hp first Active)|]|]].
- apply(premessage_indexes_words ready wrapper bs pl rows n bo arr tx log builder hp next Gr Ptr Hn ltac:(lia) Cr Ir Dom Byte);intros a _ Fit;exact(Keep a Fit).
- pose proof(proj2 P1)as FirstSlot;pose proof(proj2 P2)as OtherSlot.
unfold load_table,gas_cell in *;rewrite FirstSlot,OtherSlot;cbn;lia.
Qed.
End Qz1d44.

Module Qz1d45.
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

Import Qz1055 Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Import Qz1081.
Import Qz6fe Qz64f Qz628 Qz629 Qz8b8 Qz630 Qz14b.
Import Qz1082 Qz1083 Qz874 Qz873 Qzeed Qzefe Qz600 Qz632 Qz5bf Qz8eb.
Import Qzc0c Qz137c.
Import Qzdfb Qzdc3 Qz2ac Qz63 Qzde9 Qz382 Qzd76 Qz3ba Qz4a1 Qz10ff Qz1c7.
Import Qzd7f.
Import Qz1399 Qz381.
Import Qz13b2 Qzd77 Qzf0 Qz4a2 Qz1da.
Import Qzddd Qzed2.
Import Qz13cc Qz13cd Qzf3e Qzde Qzf40 Qz2b5 Qz8b1.
Import Qzf79 Qz9d Qzdf7.
Import Qzf19 Qz149 Qzd3 Qze0c Qz679 Qz3d2 Qz15c0 Qze99 Qze97 Qz50 Qzc3 Qz1d44 Qz17c Qz870 Qz621 Qz19a4 Qz3e4 Qz2ef.
Import Qz709 Qz64c Qz334 Qz3ab Qz335 Qz76 Qz4f ProtectedGlobal Qz479.
Definition empty_account_calls:=add_arena_routine allocator_only (strlit "acct_new").
Lemma empty_account_heap_check:arena_check empty_account_calls(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma empty_account_floor {F} low:@credit_effect(allocated_through low) F (function_body guestFn_acct_empty).
Proof.
refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ empty_account_heap_check).
exact(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F allocator_only (strlit "acct_new")(allocator_heap_floor low)).
Qed.
Lemma empty_account_alignment {F}:@credit_effect aligned_heap_global F (function_body guestFn_acct_empty).
Proof.
refine(credit_check_sound _ unrelated_heap_alignment _ _ _ empty_account_heap_check).
exact(@extend_credit_env aligned_heap_global unrelated_heap_alignment F allocator_only(strlit "acct_new")allocator_aligned_heap).
Qed.
End Qz1d45.

Module Qz1d46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.

Import Qz1d35.
Theorem checked_callee_tree {F}(x z:state 64 F) f args b ls rt r (P:state 64 F->Prop) lower phrase leaf n:
let call:=set_locals ls(dec_clock x)in
mapped call ->
(forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached b call q u ->evaluate(q,u)=(r,z) ->launch_flow r ->lower<=clock z ->P u ->P z) ->
(forall q g xs u child ll sh o t,leaf g=true ->reached b call q u ->calls_here q g xs ->
Qz81.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t) ->
leaf f=false ->phrase_tree_check phrase leaf (S n) f=true ->
Qz81.entry_call x f args b ls rt ->evaluate(b,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z.
Proof.
intros call Mu Same Atom Terminal Base Pass (vs & Args & Look & Tick) Eval Flow Cut Live.
rewrite(proj1 Mu:code x=guest_table)in Look.
cbn[phrase_tree_check]in Pass;rewrite Base in Pass.
destruct(arithmetic_reader 8 f)eqn:Read in Pass.
{ destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same call z Mu (arithmetic_reader_sound 8 f Read _ _ _ _ Look call z r (proj1 Mu) Eval) D B Live). }
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Eq _ _;subst p|discriminate Look].
assert(Plan:preserves_phrase b call P b).
{ refine(mapped_invariant_check b call P _ (phrase_tree_check phrase leaf n) b Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia) Old). }
pose proof(path_mapped b call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) D B Old).
- intros a name argv Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached b call a s name argv body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(checked_phrase_tree b call P lower phrase leaf Mu Same Atom Terminal n _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry (path_mapped b call _ _ Mu V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow || contradiction.
Qed.
End Qz1d46.

Module Qz1d47.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzaa2 Qz1d35 Qz4f5 Qz55 Qz54 Qz1c6c Qz31e Qz8b8 Qze50 Qz150a Qz2b5 Qz17c ProtectedGlobal Qz1d45 Qz709 Qz31b Qz123e Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.
Definition account_witness_site(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Lemma account_witness_site_exact q:account_witness_site q=true ->q=after_block_read.
Proof.
unfold account_witness_site;repeat match goal with
| |- context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro H;repeat rewrite Bool.andb_true_iff in H;decompose [and] H;
repeat match goal with H0:bool_decide(_ = _)=true |- _=>apply bool_decide_spec in H0;subst end;reflexivity.
Qed.
Definition account_leaf f:=existsb(fun k=>bool_decide(f=k))(map strlit
["sk_make";"acct_empty"]).
Definition account_atom q:=account_witness_site q ||dispatch_set_site q.
Definition account_call_site q g:=account_leaf g=true \/(g=strlit "htab_set" /\exists tab,q=dispatch_set_call tab).
Example account_calls_checked:forallb(phrase_tree_check account_atom account_leaf 6)
(map strlit ["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma account_writer_checked f:dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
phrase_tree_check account_atom account_leaf 6 f=true.
Proof.
intros Pass NC NB;pose proof account_calls_checked as Pos;rewrite List.forallb_forall in Pos;apply Pos.
unfold dispatch_data_writer in Pass;apply existsb_exists in Pass as(g & In & E);apply bool_decide_spec in E;subst g.
cbn[map List.In]in In|-*;repeat destruct In as[<-|In];intuition congruence.
Qed.
Example empty_account_keys:forallb(fun key=>call_global_check key(preserves_key key 5)(function_body guestFn_acct_empty))dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma empty_registered_scan {F}(x z:state 64 F) args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->Qz81.entry_call x(strlit "acct_empty")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros M Enter call Eval Flow scan (Gr & Ix) Region Pl Bo.
destruct(quiet_call_finishes_as_return x z (strlit "acct_empty") args body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
destruct(empty_account_floor (w2n h)call z _ M (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Eval I)as(top & Top & Grow).
destruct(empty_account_alignment call z _ M (ex_intro _ h(conj Ptr Al)) Eval I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older call z h v M Ptr Max Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
- refine(registered_scan_message_field call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h top 48 ltac:(lia) ltac:(lia) ltac:(lia)
M Gr Ix Region Ptr Top Align Grow _ D B (fun a Bound _=>Keep a ltac:(lia))).
intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(full_globals_sound k _ (preserves_key_sound k 5) (function_body guestFn_acct_empty) (Keys k K) call z _ (proj1 M) Eval).
- intros a [L|[_ Bound]];apply Keep;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Import Qz1d46.
Theorem dispatch_account_scan {F}(x z:state 64 F) lower site f args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->scan u ->scan t /\forall a,wrapper_saved_word pl bo a ->memory t a=memory u a) ->
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz81.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->scan sub ->
scan t /\forall a,wrapper_saved_word pl bo a ->memory t a=memory sub a) ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros M W NC NB Here Enter call Eval Flow Cut scan Init Region Pl Bo Witness Calls.
set(P:=fun s=>scan s /\forall a,wrapper_saved_word pl bo a ->memory s a=memory call a).
assert(Non:account_leaf f=false).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(checked_callee_tree x z f args body ls rt r P lower account_atom account_leaf 5 M _ _ _ Non
(account_writer_checked f W NC NB) Enter Eval Flow Cut (conj Init(fun a _=>eq_refl))).
- intros u t Mu E D B (Gr & Words).
split;[exact(registered_scan_same_data u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)D B Region Gr)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(Words a A).
- intros a u o t A At Run Out Time (Gr & Words);apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a.
destruct(Witness u o t At Run Out Time Gr)as(Next & Keep).
split;[exact Next|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
assert(Gsub:scan(set_locals ll(dec_clock u))).
{ exact(registered_scan_same_data u (set_locals ll(dec_clock u)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu eq_refl eq_refl eq_refl eq_refl Region Gr). }
destruct(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time Gsub)as(Next & Keep).
split;[|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
exact(registered_scan_same_data fin (set_locals(locals u)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl eq_refl Region Next).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time (Gr & Words).
assert(Next:scan t /\forall a,wrapper_saved_word pl bo a ->memory t a=memory sub a).
{ destruct(decide(g=strlit "acct_empty"))as[->|Other].
- exact(empty_registered_scan u t xs p loc sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ (M:mapped call) At) En Run Out Gr Region Pl Bo).
- exact(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time Gr). }
split;[exact(proj1 Next)|intros a A;exact(eq_trans(proj2 Next a A)(Words a A))].
Qed.
End Qz1d47.

Module Qz1d48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17b Qz5 Qz81 Qze1 Qze3 Qz31b Qz456 Qz458 Qzd0a Qz60f Qz2df Qz36d Qz318 Qz332 Qz459 Qz31e Qz45c.
Open Scope N_scope.
Import Qzd0b Qz1d47 Qz8d7 Qz6b4 Qzd08 Qz8af Qz55.
Example witness_outside_arena_writers:
forallb(excluded_entry account_witness_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem depth_witness_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en after_block_read st ->scratch_order cap(globals st).
Proof.
intros Code Init To.
assert(Prior:before_depth_marks en cap 0).
{ intros u sh tail At _;exact(depth_reached_order en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached depth_prepare en p s ->
(directly_safe p /\scratch_order cap(globals s)) \/excludes_site account_witness_site arena_family p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(depth_child_order en cap 0 Code Prior _ _ _ _ Path Safe Range H (N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body account_witness_site arena_family witness_outside_arena_writers _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step account_witness_site arena_family witness_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(excluded_reach _ _ witness_outside_arena_writers _ st _ st (path_code _ _ Code _ _ To) Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.

Theorem ordinary_witness_scratch_cap {F}(start after depth st:state 64 F)frame:
code start=guest_table ->reached Qz1e.entry_call start depth_prepare depth ->
memory_globals depth=memory_globals after ->opened_child_layout after frame ->
reached depth_prepare depth after_block_read st ->
exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168.
Proof.
intros C At Eq (_ & _ & r & Cr & Gap) To.
destruct(reached_depth_record_order start depth C At)as(_ & rec & Name & Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as <-.
destruct(depth_witness_order depth st _ (path_code _ _ C _ _ At)Order To)as(fp & sp & Fp & Sp & Range).
exists sp;split;[exact Sp|lia].
Qed.
End Qz1d48.

Module Qz1d49.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzcef Qz600 Qz3ac Qz333 Qz5bf.

Import alignment.

Import extra.

Import Qz31e Qzcf0 Qzab1 Qzfdc Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz4a Qz329 Qz378 Qz62d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).

Import Qzc5b Qz104d Qz106c Qz1064 Qz106a Qz18e0.
Theorem witness_hash_destination {F}(s caller:state 64 F) low:
code s=guest_table ->pointer_property(above_floor low)s ->reached query s account_hash caller ->
exists dst,has_word caller(strlit "h")dst /\low<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
apply(scoped_fresh_destination query s caller low account_hash Qzab2.hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|vm_compute;reflexivity|reflexivity|vm_compute;discriminate].
Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached query en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_lookup_hash) query en p s C ltac:(vm_compute;reflexivity) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Theorem witness_hash_preserves_word {F}(en u t:state 64 F)(low:N) ret:
code en=guest_table ->pointer_property(above_floor low)en ->
(forall v,reached query en account_hash v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier) ->
reached query en hash_body u ->
evaluate(hash_body,u)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=low ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(reached_incoming sponge_header (fun _=>false)sponge_name Decl Parents query en u hash_body C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply exact_account_hash in Mat;subst site;cbn [calls_here]in Here;destruct Here as[_ <-].
destruct(witness_hash_destination en caller _ C Initial Visit)as(dst & Out & Low & End).
destruct(Layout _ Visit)as(St & Pad & As_ & Ap & Rs & Rp).
destruct Enter as(vs & A & L & Tick).
change(extra.OPT_MMAP(eval caller)account_hash_args=Some vs)in A;cbn [account_hash_args extra.OPT_MMAP eval]in A;unfold has_word in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ Visit),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
intros a Floor Pos.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address dst 20 ret
(path_code _ _ C _ _ Visit) St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia) As_ Ap
ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qz1d49.

Module Qz1d4a.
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

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzff8.
Import Qz189 Qze94 Qz155 Qz17e Qz16b Qz16c Qz167.
Import Qz1270.
Import Qz524 Qz85d Qz527 Qz521 Qz51d Qz14c Qz51e Qz14e Qz153 Qz184 Qzd4 Qz1 Qze96 Qze97 Qzc06 Qz582 Qz158 Qz159 Qzc14 Qz1262 Qz1011 Qz11fb Qz11fd Qz126e Qz126f Qz1010 Qz101e Qzc08 Qz2f5 Qz11f7.
Import Qz137b Qz53d Qz18a Qz32 Qz181 Qz67 Qz4d Qz151 Qz187 Qz5ad Qz42 Qz9a.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem node_post_cap {F}(s t:state 64 F) tab keys nodes order pos size stride cap free next heap ret:
node_ready s tab keys nodes order pos size stride cap free next heap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists idx keys' nodes' order' cap',ret=ValWord idx /\leaf_array_layout t tab idx size stride keys' nodes' order' pos cap' /\cap<=cap' /\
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
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(leaf_layout_frame s t _ _ _ _ _ _ _ _ _(insertion_leaf_layout s _ _ _ _ _ _ _ _ next Lay Le Sz)).
* exact(proj1(evaluate_invariants _ _ _ _ Run)).
* intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+ destruct(Gr Gt)as(Ub & Pb).
destruct(unused_allocation_header s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> & _).
assert(Sl:growth_leaf_slots s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(grown_node_leaf_layout s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl
(conj Gt Ub)Pb SW Sz Run)as(nodes' & order' & L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|split;[lia|right]]].
pose proof L' as((NL' & NR' & OR') & _ & _ & KL' & KR' & _);lia.
- destruct(Pool Fz)as(frontier & live & rest & Pl & Sep & Fr0 & Acc).
destruct(pop_free_node s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> & _ & _ & _ & _ & Fr).
pose proof Pl as(_ & _ & All & _);inversion All as[|? ? [In0 _] _];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(leaf_layout_frame s t _ _ _ _ _ _ _ _ _(insertion_leaf_layout s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.
Lemma nr_bind {F}(e:state 64 F) tab keys nodes order pos size stride cap free next heap vs bd ls rt:
node_ready e tab keys nodes order pos size stride cap free next heap ->
extra.OPT_MMAP(eval e)[Var Local(strlit "t")]=Some vs ->lookup_code(code e)(strlit "htab_new_node")vs=Some(bd,(ls,rt)) ->
bd=function_body guestFn_htab_new_node /\node_ready(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool) Args Lk.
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
Lemma seq_store_ret {F}(s t:state 64 F) de dv q v:evaluate(Seq(panLang.Store de dv)q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(panLang.Store de dv,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Store de dv,s))as[[r|]u]eqn:Es;[|exists u;split;[reflexivity|exact E]].
exfalso;injection E as -> _;rewrite evaluate_eqn in Es;cbn[evaluate_body]in Es.
destruct(eval s de)as[[[w]| |]|];try discriminate Es;destruct(eval s dv);try discriminate Es;destruct(mem_stores _ _ _ _);discriminate Es.
Qed.
Lemma ret_var {F}(s t:state 64 F) k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->
FLOOKUP(locals s)k=Some v /\memory t=memory s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as <- <-;split;reflexivity.
Qed.
Lemma node_eval_fwd {F}(s:state 64 F) nk ik nodes i c:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord(node_field_word nodes i c)).
Proof. intros Hn Hi;cbn[eval extra.OPT_MMAP];rewrite Hn,Hi;cbn;unfold node_field_word;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma node_store_keep {F}(s u:state 64 F) nk ik dv tab nodes order cap i c(y:word 64):
evaluate(panLang.Store(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const(n2w c)])dv,s)=(None,u) ->
FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->(exists x,eval s dv=Some(ValWord x)) ->
array_ranges tab nodes order cap ->w2n i<=cap ->c<32 ->y=(tab+n2w 40)%w ->
memory u y=memory s y /\locals u=locals s.
Proof.
intros E Hn Hi V Ar I C ->;split;[|exact(proj1(store_locals _ _ _ _ E))].
apply(store_word_frame s u _ _ _ E);[|exact V].
exists(node_field_word nodes i(n2w c));split;[exact(node_eval_fwd s nk ik nodes i _ Hn Hi)|exact(hdr_node tab nodes order cap 40 i c Ar ltac:(lia)I C)].
Qed.
Theorem int_post {F}(c z:state 64 F) tab keys nodes order pos size stride cap free next heap bw v:
node_ready c tab keys nodes order pos size stride cap free next heap ->FLOOKUP(locals c)(strlit "bit")=Some(ValWord bw) ->
evaluate(function_body guestFn_htab_new_internal,c)=(Some(panSem.Return v),z) ->
exists idx nodes' cap',v=ValWord idx /\w2n idx<=cap' /\cap<=cap' /\memory z(tab+n2w 40)%w=Word nodes' /\
w2n nodes'+(cap'+1)*32<=w2n heap_limit /\((nodes',cap')=(nodes,cap) \/w2n heap<=w2n nodes').
Proof.
intros Rd Bt E;pose proof Rd as(C & T & _);unfold has_word in T.
cbn[function_body guestFn_htab_new_internal body]in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & bd & ls & rt & val & z1 & u & A & Lk & Run & Tail & ->).
destruct(nr_bind c _ _ _ _ _ _ _ _ _ _ _ vs bd ls rt Rd A Lk)as(-> & Rd').
destruct(node_post_cap _ z1 _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx & keys' & nodes' & order' & cap' & -> & Lay' & Le & Arr).
pose proof Lay' as(Ar' & Ix & _ & _ & _ & _ & _ & _ & _ & S40 & _ & _).
set(s1:=set_var(strlit "n")(ValWord idx)(set_locals(locals c)z1))in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(vn & u2 & Evn & Run2 & Zu).
assert(Ts1:FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab))by(unfold s1;lk;exact T).
pose proof(tab_ld s1 tab _ vn Ts1 Evn)as Vn;change(memory s1)with(memory z1)in Vn;unfold leaf_table_slot,gas_cell in S40;rewrite(proj2 S40)in Vn;subst vn.
set(s2:=set_var(strlit "nodes")(Val(Word nodes'))s1)in Run2.
assert(Ln:FLOOKUP(locals s2)(strlit "nodes")=Some(ValWord nodes'))by(unfold s2;lk;reflexivity).
assert(Li:FLOOKUP(locals s2)(strlit "n")=Some(ValWord idx))by(unfold s2,s1;lk;reflexivity).
assert(Lb:FLOOKUP(locals s2)(strlit "bit")=Some(ValWord bw))by(unfold s2,s1;lk;exact Bt).
pose proof Ar' as(_ & NR & OrderFit).
destruct(seq_store_ret _ _ _ _ _ _ Run2)as(s3 & E3 & Run3).
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E3 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M3 & L3).
destruct(seq_store_ret _ _ _ _ _ _ Run3)as(s4 & E4 & Run4).
rewrite<-L3 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E4 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M4 & L4).
destruct(seq_store_ret _ _ _ _ _ _ Run4)as(s5 & E5 & Run5).
rewrite<-L4 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E5 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M5 & L5).
destruct(seq_store_ret _ _ _ _ _ _ Run5)as(s6 & E6 & Run6).
rewrite<-L5 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E6 Ln Li ltac:(exists bw;cbn[eval];exact Lb)Ar' Ix ltac:(lia)eq_refl)as(M6 & L6).
rewrite<-L6 in Ln,Li,Lb.
destruct(ret_var _ _ _ _ Run6)as(Rv & Mu);rewrite Li in Rv;injection Rv as <-.
exists idx,nodes',cap';split;[reflexivity|split;[exact Ix|split;[exact Le|split]]].
- unfold leave_local;cbn[set_locals memory];rewrite Zu;cbn[set_locals memory];rewrite Mu,M6,M5,M4,M3;exact(proj2 S40).
- split;[lia|].
destruct Arr as[Eq|(_ & Hn & _)];[left;injection Eq as _ -> _ ->;reflexivity|right;exact Hn].
Qed.
Lemma guardA {F}(s t:state 64 F) k A:
evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))A panLang.Skip,s)=(None,t) ->ends_path A=true ->
t=s /\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E Ep;split;[exact(ret_if_none s t _ A Ep E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
exact(ends_path_sound A Ep s t E).
Qed.
Lemma fd_lookup:FLOOKUP guest_table(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(function_body guestFn_htab_first_diff,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fd_entry {F}(y:state 64 F) k ex m b ls rt:code y=guest_table ->
Qz81.entry_call y(strlit "htab_first_diff")[Var Local k;ex;Var Local m]b ls rt ->
b=function_body guestFn_htab_first_diff /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "key_len")=FLOOKUP(locals y)m.
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,fd_lookup in Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval y(Var Local k))as[v0|];[|discriminate Args];destruct(eval y ex)as[v1|];[|discriminate Args];
destruct(eval y(Var Local m))as[v2|]eqn:E2;[|discriminate Args];cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;cbn[eval]in E2;rewrite E2;reflexivity].
Qed.
Lemma ni_lookup:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ni_entry {F}(y:state 64 F) b ls rt:code y=guest_table ->
Qz81.entry_call y(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]b ls rt ->
b=function_body guestFn_htab_new_internal /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "bit")=FLOOKUP(locals y)(strlit "d") /\
FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,ni_lookup in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "d"))as[v1|];[|discriminate Args];
cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Lemma assign_eval {F}(s t:state 64 F) k ex:evaluate(Assign Local k ex,s)=(None,t) ->exists v,eval s ex=Some v /\t=set_var k v s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;exists v;split;reflexivity.
Qed.
Definition not_store(q:prog 64):bool:=match q with panLang.Store _ _=>false |_=>true end.
Lemma no_store_reach {F} t(s:state 64 F) de dv y:forallb not_store(subs t)=true ->lreach t s(panLang.Store de dv)y ->False.
Proof. intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;discriminate K. Qed.
Lemma node_miss {F}(s:state 64 F) jk nodes0 nodes' j c cap0 cap'(a dst hp:word 64):
FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes') ->FLOOKUP(locals s)jk=Some(ValWord j) ->w2n j<=cap' ->
eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local jk;panLang.Const(n2w 32)];panLang.Const(n2w c)])=Some(ValWord dst) ->c<=24 ->
w2n nodes'+(cap'+1)*32<=w2n heap_limit ->(w2n a+8<=w2n hp \/ w2n heap_limit<=w2n a) ->
((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/w2n hp<=w2n nodes') ->a<>dst.
Proof.
intros Hn Hj J D C Fit Ah Cs;rewrite(node_addr s _ _ nodes' j _ dst Hn Hj D).
assert(Cw:w2n(n2w c:word 64)<=24)by(rewrite w2n_n2w,N.mod_small;[exact C|change(dimword 64)with 18446744073709551616;lia]).
pose proof(w2n_lt heap_limit)as Limit;destruct Ah as[Ah|Above].
2:{ intro Eq;apply(f_equal w2n)in Eq;rewrite bounded_node_field with(cap:=cap')in Eq by lia;lia. }
destruct(node_dst_apart a nodes0 nodes' j(n2w c)cap0 cap'(w2n hp)ltac:(lia) J Cw Ah Cs)as[Lo|Hi];intro Q;subst a;lia.
Qed.
Lemma s1_addr {F}(s:state 64 F) tab ns i dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord i) ->
memaddrs s(tab+n2w 40)%w ->memory s(tab+n2w 40)%w=Word ns ->
eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])=Some(ValWord dst) ->
dst=node_field_word ns i(n2w 8).
Proof.
intros Lt Li Dm Mm E;cbn[eval extra.OPT_MMAP]in E;rewrite Lt,Li in E;cbn in E.
rewrite(proj1 WORD_ADD_0)in E;unfold mem_load,mem_load_f in E;cbn in E.
destruct(classical_dec _)as[_|N];[|contradiction].
rewrite Mm in E;cbn in E;injection E as <-;unfold node_field_word;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma ordered_transfer {F}(s t:state 64 F) nodes bits live tag:memory t=memory s ->memaddrs t=memaddrs s ->
ordered_nodes s nodes bits live tag ->ordered_nodes t nodes bits live tag.
Proof. intros M D;unfold ordered_nodes,valid_field,node_link;rewrite M,D;exact id. Qed.
Lemma wp_keep {F}(s t:state 64 F) k:evaluate(insert_loop,s)=(None,t) ->walk_preserves k insert_loop=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k /\state_frame t=state_frame s.
Proof.
intros E W;destruct(walk_preserves_sound k insert_loop W s t None E)as(Obs & _);specialize(Obs I).
unfold walk_observation in Obs;split;[exact(f_equal snd Obs)|exact(f_equal fst Obs)].
Qed.
Ltac nfin L Ln Lj J D Fit Ah Cs:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);exact(node_miss _ _ _ _ _ _ _ _ _ _ _ Ln Lj J D ltac:(lia)Fit Ah Cs).
Theorem set_sites {F}(e x:state 64 F) hp r(a:word 64) de dv dst:
set_ready e hp r ->sok(params(strlit "htab_set"))e ->(w2n a+8<=w2n hp \/ w2n heap_limit<=w2n a) ->
arrays_apart a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r)) ->
lreach(function_body guestFn_htab_set)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->a<>dst.
Proof.
intros Sr So Ah Ap L Hd D.
pose proof Sr as(M & T & Hpe & _ & _ & Kw & _ & Ct);unfold has_word in T.
destruct(set_node_ready e hp r Sr)as(pos & next & live0 & slots & Rd & Pool & Bal & Nx & C2 & Sbb & Al & S8).
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv & Lv & Sv);destruct(shape_one _ Sv)as(value & ->).
assert(Ce:code e=guest_table)by exact(proj1 M).
set(tab:=table_address r)in *;set(ar:=table_arrays_at r)in *.
unfold reusable_table_contents in Ct;cbv zeta in Ct.
destruct Ct as(_ & _ & _ & _ & _ & cur & next1 & live & slots1 & _ & _ & _ & _ & _ & _ & Cases).
set(ns:=array_nodes ar)in *;set(ord:=array_order ar)in *;set(cap:=array_capacity ar)in *.
set(size:=table_bytes r)in *.
cbn[function_body guestFn_htab_set body]in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v1 & Ev1 & _ & L)];[discriminate E0|].
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & _ & _ & L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd1 & ls1 & rt1 & val1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(ro_call_frame e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1 & G1 & D1 & C1).
destruct(fl_entry e2 _ _ _ _ Ce En1)as(-> & Tl).
set(c1:=set_locals ls1(dec_clock e2))in *.
assert(Tc1:has_word c1(strlit "t")tab)by(unfold has_word;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[discriminate E0|].
set(x2:=set_var(strlit "keys")v3 x1)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdx & lsx & rtx & vx & zx & _ & _ & _ & _ & L)];[discriminate E0|].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
destruct(guardA _ _ _ _ E3 ltac:(vm_compute;reflexivity))as(-> & NZ).
destruct Cases as[(_ & Rk & _)|(Pos & root & tag & RI)].
{ pose proof(empty_leaf_search c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x2,x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR & _ & _);destruct IR as(Ar & Cc & S0 & S24 & S40 & S48 & S56 & Tree & Index).
pose proof Tree as(O & Vr & B & Lf).
destruct(lookup_terminal_result c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i & -> & Li & Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x2,x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Ib:w2n i<=cap)by exact(B i Li).
assert(Lt2:FLOOKUP(locals x2)(strlit "t")=Some(ValWord tab))by(unfold x2,x1,e2;lk;exact T).
assert(Li2:FLOOKUP(locals x2)(strlit "leaf")=Some(ValWord i))by(unfold x2,x1;lk;reflexivity).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd4 & ls4 & rt4 & val4 & z4 & En4 & Run4 & _ & _ & L)];[discriminate E0|].
assert(C2x:code x2=guest_table)by exact(eq_trans C1 Ce).
destruct(ro_call_frame x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C2x En4 Run4)as(M4 & G4 & D4 & C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4;lk;exact Lt2).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4;lk;exact Li2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[discriminate E0| |nostore L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
unfold leaf_table_slot,gas_cell in S40.
assert(Dm:memaddrs x4(tab+n2w 40)%w)by(rewrite Dx4;exact(proj1 S40)).
assert(Mm:memory x4(tab+n2w 40)%w=Word ns)by(rewrite Mx4;exact(proj2 S40)).
rewrite(s1_addr x4 tab ns i dst Lt4 Li4 Dm Mm D).
apply(arrays_miss tab ns ord cap a _ Ar Ap);left;exists i,8;split;[exact Ib|split;[lia|reflexivity]]. }
assert(X5:x5=x4).
{ refine(ret_if_none x4 x5 _(Seq(panLang.Store(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);
Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])(Var Local(strlit "value")))(panLang.Return(panLang.Const(n2w 0))))eq_refl E5). }
subst x5.
assert(V1:v1=ValWord(n2w size)).
{ pose proof(tab_ld e tab _ v1 T Ev1)as V;unfold leaf_table_slot,gas_cell in S0;rewrite(proj2 S0)in V;exact V. }
subst v1.
assert(Sz:size<=60)by(destruct Kw as[[H|[H|[H|H]]]|H];rewrite H;lia).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd6 & ls6 & rt6 & val6 & z6 & En6 & Run6 & _ & _ & L)];[discriminate E0|].
assert(C4x:code x4=guest_table)by exact(eq_trans C4 C2x).
destruct(ro_call_frame x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4x En6 Run6)as(M6 & G6 & D6 & C6).
destruct(fd_entry x4 _ _ _ _ _ _ C4x En6)as(-> & Kl).
assert(Kl4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size)))by(unfold x4,x2,x1,e2;lk;reflexivity).
destruct(first_difference_result _ z6 size val6(eq_trans Kl Kl4)ltac:(change(dimword 64)with 18446744073709551616;lia)Run6)as(dw & -> & Dw).
set(x6:=set_var(strlit "d")(ValWord dw)(set_locals(locals x4)z6))in L.
assert(Mx6:memory x6=memory e)by exact(eq_trans M6 Mx4).
assert(Dx6:memaddrs x6=memaddrs e)by exact(eq_trans D6 Dx4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & Ev7 & _ & L)];[discriminate E0|].
pose proof(tab_ld x6 tab _ v7 Lt6 Ev7)as V7;rewrite Mx6 in V7;unfold leaf_table_slot,gas_cell in S40;rewrite(proj2 S40)in V7;subst v7.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v8 & Ev8 & _ & L)];[discriminate E0|].
cbn in Ev8;injection Ev8 as <-.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v9 & Ev9 & _ & L)];[discriminate E0|].
assert(Lt8:FLOOKUP(locals(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))(strlit "t")=Some(ValWord tab))
by(lk;exact Lt6).
pose proof(tab_ld _ tab _ v9 Lt8 Ev9)as V9;change(memory(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))with(memory x6)in V9.
rewrite Mx6 in V9;unfold leaf_table_slot,gas_cell in S56;rewrite(proj2 S56)in V9;subst v9.
set(xl:=set_var(strlit "n")(Val(Word root))(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xw & Ew & L)]];[discriminate E0| |].
{ exfalso;refine(no_store_reach _ _ _ _ _ _ L);vm_compute;reflexivity. }
assert(Ew':evaluate(insert_loop,xl)=(None,xw))by(rewrite<-Ew;f_equal;f_equal;vm_compute;reflexivity).
assert(Mxl:memory xl=memory e)by exact Mx6.
assert(Dxl:memaddrs xl=memaddrs e)by exact Dx6.
pose proof(ordered_transfer e xl ns _ live tag Mxl Dxl O)as Oxl.
assert(Bits:w2n dw<=w2n(n2w size*n2w 8:word 64)).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Lnl:has_word xl(strlit "nodes")ns)by(unfold has_word,xl;lk;reflexivity).
assert(Ldl:has_word xl(strlit "d")dw)by(unfold has_word,xl,x6;lk;reflexivity).
assert(W0:walk_positions xl live).
{ exists root,(n2w 0);unfold has_word,xl;lk;split;[reflexivity|split;[exact Vr|split;[reflexivity|left;reflexivity]]]. }
destruct(insertion_walk_positions xl xw ns _ live tag dw Oxl Lnl Ldl Bits W0 Ew')as(nw & pw & Lnw & Lvn & Lpw & Lvp).
destruct(wp_keep xl xw(strlit "t")Ew' ltac:(vm_compute;reflexivity))as(Ktw & Fr).
assert(Mw:memory xw=memory e)by(rewrite<-Mxl;exact(f_equal(@memory 64 F)Fr)).
assert(Dw':memaddrs xw=memaddrs e)by(rewrite<-Dxl;exact(f_equal(@memaddrs 64 F)Fr)).
assert(Cxw:code xw=guest_table)by exact(eq_trans(f_equal(@code 64 F)Fr)(eq_trans C6 C4x)).
assert(Gw:FLOOKUP(globals xw)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr")).
{ assert(Gq:globals xw=globals xl)by exact(f_equal(@globals 64 F)Fr);rewrite Gq;change(FLOOKUP(globals z6)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G6.
change(FLOOKUP(globals z4)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G4;exact G1. }
assert(Ttw:FLOOKUP(locals xw)(strlit "t")=Some(ValWord tab))by(rewrite Ktw;unfold xl,x6;lk;exact Lt4).
assert(Vxw:FLOOKUP(locals xw)(strlit "value")=Some(Val value)).
{ rewrite(proj1(wp_keep xl xw(strlit "value")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6,x4,x2,x1,e2;lk;exact Lv. }
assert(Dxw:FLOOKUP(locals xw)(strlit "d")=Some(ValWord dw)).
{ rewrite(proj1(wp_keep xl xw(strlit "d")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6;lk;reflexivity. }
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdl & lsl & rtl & vall & zl & Enl & Runl & _ & _ & L)];[discriminate E0|].
destruct(leaf_value_arg xw bdl lsl rtl Cxw Enl)as(-> & Vl & Tlx).
set(cl:=set_locals lsl(dec_clock xw))in *.
assert(Tcl:has_word cl(strlit "t")tab)by(unfold has_word;rewrite Tlx;exact Ttw).
pose proof(node_ready_transfer e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cxw(eq_sym Ce))Mw Dw' Gw Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cxw|change(memaddrs xw=ordinaryDomain);rewrite Dw';exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vxw).
pose proof(pool_transfer e cl _ _ _ _ _ Pool Mw Dw')as Poolcl.
set(xnl:=set_var(strlit "nl")vall(set_locals(locals xw)zl))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdn & lsn & rtn & valn & zn & Enn & Runn & _ & _ & L)];[discriminate E0|].
assert(Cz:code zl=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cxw).
destruct(ni_entry xnl bdn lsn rtn Cz Enn)as(-> & Bit & Tn).
set(c3:=set_locals lsn(dec_clock xnl))in *.
assert(Tc3:has_word c3(strlit "t")tab)by(unfold has_word;rewrite Tn;unfold xnl;lk;exact Ttw).
destruct(leaf_post_ready cl zl r hp pos next live0 slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sbb Al S8 Runl c3 Cz eq_refl eq_refl eq_refl Tc3)
as((nlw & -> & Nlb) & pos' & free' & next' & Rd3).
assert(Bit':FLOOKUP(locals c3)(strlit "bit")=Some(ValWord dw))by(rewrite Bit;unfold xnl;lk;exact Dxw).
destruct(int_post c3 zn tab _ _ _ _ _ _ _ _ _ hp dw valn Rd3 Bit' Runn)as(idx & nodes' & cap' & -> & Ixb & Le & M40 & Fit' & Cs0).
change(array_capacity(table_arrays_at r))with cap in Le,Nlb,Cs0.
set(xni:=set_var(strlit "ni")(ValWord idx)(set_locals(locals xnl)zn))in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xa & Ea & L)]];[discriminate E0|nostore L|].
destruct(assign_eval _ _ _ _ Ea)as(va & Eva & ->).
assert(Ltni:FLOOKUP(locals xni)(strlit "t")=Some(ValWord tab))by(unfold xni,xnl;lk;exact Ttw).
pose proof(tab_ld xni tab _ va Ltni Eva)as Va;change(memory xni)with(memory zn)in Va;rewrite M40 in Va;subst va.
set(xa:=set_var(strlit "nodes")(Val(Word nodes'))xni)in L.
assert(Ln:FLOOKUP(locals xa)(strlit "nodes")=Some(ValWord nodes'))by(unfold xa;lk;reflexivity).
assert(Lni:FLOOKUP(locals xa)(strlit "ni")=Some(ValWord idx))by(unfold xa,xni;lk;reflexivity).
assert(Lnlf:FLOOKUP(locals xa)(strlit "nl")=Some(ValWord nlw))by(unfold xa,xni,xnl;lk;reflexivity).
assert(Lnn:FLOOKUP(locals xa)(strlit "n")=Some(ValWord nw))by(unfold xa,xni,xnl;lk;exact Lnw).
assert(Lpp:FLOOKUP(locals xa)(strlit "p")=Some(ValWord pw))by(unfold xa,xni,xnl;lk;exact Lpw).
assert(Jn:w2n nw<=cap')by(pose proof(B nw Lvn);lia).
assert(Jp:w2n pw<=cap')by(destruct Lvp as[->|Lv'];[rewrite w2n_n2w;cbn;lia|pose proof(B pw Lv');lia]).
assert(Jl:w2n nlw<=cap')by lia.
assert(Cs:(nodes',cap')=(ns,cap) /\(w2n a+8<=w2n ns \/w2n ns+(cap+1)*32<=w2n a) \/w2n hp<=w2n nodes').
{ destruct Cs0 as[Eq|H];[left;split;[exact Eq|exact(proj1 Ap)]|right;exact H]. }
clear -L Hd D Ln Lni Lnlf Lnn Lpp Ixb Jn Jp Jl Fit' Ah Cs.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y1 & E1 & L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E1)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y2 & E2 & L)]];[discriminate E0|nfin L Ln Lnlf Jl D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E2)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y3 & E3 & L)]];[discriminate E0|nfin L Ln Lnn Jn D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E3)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y4 & E4 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));
(apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y5 & E5 & L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|];
destruct(store_locals _ _ _ _ E5)as(Q & _ & _);rewrite<-Q in Ln,Lni;nfin L Ln Lni Ixb D Fit' Ah Cs). }
rewrite<-(kl _ _(strlit "nodes")_ E4 ltac:(vm_compute;reflexivity))in Ln.
rewrite<-(kl _ _(strlit "ni")_ E4 ltac:(vm_compute;reflexivity))in Lni.
rewrite<-(kl _ _(strlit "p")_ E4 ltac:(vm_compute;reflexivity))in Lpp.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y6 & E6 & L)]];[discriminate E0| |nostore L].
apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[hdr_bad L Hd|].
apply lreach_if_inv in L;destruct L as[[E0 _]|(w' & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w'=n2w 0)));
nfin L Ln Lpp Jp D Fit' Ah Cs.
Qed.

(* The ten htab_set array stores: leaf.8 on the exists path, then the relinking stores after both allocations. *)
Example set_shape:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_set"))(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hs_lookup:FLOOKUP guest_table(strlit "htab_set")=Some(params(strlit "htab_set"),(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1d4a.

Module Qz1d4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz2f2 Qz197 Qz332 Qz44d Qz454 Qz453 Qz44a Qz450 Qz23 Qz318 Qz1e Qz18 Qz5 Qz3 Qz81 Qze1 Qz31e Qz1d1a Qz6a4 Qzc06 Qze96 Qzc08 Qze97 Qz19d2 Qz1270 Qz1d4a Qz123d Qz1 Qz101e Qz2ac Qz1218 Qz5ad.
Open Scope N_scope.
Local Opaque evaluate.

Definition constructor_binding (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_new")|_=>false end.
Example constructor_heap_checks:
forallb(excluded_entry constructor_binding Qz332.writer_family)(functions guestAst)=true /\
forallb(excluded_entry constructor_binding init_only)(functions guestAst)=true /\
excludes_site constructor_binding init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_authorization_constructor input ctxt s0 k name q s body ls rt rv fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (DecCall name One(strlit "htab_new")authorization_table_args q)s ->
Qz81.entry_call s(strlit "htab_new")authorization_table_args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
exists tab stop,rv=ValWord tab /\sourceBase<=w2n tab /\created_table fin tab stop 20 24.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W & I & B).
destruct(source_heap_region start s constructor_binding (DecCall name One(strlit "htab_new")authorization_table_args q) M(declaration_base _ _ _ D) W I eq_refl eq_refl B eq_refl At)
as(tab & Ptr & Base & High & Align).
destruct(authorization_table_entry _ _ _ _ (proj1 Ms) Enter)as(-> & K & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(Id & stop & New).
exists tab,stop;auto.
Qed.

Lemma authorization_table_setter {F}(s:state 64 F) name key value tab lo b ls rt:
mapped s ->sourceBase<=w2n tab ->has_word s name tab ->table_state s lo tab 20 24 ->
Qz81.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat (strlit "t")(Var Local name)
(proj1 M) Enter hs_lookup eq_refl eq_refl)as(t & _ & Arg & T).
change(FLOOKUP(locals s)name=Some(ValWord t))in Arg;rewrite Tab in Arg;injection Arg as <-.
destruct New
as(hp & a & Ptr & _ & Lim & Contents & _).
exists hp,({|table_address:=tab;table_bytes:=20;table_lanes:=3;table_arrays_at:=a|}).
split;[exact M|split;[exact T|split;[exact Ptr|split;[exact Lim|]]]].
split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|]]].
apply(fresh_contents_reusable (set_locals ls(dec_clock s))hp tab 20 24 a).
exact(table_contents_frame s _ hp hp tab 20 24 3 a Contents (N.le_refl _) (access_key_width _ (or_introl eq_refl)) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma fresh_authorization_setter {F}(s:state 64 F) name key value tab stop b ls rt:
mapped s ->sourceBase<=w2n tab ->has_word s name tab ->created_table s tab stop 20 24 ->
Qz81.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
apply(authorization_table_setter s name key value tab (n2w 0) b ls rt M Base Tab);[|exact Enter].
apply(created_state s (n2w 0)tab stop 20 24 New).
change(24<=w2n tab);change(2701131776<=w2n tab)in Base;lia.
Qed.
End Qz1d4b.

Module Qz1d4c.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz1d1a Qz48f Qz491 Qze01.
Import Qz1c7 Qze50 Qz31e Qz1d1b Qzab0 Qzef Qz323.
Import asm.
Import panLang.
Local Opaque evaluate guest_table.
Definition written_tail:prog 64:=match deleg_body with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition authorization_msg:exp 64:=panLang.Load One(Op Add[Var Global(strlit "ev");Const(n2w 112)]).
Definition authorization_read off:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w off)]).
Example written_prefix_shape:deleg_body=
Dec(strlit "msg")One authorization_msg (Dec(strlit "te")One(authorization_read 8)
(Dec(strlit "benv")One(authorization_read 0)(DecCall(strlit "written") One(strlit "htab_new")authorization_table_args written_tail))).
Proof. reflexivity. Qed.
Local Opaque written_tail.

Lemma finished_word_decl {F} root (start s t:state 64 F) key e q raised ret:
reached root start (Dec key One e q)s ->evaluate(Dec key One e q,s)=(preparation_outcome raised ret,t) ->
exists w u,eval s e=Some(ValWord w) /\reached root start q(set_var key(ValWord w)s) /\
evaluate(q,set_var key(ValWord w)s)=(preparation_outcome raised ret,u) /\state_frame t=state_frame u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[x|]eqn:X in E;[|destruct raised;discriminate].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|destruct raised;discriminate].
destruct(shaped_one x(eq_sym Sh))as(w & ->).
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists w,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.

Theorem authorization_written_prefix {F} root (start s t:state 64 F) raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists hp stop next last te ben,heap_ptr_at s hp /\has_word next(strlit "written")hp /\
created_table next hp stop 20 24 /\scan next /\reached root start written_tail next /\
evaluate(written_tail,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\memaddrs next=memaddrs s /\be next=be s /\gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word next(strlit "msg")msg /\has_word next(strlit "te")te /\has_word next(strlit "benv")ben /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Msg At Run;rewrite written_prefix_shape in At,Run.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At Run)as(m & u & V & At1 & R1 & F1).
rewrite Msg in V;injection V as <-.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(te & v & ReadTe & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(ben & w & ReadBen & At3 & R3 & F3).
destruct(frame_operand_cell _ _ _ _ ReadTe)as(m & Local & Te).
unfold has_word in Local;cbn[set_var set_locals locals]in Local;rewrite FLOOKUP_UPDATE in Local;injection Local as <-.
destruct(frame_operand_cell _ _ _ _ ReadBen)as(m & Local & Ben).
unfold has_word in Local;cbn[set_var set_locals locals]in Local;rewrite !FLOOKUP_UPDATE in Local;injection Local as <-.
match type of R3 with evaluate(_,?x)=_=>set(caller:=x)in * end.
assert(Gc:scan caller)by(exact(registered_scan_same_data s caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M eq_refl eq_refl eq_refl eq_refl Own Gr)).
destruct(authorization_table_binding root start caller w _ written_tail raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
M Gc Own At3 R3)as(hp & stop & next & last & Ptr & Written & New & G & Vis & End & F4 & Names & Loc & Keep).
exists hp,stop,next,last,te,ben;split;[exact Ptr|split;[exact Written|split;[exact New|split;[exact G|split;[exact Vis|split;[exact End|]]]]]].
split;[now rewrite F1,F2,F3,F4|split;[exact Names|]].
pose proof(reached_domain _ _ _ _ Vis)as Dom;pose proof(reached_domain _ _ _ _ At)as D0.
pose proof(reached_byte_order _ _ _ _ Vis)as Byte;pose proof(reached_byte_order _ _ _ _ At)as B0.
split;[congruence|split;[congruence|split;[exact Te|split;[exact Ben|]]]].
repeat split;try exact Keep;unfold has_word;rewrite Loc by discriminate;unfold caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1d4c.

Module Qz1d4d.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz1d1a Qz48f Qz491 Qze01.
Import Qz31e Qz1d1b Qzab0 Qzef Qz323.
Import asm.
Import panLang.
Import Qzf7 Qz1d4c Qz1d19 Qz48e Qzde Qz66f Qz672 Qz1c6.
Local Opaque evaluate guest_table.
Definition sender_read:exp 64:=panLang.Load One(Op Add[Var Local(strlit "te");Const(n2w 0)]).
Definition after_sender_insert:prog 64:=match written_tail with Seq _ q=>q|_=>Skip end.
Example written_first_site:written_tail=Seq(first_written_insert sender_read)after_sender_insert.
Proof. reflexivity. Qed.
Local Opaque after_sender_insert.
Local Example setter_safe:evm_safe_callee 12(strlit "htab_set")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma first_insert_finished {F}(s t:state 64 F) e q raised ret:
code s=guest_table ->evaluate(Seq(first_written_insert e)q,s)=(preparation_outcome raised ret,t) ->
exists u,evaluate(first_written_insert e,s)=(None,u) /\evaluate(q,u)=(preparation_outcome raised ret,t).
Proof.
intros C E;destruct raised;[|exact(returning_sequence (first_written_insert e) q s t ret eq_refl E)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(first_written_insert e,s))as[[r|]u]eqn:B;[|exists u;auto].
injection E as -> _;exfalso;exact(avoids_plain_call _ _ _ (evm_safe_callee_sound 12 _ setter_safe) s u ret C B).
Qed.

Theorem written_sender_prefix {F} root (start s t:state 64 F) raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists tab stop next last te ben,heap_ptr_at s tab /\heap_ptr_at next stop /\aligned 3 stop /\w2n tab+88<=w2n stop<=w2n heap_limit /\
has_word next(strlit "written")tab /\owned_heap_table next stop tab 20 24 (separated_segments no_segments tab 24) /\scan next /\
reached root start after_sender_insert next /\evaluate(after_sender_insert,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word next(strlit "msg")msg /\has_word next(strlit "te")te /\has_word next(strlit "benv")ben /\
forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Rd Root Run.
destruct(authorization_written_prefix root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab & stop & gate & last & te & ben & H & Written & New & G & Vis & Tail & Frame & Names & D & B & Tv & Bv & Lm & Lt & Lb & Keep).
assert(Mg:mapped gate).
{ split;[|rewrite D;exact(proj2 M)].
pose proof(reached_code _ _ _ _ Vis)as V;pose proof(reached_code _ _ _ _ Root)as R;pose proof(proj1 M);congruence. }
rewrite written_first_site in Vis,Tail.
destruct(first_insert_finished _ _ _ _ _ _ (proj1 Mg) Tail)as(next & Insert & End).
destruct(first_written_effect _ _ _ _ _ Mg Written New Insert)as(Gl & Loc & Ptr & Ready & Kept).
pose proof New as(Hp & Al & Size & _).
destruct(evaluate_invariants _ _ _ _ Insert)as(D1 & _ & B1 & _).
assert(Old:forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory next a=memory s a).
{ intros a Out;rewrite Kept by exact Out;apply Keep;lia. }
assert(Scan:scan next).
{ refine(registered_scan_message_field s next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab stop 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own H Ptr Al ltac:(lia) _ (eq_trans D1 D) (eq_trans B1 B) _).
- intros k InK;rewrite Gl;exact(Names k InK).
- intros;apply Old;tauto. }
exists tab,stop,next,last,te,ben;split;[exact H|split;[exact Ptr|split;[exact Al|split;[exact Size|]]]].
assert(Vn:reached root start after_sender_insert next)by(eapply reached_child;[exact Vis|apply seq_right_run;exact Insert]).
assert(NamesEnd:authorization_catalog_names s next)by(intros key I;rewrite Gl;exact(Names key I)).
unfold has_word in *;rewrite Loc;exact(conj Written(conj Ready(conj Scan(conj Vn(conj End(conj Frame(conj NamesEnd(conj Tv(conj Bv(conj Lm(conj Lt(conj Lb Old)))))))))))).
Qed.
End Qz1d4d.

Module Qz1d4e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Definition sender_setter(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "te") &&
(w2n off=?0) &&(w2n v=?1)
|_=>false end.
Definition sender_callees:=Eval vm_compute in fwd_iter 30(callees deleg_body).
Definition sender_member f:=existsb(fun g=>bool_decide(f=g))sender_callees.
Example sender_scope:
forallb(excluded_entry sender_setter sender_member)(functions guestAst)=true /\
forallb sender_member(callees deleg_body)=true /\
excludes_site sender_setter sender_member after_sender_insert=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma marked_delegation_lexical {F} mark (en s:state 64 F) site:
forallb(excluded_entry mark sender_member)(functions guestAst)=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->lreach deleg_body en site s.
Proof.
intros Closed C Visit Mark;destruct(first_called_scope _ _ _ _ Visit)as[R|(p & u & f & args & bd & ls & sh & L & Call & E & Path)];[exact R|].
pose proof((proj1(forallb_forall _ _))(proj1(proj2 sender_scope)) _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ L)Call))as Member.
pose proof(lreach_code _ _ _ _ C L)as Cu.
pose proof(excluded_reach mark sender_member Closed bd (set_locals ls(dec_clock u)) _ _ Cu
(excluded_body mark sender_member Closed _ _ _ _ _ _ Cu E Member)Path)as Off;congruence.
Qed.

Lemma reached_written_table input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->lreach deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
exists gate tab stop,sourceBase<=w2n tab /\has_word gate(strlit "written")tab /\created_table gate tab stop 20 24 /\
lreach deleg_body en written_tail gate /\lreach written_tail gate site s.
Proof.
intros D start Root R Here.
pose proof(lr0 deleg_body en)as P.
rewrite written_prefix_shape in R.
change(lreach deleg_body en (Dec (strlit "msg") One authorization_msg
(Dec(strlit "te")One(authorization_read 8)(Dec(strlit "benv")One(authorization_read 0)
(DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)))) en)in P.
do 3 (adv P R Here).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(cb & cl & cr & created_value & fin & NewEntry & Run & _ & P1 & R1)];[notsite Here|].
destruct(initialized_authorization_constructor input ctxt s0 k _ _ _ _ _ _ _ _ D
(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P)) NewEntry Run)as(tab & stop & -> & Base & New).
lazymatch type of R1 with lreach _ ?gate _ _=>exists gate,tab,stop end;split;[exact Base|split;[apply cont_here|split;[exact New|exact(conj P1 R1)]]].
Qed.

Theorem sender_setter_ready input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->reached deleg_body en site s ->sender_setter site=true ->
calls_here site(strlit "htab_set")xs ->Qz81.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct sender_scope as(Closed & Children & Tail).
destruct(reached_written_table input ctxt s0 k en site s xs D Root
(marked_delegation_lexical sender_setter en s site Closed(proj1 Me)Visit Mark)Here)
as(gate & tab & stop & Base & Written & New & P1 & R1).
rewrite written_first_site in P1,R1.
destruct(tseq _ _ _ _ _ _ _ P1 R1)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[discriminate Mark| |].
2:{ pose proof(excluded_reach sender_setter sender_member Closed _ _ _ _ (lreach_code _ _ _ _ (proj1 Me)P2)Tail(lreach_reached _ _ _ _ R2));congruence. }
destruct(lreach_first _ _ _ _ At)as[(-> & ->)|(p & u & L & _)];[|inversion L].
destruct Here as[_ <-].
eapply fresh_authorization_setter;[exact Ms|exact Base|exact Written|exact New|exact Enter].
Qed.
End Qz1d4e.

Module Qz1d4f.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz1d1a Qz48f Qz491 Qze01.
Import Qz31e Qz1d1b Qzab0 Qzef Qz323.
Import asm.
Import panLang.
Import Qzf7 Qz1d4c Qz1d19 Qz48e Qzde Qz66f Qz672 Qz1c6.
Import extra.
Import Qz1d1c Qz1d4d Qz19d2 Qz5ad.
Local Opaque evaluate guest_table.
Definition recipient_read:=authorization_read 32.
Definition recipient_guard:exp 64:=Cmp asm.Equal (Var Local(strlit "vz"))(Const(n2w 0)).
Definition optional_recipient:=If recipient_guard (first_written_insert recipient_read) Skip.
Definition before_set_for:=match after_sender_insert with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Definition value_args:=match after_sender_insert with DecCall _ _ _ args _=>args|_=>[] end.
Example recipient_prefix_shape:after_sender_insert=
DecCall(strlit "vz") One(strlit "u256_is_zero")value_args(Seq optional_recipient before_set_for).
Proof. reflexivity. Qed.
Local Opaque before_set_for value_args.
Definition written_frame {F}(s t:state 64 F) (tab:word 64):=
authorization_catalog_names s t /\memaddrs t=memaddrs s /\be t=be s /\
(exists hp top,heap_ptr_at s hp /\heap_ptr_at t top /\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/w2n heap_limit<=w2n a ->memory t a=memory s a.
Lemma auth_state_frame {F}(s t:state 64 F) tab:
auth_table_state s tab ->sourceBase<=w2n tab ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->exists top,heap_ptr_at t top /\aligned 3 top /\w2n h<=w2n top<=w2n heap_limit /\
forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->auth_table_state t tab.
Proof.
intros(h & ar & H & A & Max & Ct & Sep) Base D B Move;destruct(Move h H)as(top & Ptr & Al & Size & Keep).
exists top,ar;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|split;[|exact Sep]]]].
refine(table_contents_frame s t h top tab 20 24 3 ar Ct (proj1 Size) (access_key_width _ (or_introl eq_refl)) eq_refl D B _).
intros b n a Seg In;apply Keep;pose proof(table_contents_segments s h tab 20 24 ar Ct Base ltac:(lia) b n Seg)as(_ & _ & Bound).
unfold contained_word in In;lia.
Qed.
Lemma finished_optional_recipient {F} root(start s t:state 64 F) raised ret tab ptr:
mapped s ->auth_table_state s tab ->has_word s(strlit "written")tab ->(forall v,eval s recipient_read=Some v ->v=ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
reached root start (Seq optional_recipient before_set_for)s ->
evaluate(Seq optional_recipient before_set_for,s)=(preparation_outcome raised ret,t) ->
exists v,reached root start before_set_for v /\evaluate(before_set_for,v)=(preparation_outcome raised ret,t) /\
locals v=locals s /\auth_table_state v tab /\written_frame s v tab.
Proof.
intros M State W Read Base Fit At E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(optional_recipient,s))as[[r|]v]eqn:Opt.
{ injection E as -> _;destruct raised.
- exfalso;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate Opt;destruct(negb _);[|rewrite evaluate_eqn in Opt;discriminate Opt].
exact(avoids_plain_call (strlit "htab_set") [Var Local(strlit "written");recipient_read;Const(n2w 1)] None
(evm_safe_callee_sound 12 (strlit "htab_set") ltac:(vm_compute;reflexivity)) s v ret (proj1 M) Opt).
- exfalso;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _);[exact(frame_statement_exit (first_written_insert recipient_read) eq_refl s v ret Opt)|rewrite evaluate_eqn in Opt;discriminate]. }
exists v;split;[eapply reached_child;[exact At|apply seq_right_run;exact Opt]|split;[exact E|]].
unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt;destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- assert(Key:eval s recipient_read=Some(ValWord ptr)).
{ destruct(Qz8f.ordinary_call_exit _ _ _ _ _ Opt Logic.I)as(vs & p & ls & rt & rv & mid & Args & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");recipient_read;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s recipient_read)as[a|]eqn:R in Args;[rewrite(Read a R)in R;exact R|discriminate Args]. }
destruct(authorization_table_insert s v tab ptr _ M W Key Base Fit State Opt)as(Sv & G & L & Grow & Keep).
destruct(evaluate_invariants _ _ _ _ Opt)as(D & _ & B & _);exact(conj L(conj Sv(conj G(conj D(conj B(conj Grow Keep)))))).
- rewrite evaluate_eqn in Opt;injection Opt as <-;split;[reflexivity|split;[exact State|]].
destruct State as(h & ar & H & _);split;[intros k In;reflexivity|split;[reflexivity|split;[reflexivity|split;[exists h,h;auto using N.le_refl|intros;reflexivity]]]].
Qed.
End Qz1d4f.

Module Qz1d50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Definition recipient_setter(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "msg") &&
(w2n off=?32) &&(w2n v=?1)
|_=>false end.
Example recipient_scope:
forallb(excluded_entry recipient_setter sender_member)(functions guestAst)=true /\
excludes_site recipient_setter sender_member before_set_for=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem recipient_setter_ready input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->reached deleg_body en site s ->recipient_setter site=true ->
calls_here site(strlit "htab_set")xs ->Qz81.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct recipient_scope as(Closed & Tail).
destruct(reached_written_table input ctxt s0 k en site s xs D Root
(marked_delegation_lexical recipient_setter en s site Closed(proj1 Me)Visit Mark)Here)
as(gate & tab & stop & Base & Written & New & P & R).
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[discriminate Mark| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> & _)|(? & ? & L & _)];[discriminate Mark|inversion L]. }
destruct(first_written_effect _ _ _ _ _ Mg Written New Run1)as(_ & Loc & Ptr & Owned & _).
pose proof New as(_ & Al & Size & _).
pose proof(owned_auth_state z tab stop Ptr Al (proj2 Size) Base Owned)as State.
pose proof(mapped_preserved _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(rd & rl & rr & rv & mid & Call & Read & _ & P3 & R3)];[discriminate Mark|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in *.
destruct Call as(vs & Args & Look & _);rewrite(proj1 Mz)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (proj1 Mz) Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:heap_ptr_at cond stop)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
assert(Sc:auth_table_state cond tab).
{ apply(auth_state_frame z cond tab State Base Dom Byte).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:has_word cond(strlit "written")tab).
{ unfold cond,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> & _)|[At|(u & _ & P4 & R4)]];[discriminate Mark| |].
2:{ pose proof(excluded_reach recipient_setter sender_member Closed _ _ _ _ (lreach_code _ _ _ _ (proj1 Me)P4)Tail(lreach_reached _ _ _ _ R4));congruence. }
unfold optional_recipient in At.
destruct(tif _ _ _ _ _ _ _ _ (lr0 _ _) At)as[(-> & _)|(w & _ & _ & In)];[discriminate Mark|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? & L & _)];try solve[inversion L|discriminate Mark].
destruct Here as[_ <-];eapply authorization_table_setter;[exact Ms|exact Base|exact Wc|exact Sc|exact Enter].
Qed.
End Qz1d50.

Module Qz1d51.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz1d1a Qz48f Qz491 Qze01.
Import Qz31e Qz1d1b Qzab0 Qzef Qz323.
Import asm.
Import panLang.
Import Qzf7 Qz1d4c Qz1d19 Qz48e Qzde Qz66f Qz672 Qz1c6.
Import extra.
Import Qz1d1c Qz1d4d Qz19d2 Qz5ad.
Import Qz1c7 Qze50 Qz1d4f Qz1d30 Qz4f5.
Local Opaque evaluate guest_table.
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example zero_safe:evm_safe_callee 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem before_second_table {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists tab gate last te ben,heap_ptr_at s tab /\auth_table_state gate tab /\scan gate /\written_frame s gate tab /\
reached root start before_set_for gate /\evaluate(before_set_for,gate)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word gate(strlit "written")tab /\has_word gate(strlit "msg")msg /\has_word gate(strlit "te")te /\has_word gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd (ptr & Lower & Upper & _ & Recipient) Root Run.
destruct(written_sender_prefix root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab & stop & gate & outer & te & ben & H & Hp & Al & Size & W & Ready & Sg & Visit & Tail & Frame & Names & Tv & Bv & Lm & Lt & Lb & Keep).
pose proof(proj1(proj1 Gr))as(base & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(C:code gate=guest_table)by(rewrite(reached_code _ _ _ _ Visit),<-(reached_code _ _ _ _ Root);exact(proj1 M)).
assert(D:memaddrs gate=memaddrs s)by(rewrite(reached_domain _ _ _ _ Visit),(reached_domain _ _ _ _ Root);reflexivity).
assert(B:be gate=be s)by(rewrite(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(owned_auth_state gate tab stop Hp Al (proj2 Size) ltac:(lia) Ready)as State.
rewrite recipient_prefix_shape in Visit,Tail.
destruct(finished_bind_to_frame raised root start gate outer (strlit "vz") One _ _ _ ret C
(evm_safe_callee_sound 2 _ zero_safe) Visit Tail)as(vs & p & ls & rt & val & mid & last & Args & Look & Call & E & Next & RunIf & Finish).
set(v:=set_var(strlit "vz")val(set_locals(locals gate)mid))in *.
rewrite C in Look.
pose proof(arithmetic_reader_sound 2 _ zero_reader vs p ls rt Look (set_locals ls(dec_clock gate))mid _ C E)as Data.
assert(Mem:memory v=memory gate)by(exact(f_equal fst Data)).
assert(Gl:globals v=globals gate)by(exact(f_equal snd Data)).
destruct(evaluate_invariants _ _ _ _ E)as(Dv & _ & Bv' & _).
assert(Mv:mapped v)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C)|change(memaddrs mid=ordinaryDomain);rewrite Dv;change(memaddrs gate=ordinaryDomain);rewrite D;exact(proj2 M)]).
assert(Hv:heap_ptr_at v stop)by(unfold heap_ptr_at;rewrite Gl;exact Hp).
assert(Sv:auth_table_state v tab).
{ apply(auth_state_frame gate v tab State ltac:(lia) Dv Bv').
intros h Hh;unfold heap_ptr_at in Hp,Hh;rewrite Hp in Hh;injection Hh as <-.
exists stop;split;[exact Hv|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Loc:forall k,k<>strlit "vz" ->FLOOKUP(locals v)k=FLOOKUP(locals gate)k).
{ intros k Ne;unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Msg:has_word v(strlit "msg")msg)by(unfold has_word;rewrite Loc by discriminate;exact Lm).
assert(Wv:has_word v(strlit "written")tab)by(unfold has_word;rewrite Loc by discriminate;exact W).
assert(Rv:forall z,eval v recipient_read=Some z ->z=ValWord ptr).
{ change(forall z,eval v(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some z ->z=ValWord ptr).
intros z E0;change(match eval v(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs v)(memory v)(structs v)|_=>None end=Some z)in E0.
rewrite(increment_eval _ _ _ _ Msg)in E0;cbn[mem_load mem_load_f]in E0.
cbn[ValWord]in E0;destruct(classical_dec _)in E0;try discriminate E0.
unfold gas_cell in Recipient;rewrite Mem,Keep in E0 by(left;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia).
rewrite Recipient in E0;injection E0 as <-;reflexivity. }
destruct(finished_optional_recipient root start v last raised ret tab ptr Mv Sv Wv Rv Lower ltac:(lia) Next RunIf)
as(z & At & End & Lz & Sz & Gz & Dz & Bz & (hv & hz & Pv & Pz & Growth) & Kept).
unfold heap_ptr_at in Hv,Pv;rewrite Hv in Pv;injection Pv as <-.
pose proof Sz as(h & ar & Ph & Az & Hz & _);unfold heap_ptr_at in Ph,Pz;rewrite Pz in Ph;injection Ph as <-.
assert(Old:forall a,w2n a+8<=w2n tab \/ w2n heap_limit<=w2n a ->memory z a=memory s a).
{ intros a Out;rewrite Kept by exact Out;rewrite Mem;apply Keep;lia. }
assert(G:authorization_catalog_names s z)by(intros k I;rewrite(Gz k I),Gl;exact(Names k I)).
assert(Dend:memaddrs z=memaddrs s)by(exact(eq_trans Dz(eq_trans Dv D))).
assert(Bend:be z=be s)by(exact(eq_trans Bz(eq_trans Bv' B))).
assert(Scan:scan z).
{ refine(registered_scan_message_field s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab hz 48 ltac:(lia) ltac:(lia) ltac:(lia)
M (proj1 Gr)(proj2 Gr) Own H Pz Az ltac:(lia) G Dend Bend _);intros;apply Old;tauto. }
exists tab,z,last,te,ben;split;[exact H|split;[exact Sz|split;[exact Scan|split]]].
- split;[exact G|split;[exact Dend|split;[exact Bend|split;[exists tab,hz;split;[exact H|split;[exact Pz|lia]]|exact Old]]]].
- split;[exact At|split;[exact End|split;[exact(eq_trans Frame Finish)|split;[exact Tv|split;[exact Bv|]]]]].
unfold has_word in *;rewrite Lz;repeat split;rewrite Loc by discriminate;assumption.
Qed.
End Qz1d51.

Module Qz1d52.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz1d1a Qz48f Qz491 Qze01.
Import Qz31e Qz1d1b Qzab0 Qzef Qz323.
Import asm.
Import panLang.
Import Qzf7 Qz1d4c Qz1d19 Qz48e Qzde Qz66f Qz672 Qz1c6.
Import extra.
Import Qz1d1c Qz1d4d Qz19d2 Qz5ad.
Import Qz1c7 Qze50 Qz1d4f Qz1d30 Qz4f5.
Import Qz1d51.
Local Opaque evaluate guest_table.
Definition after_set_for:=match before_set_for with DecCall _ _ _ _ q=>q|_=>Skip end.
Example second_binding_shape:before_set_for=DecCall(strlit "set_for")One(strlit "htab_new")authorization_table_args after_set_for.
Proof. reflexivity. Qed.
Local Opaque after_set_for.

Theorem fresh_authorization_pair {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop gate last te ben,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in gate prefix_base written 20 24 second /\created_table gate second stop 20 24 /\scan gate /\written_frame s gate written /\
reached root start after_set_for gate /\evaluate(after_set_for,gate)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second /\
has_word gate(strlit "msg")msg /\has_word gate(strlit "te")te /\has_word gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd Rec Root Run.
destruct(before_second_table root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec Root Run)
as(tab & gate & outer & te & ben & H & State & Sg & (Names & D & B & Grow & Keep) & At & Tail & Frame & Tv & Bv & W & Lm & Lt & Lb).
assert(Mg:mapped gate).
{ split;[rewrite(reached_code _ _ _ _ At),<-(reached_code _ _ _ _ Root);exact(proj1 M)|rewrite D;exact(proj2 M)]. }
pose proof(proj1(proj1 Gr))as(base & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Rec as(ptr & Lower & Upper & _).
assert(Base:sourceBase<=w2n tab)by lia.
rewrite second_binding_shape in At,Tail.
destruct(authorization_table_binding root start gate outer (strlit "set_for") after_set_for raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
Mg Sg Own At Tail)as(second & stop & z & last & Hp & Sf & New & Sz & Atz & End & Fz & Nz & Loc & Kept).
pose proof New as(Pz & Az & Size & _).
pose proof(state_in_of gate prefix_base tab 20 24 second State Base ltac:(lia) Hp)as Within.
assert(Dz:memaddrs z=memaddrs gate)by(rewrite(reached_domain _ _ _ _ Atz),(reached_domain _ _ _ _ At);reflexivity).
assert(Bz:be z=be gate)by(rewrite(reached_byte_order _ _ _ _ Atz),(reached_byte_order _ _ _ _ At);reflexivity).
assert(Ret:table_state_in z prefix_base tab 20 24 second).
{ refine(state_in_frame gate z _ _ _ _ 3 second Within Base ltac:(lia) (access_key_width _ (or_introl eq_refl)) eq_refl Dz Bz _ _).
- intros h Hh;unfold heap_ptr_at in Hp,Hh;rewrite Hp in Hh;injection Hh as <-;exists stop;split;[exact Pz|split;[exact Az|lia]].
- intros c _ Fit;apply Kept;now left. }
assert(Order:w2n tab+88<=w2n second).
{ destruct Within as(h & ar & _ & _ & _ & Ct & _ & Bound).
exact(Bound tab 88(or_introl(conj eq_refl eq_refl))). }
exists tab,second,stop,z,last,te,ben;split;[exact H|split;[exact Base|split;[exact Order|split;[exact Ret|split;[exact New|split;[exact Sz|split]]]]]].
- split;[intros k I;rewrite(Nz k I);exact(Names k I)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|split]]].
+ exists tab,stop;split;[exact H|split;[exact Pz|lia]].
+ intros a Out;rewrite Kept;[now apply Keep|destruct Out;[left|right];lia].
- split;[exact Atz|split;[exact End|split;[exact(eq_trans Frame Fz)|split;[exact Tv|split;[exact Bv|]]]]].
unfold has_word in *;repeat split;try exact Sf;rewrite Loc by discriminate;assumption.
Qed.
End Qz1d52.

Module Qz1d53.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz2f2 Qz197 Qz332 Qz44d Qz454 Qz453 Qz44a Qz450 Qz23 Qz318 Qz1e Qz18 Qz5 Qz3 Qz81 Qze1 Qz31e Qz1d1a Qz6a4 Qzc06 Qze96 Qzc08 Qze97 Qz19d2 Qz1270 Qz1d4a Qz123d Qz1 Qz101e Qz2ac Qz1218 Qz5ad.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d4b Qz1d1d Qz1d1c Qz1d4f Qz1d52 Qz6a1 Qz54 Qz159.
Theorem second_constructor_pair input ctxt s0 k s b ls rt rv fin written:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start before_set_for s ->
auth_table_state s written ->sourceBase<=w2n written ->has_word s(strlit "written")written ->
Qz81.entry_call s(strlit "htab_new")authorization_table_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
let gate:=set_var(strlit "set_for")rv(set_locals(locals s)fin) in
exists second,rv=ValWord second /\w2n written+88<=w2n second /\authorization_tables gate written second /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second.
Proof.
intros D start At State Base Named Enter Run gate.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite second_binding_shape in At;destruct constructor_heap_checks as(W & I & B).
destruct(source_heap_region start s constructor_binding (DecCall(strlit "set_for") One(strlit "htab_new")authorization_table_args after_set_for) M(declaration_base _ _ _ D) W I eq_refl eq_refl B eq_refl At)
as(second & Ptr & Base2 & High & Align).
destruct(authorization_table_entry s b ls rt(proj1 Ms)Enter)as(-> & K & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock s))fin second 20 24 4 rv Ms Ptr Base2 High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(-> & stop & New).
pose proof New as(End & Al & Size & _).
pose proof(state_in_of s prefix_base written 20 24 second State Base ltac:(lia) Ptr)as Within.
assert(Order:w2n written+88<=w2n second).
{ destruct Within as(h & ar & _ & _ & _ & _ & _ & Bound);exact(Bound written 88(or_introl(conj eq_refl eq_refl))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:table_state_in gate prefix_base written 20 24 second).
{ refine(state_in_frame s gate _ _ _ _ 3 second Within Base ltac:(lia) (access_key_width _ (or_introl eq_refl)) eq_refl Dom Byte _ _).
- intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exists stop;split;[exact End|split;[exact Al|lia]].
- intros cell _ Low;exact(constructor_heap_prefix (set_locals ls(dec_clock s))fin second _ Ms Ptr High Run cell Low). }
exists second;split;[reflexivity|split;[exact Order|split;[exact(authorization_tables_initial gate written second stop Base Order Old New)|]]].
unfold gate,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Named|reflexivity].
Qed.
End Qz1d53.

Module Qz1d54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Definition recipient_key_below {F}(en:state 64 F):=forall u tab value,
lreach deleg_body en(Seq optional_recipient before_set_for)u ->has_word u(strlit "written")tab ->
eval u recipient_read=Some value ->exists ptr,value=ValWord ptr /\sourceBase<=w2n ptr /\w2n ptr+27<=w2n tab.

Lemma optional_recipient_prefix {F}(s t:state 64 F) tab:
mapped s ->auth_table_state s tab ->has_word s(strlit "written")tab ->
(forall v,eval s recipient_read=Some v ->exists ptr,v=ValWord ptr /\sourceBase<=w2n ptr /\w2n ptr+27<=w2n tab) ->
evaluate(optional_recipient,s)=(None,t) ->has_word t(strlit "written")tab /\auth_table_state t tab.
Proof.
intros M State W Keys Opt;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(Qz8f.ordinary_call_exit _ _ _ _ _ Opt Logic.I)as(vs & p & ls & rt & rv & mid & Args & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");recipient_read;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s recipient_read)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr & -> & Lo & Hi).
destruct(authorization_table_insert s t tab ptr _ M W R Lo Hi State Opt)as(Sv & _ & Names & _).
split;[unfold has_word;rewrite Names;exact W|exact Sv].
- rewrite evaluate_eqn in Opt;injection Opt as <-;auto.
Qed.

Theorem reached_local_pair input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->lreach deleg_body en site s ->
calls_here site(strlit "htab_set")xs ->sender_setter site=false ->recipient_setter site=false ->
recipient_key_below en ->exists gate written second,
lreach deleg_body en after_set_for gate /\lreach after_set_for gate site s /\
w2n written+88<=w2n second /\authorization_tables gate written second /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second.
Proof.
intros D start Root Lex Here Sender Recipient Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.

destruct(reached_written_table input ctxt s0 k en site s xs D Root
Lex Here)
as(gate & tab & stop & Base & Written & New & P & R).
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[notsite Here| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> & _)|(? & ? & L & _)];[discriminate Sender|inversion L]. }
destruct(first_written_effect _ _ _ _ _ Mg Written New Run1)as(_ & Loc & Ptr & Owned & _).
pose proof New as(_ & Al & Size & _).
pose proof(owned_auth_state z tab stop Ptr Al (proj2 Size) Base Owned)as State.
pose proof(mapped_preserved _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(rd & rl & rr & rv & mid & Call & Read & _ & P3 & R3)];[notsite Here|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in *.
destruct Call as(vs & Args & Look & _);rewrite(proj1 Mz)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (proj1 Mz) Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:heap_ptr_at cond stop)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
assert(Sc:auth_table_state cond tab).
{ apply(auth_state_frame z cond tab State Base Dom Byte).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:has_word cond(strlit "written")tab).
{ unfold cond,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }

destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> & _)|[At|(u & Opt & P4 & R4)]];[notsite Here| |].
{ unfold optional_recipient in At;destruct(tif _ _ _ _ _ _ _ _ (lr0 _ _) At)as[(-> & _)|(w & _ & _ & In)];[notsite Here|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? & L & _)];try solve[inversion L|discriminate Recipient|notsite Here]. }
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P3))as Mc.
destruct(optional_recipient_prefix cond u tab Mc Sc Wc (fun v E=>Keys cond tab v P3 Wc E) Opt)as(Wu & Su).
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> & _)|(body & ls & rt & bound_value & fin & Enter & Run & _ & P5 & R5)];[notsite Here|].
destruct(second_constructor_pair input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second & Id & Order & Pair & First & Second).
eexists;exists tab,second;exact(conj P5(conj R5(conj Order(conj Pair(conj First Second))))).
Qed.
End Qz1d54.

Module Qz1d55.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156 Qz1c6 Qz2ef Qz159 Qz12a6 Qz2f2 Qz4f Qz197 Qz1 Qz3 Qz5 Qz81 Qz31e Qze1 Qz48 Qz4d Qz40 Qz51 Qz1e Qz67.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1bc8 Qz4a Qzcf8 Qz17a Qz3de Qzcfc Qz23 Qz173 Qz150a.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1bd4 Qz12a7 Qz1bd5 Qz1bd1 Qz622 Qze3 Qz1010 Qz1218 Qz11fd Qz11fb Qz1262 Qz1263.

Import Qz1bd6 Qz1bd7 Qz1bd8 Qz1bd3 Qzab1 Qzcf9 Qz6ac Qzaa7 Qzaa9 Qz2ac Qz2c8 Qz450 Qzaae Qzab0 Qz18.

Import Qz1bd9 Qz1bdc Qz1bd2.

Import Qz1bdd Qz126e Qz101e Qz1230.

Import Qzdca Qz1533 Qzdcb Qzdcd Qzd72 Qzdcc Qz137b Qzd52.
Local Opaque evaluate guest_table guestAst.

Import Qz1bde Qz86 Qz1544 Qz150 Qz16a Qze0 Qz4f5 Qzef Qzdd2 Qz1547.
Definition journal_suffix del:=Dec(strlit "klen")One journal_key_length(copied_key_before(journal_record_for del)).
Lemma journal_suffix_store {F}(en u:state 64 F) del hp log count tab x y addr de dv dst v:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->
w2n count<journal_capacity ->w2n log+journal_bytes<=w2n addr ->
has_word en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_suffix del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J N Room Fit T Old L Dest Value.
apply lreach_dec_inv in L;destruct L as[[Eq _]|(vv & Read & Sh & L)];[discriminate Eq|].
destruct(shape_word vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in *.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(pc & ls & rt & val & z & Entry & Alloc & Sh1 & Got & L)];[discriminate Eq|].
destruct Entry as(vs & Av & Look & Tick).
assert(Klen:has_word e(strlit "klen")bytes)by apply bind_same.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as <-.
change(code e=guest_table)in C;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z bytes val C eq_refl Alloc)
as(base & Ptr & Bound & Limit & -> & Mem & G)end.
change(heap_ptr_at en base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in *.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Copy & L)]];[discriminate Eq|sfree L|].
assert(K:has_word a(strlit "kc")hp)by apply bind_same.
assert(B:has_word a(strlit "klen")bytes)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
destruct(Qz156.copy_call_range a after (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))
hp(w2n bytes) Ca K ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)
ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Loc & _).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl a after _ Ca Copy).
change(globals a=globals en |+(strlit "heap_ptr",ValWord(heap_next hp bytes)))in G.
apply(lexical_journal_record after u del log count tab hp x y addr de dv dst v);try assumption.
- rewrite Gl,G,FLOOKUP_UPDATE;exact J.
- rewrite Gl,G,FLOOKUP_UPDATE;exact N.
- unfold has_word;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold has_word;rewrite Loc;exact K.
- rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old.
Qed.
End Qz1d55.

Module Qz1d56.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd54 Qz3 Qz17c Qz318 Qz32a Qz332 Qz6ad Qzd52 Qz876 Qz44a Qz453 Qz18 Qz454 Qze1 Qz81 Qz5 Qz12a6 Qz1e Qz44d Qz159 Qz4f.

Open Scope N_scope.

Local Definition journal_entry_mark (p:prog 64):bool:=
match p with
| DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
| _=>false
end.

Local Definition remove_journal_callers allowed:=
filter(fun d=>cut_entry tail_marker journal_entry_mark (fun f=>
existsb(fun e=>bool_decide(f=fst e))allowed)d)allowed.

Local Fixpoint before_journal_functions fuel allowed:=
match fuel with O=>allowed | S n=>before_journal_functions n(remove_journal_callers allowed) end.

Local Definition before_journal_names:=Eval vm_compute in
List.map fst(before_journal_functions 12 (filter(fun d=>safe_before_init(fst d))(functions guestAst))).
Local Definition before_journal_name f:=existsb(fun n=>bool_decide(f=n))before_journal_names.

Local Example journal_entry_checks:
forallb(excluded_entry journal_entry_mark Qz332.writer_family)(functions guestAst)=true /\
forallb(excluded_entry journal_entry_mark init_only)(functions guestAst)=true /\
excludes_site journal_entry_mark init_only first_initializer=true /\
forallb(cut_entry tail_marker journal_entry_mark before_journal_name)(functions guestAst)=true /\
before_cut tail_marker journal_entry_mark before_journal_name Qz1e.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_bodies_marked:
journal_entry_mark(function_body guestFn_jset)=true /\
journal_entry_mark(function_body guestFn_jdel)=true /\
before_cut tail_marker journal_entry_mark before_journal_name(function_body guestFn_jset)=false /\
before_cut tail_marker journal_entry_mark before_journal_name(function_body guestFn_jdel)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table guestAst.

Theorem reached_journal_entry_layout {F}(start s:state 64 F) body:
mapped start ->base_addr start=n2w sourceBase ->
(body=function_body guestFn_jset \/body=function_body guestFn_jdel) ->
reached Qz1e.entry_call start body s ->
exists hp log,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
w2n log+journal_bytes<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros Map Base Kind At.
destruct journal_bodies_marked as(SetMarked & DeleteMarked & SetCut & DeleteCut).
destruct journal_entry_checks as(Writers & Init & First & Closed & Good).
assert(Mark:journal_entry_mark body=true)by(destruct Kind as[->| ->];assumption).
assert(Bad:before_cut tail_marker journal_entry_mark before_journal_name body=false)
by(destruct Kind as[->| ->];assumption).
destruct(source_heap_region start s journal_entry_mark body Map Base Writers Init
eq_refl eq_refl First Mark At)as(hp & Heap & _ & Hi & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 Map)Good Bad At)
as(q & st & Q & Prefix & Suffix).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 Map)Prefix Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_tail_journal start st Map Base Prefix)
as(buf & log & stop & (_ & J & Cap & _) & _ & Bounds).
pose proof(path_code _ _ (proj1 Map)_ _ Prefix)as Code.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ Code Stable Suffix)). }
destruct journal_globals_fixed as[J0 C0].
exists hp,log;rewrite(Keep _ J0),(Keep _ C0);repeat(first[assumption|split]);lia.
Qed.
End Qz1d56.

Module Qz1d57.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156 Qz1c6 Qz2ef Qz159 Qz12a6 Qz2f2 Qz4f Qz197 Qz1 Qz3 Qz5 Qz81 Qz31e Qze1 Qz48 Qz4d Qz40 Qz51 Qz1e Qz67.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1bc8 Qz4a Qzcf8 Qz17a Qz3de Qzcfc Qz23 Qz173 Qz150a.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1bd4 Qz12a7 Qz1bd5 Qz1bd1 Qz622 Qze3 Qz1010 Qz1218 Qz11fd Qz11fb Qz1262 Qz1263.

Import Qz1bd6 Qz1bd7 Qz1bd8 Qz1bd3 Qzab1 Qzcf9 Qz6ac Qzaa7 Qzaa9 Qz2ac Qz2c8 Qz450 Qzaae Qzab0 Qz18.

Import Qz1bd9 Qz1bdc Qz1bd2.

Import Qz1bdd Qz126e Qz101e Qz1230.

Import Qzdca Qz1533 Qzdcb Qzdcd Qzd72 Qzdcc Qz137b Qzd52.
Local Opaque evaluate guest_table guestAst.

Import Qz1bde Qz86 Qz1544 Qze0 Qz4f5 Qzef Qzdd2 Qz1547.

Import Qz1d55 Qz1d56.
Definition journal_root (del:bool):=function_body(if del then guestFn_jdel else guestFn_jset).
Definition journal_guard_for (del:bool):=if del then delete_guard else journal_guard.
Definition journal_guarded del:=Seq(journal_guard_for del)(journal_suffix del).
Definition after_old (del:bool):=if del then Seq delete_if_missing(journal_guarded true) else journal_guarded false.

Lemma journal_guard_store {F}(en u:state 64 F) del hp log tab x y addr de dv dst v:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=w2n addr ->has_word en(strlit "t")tab ->
FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_guarded del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J Cap Fit T Old L Dest Value.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Guard & L)]];[discriminate Eq|destruct del;sfree L|].
assert(Gr:after=en /\exists n,FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity).
{ destruct del;[exact(deletion_guard_has_room _ _ _ C Cap Guard)|exact(guard_has_room _ _ _ C Cap Guard)]. }
destruct Gr as(-> & n & N & Room).
exact(journal_suffix_store en u del hp log n tab x y addr de dv dst v C Hp Hi J N Room Fit T Old L Dest Value).
Qed.

Lemma present_delete_skip {F}(s t:state 64 F):evaluate(delete_if_missing,s)=(None,t) ->t=s.
Proof.
intros G;rewrite evaluate_eqn in G;cbn [delete_if_missing evaluate_body]in G;
destruct(eval s no_old_leaf)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;
[rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;discriminate G|rewrite evaluate_eqn in G;now injection G].
Qed.
Theorem initialized_journal_store input ctxt s0 k del en u tab addr de dv dst v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(journal_root del)en ->has_word en(strlit "t")tab ->scratchStart<=w2n addr ->
lreach(journal_root del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros D start Origin T High L Dest Value.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Origin)as C.
destruct(reached_journal_entry_layout start en (journal_root del) M (declaration_base _ _ _ D)
ltac:(destruct del;[right|left];reflexivity) Origin)as(hp & log & Hp & Hi & Log & J & Cap).
assert(Form:journal_root del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](after_old del))by(destruct del;reflexivity).
rewrite Form in L;apply lreach_deccall_inv in L;destruct L as[[Eq _]|(pc & ls & rt & val & z & Entry & Get & Sh & Got & L)];[discriminate Eq|].
destruct(shaped_pair val Sh)as(x & y & ->).
destruct Entry as(vs & Av & Look & Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")
ltac:(vm_compute;reflexivity) vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in *.
assert(Lex:lreach(journal_guarded del)a(Store de dv)u).
{ destruct del;[|exact L]. unfold after_old in L;apply lreach_seq_inv in L.
destruct L as[[Eq _]|[L|(st & Skip & L)]];[discriminate Eq|sfree L|rewrite(present_delete_skip _ _ Skip)in L;exact L]. }
apply(journal_guard_store a u del hp log tab x y addr de dv dst v);try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Get) C).
- unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl;exact Hp.
- change(FLOOKUP(globals z)(strlit "journal")=Some(ValWord log));rewrite Gl;exact J.
- change(FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)));rewrite Gl;exact Cap.
- change(w2n log+journal_bytes<=scratchStart)in Log;lia.
- unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1d57.

Module Qz1d58.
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
Import Qzdca Qz1bde Qz1533 Qzdcb Qz1d55 Qzdcd Qz1d57 Qz1d56 Qz1010 Qz11fb Qz1218 Qz101e Qz1011 Qz1bcc Qz31e.

(* Execute only the record stores preceding the selected publication call. *)
Lemma reached_journal_stores {F}(s u:state 64 F)fields tail slot site f args:
(forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->
has_word s(strlit "r")slot ->
(forall (v:state 64 F) off e,locals v=locals s ->List.In(off,e)fields ->exists w,eval v e=Some(Val w)) ->
lreach(journal_store_list fields tail)s site u ->calls_here site f args ->
exists z,lreach tail z site u /\locals z=locals s /\globals z=globals s /\
memaddrs z=memaddrs s /\be z=be s /\writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e] fs IH];intros s Sizes Bound R Types Path Here.
- exists s;repeat split;try assumption;try reflexivity.
- cbn[journal_store_list fold_right]in Path.
apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & Write & Tail)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction. }
destruct(Types s off e eq_refl(or_introl eq_refl))as(w & Scalar).
pose proof(journal_address_eval s slot off R)as Addr.
pose proof(stored_scalar _ _ _ _ _ _ Addr Scalar Write)as(_ & _ & Away).
assert(Same:locals v=locals s /\globals v=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as <-;auto|discriminate Write]. }
destruct Same as(L & G);destruct(evaluate_invariants _ _ _ _ Write)as(D & _ & B & _).
destruct(IH v (fun k x H=>Sizes k x(or_intror H)) Bound ltac:(unfold has_word;rewrite L;exact R)
(fun z k x Lv H=>Types z k x(eq_trans Lv L)(or_intror H)) Tail Here)as(z & At & Lz & Gz & Dz & Bz & Wz).
exists z;split;[exact At|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold journal_record_cells;specialize(Sizes off e(or_introl eq_refl));rewrite frame_slot_offset by lia;lia.
Qed.

Import Qze76.
Definition publication(del:bool):=if del then publish_delete else publish_journal.
Definition mutation_name(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition mutation_args(del:bool):list(exp 64):=
[Var Local(strlit "t");Var Local(strlit "key")]++(if del then []else[Var Local(strlit "value")]).
Lemma publication_call {F}(s u:state 64 F) del site f args:
lreach(publication del)s site u ->calls_here site f args ->
f=mutation_name del /\args=mutation_args del /\memory u=memory s /\locals u=locals s /\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros Path Here.
change(lreach(Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(mutation_name del)(mutation_args del))(panLang.Return(Const(n2w 0)))))s site u)in Path
|| (destruct del;cbn[publication publish_delete publish_journal]in Path).
all:apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & Step & Path)]];try contradiction;
try solve[pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(global_assign_effect _ _ _ _ Step)as(val & _ & ->);
apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & _ & L)]];try contradiction;
try solve[pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(? & ? & Edge & _)];[|inversion Edge];
destruct Here as[<- <-];cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.

Lemma reached_journal_record {F}(s u:state 64 F)del log n tab key x y site f args:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_record_for del)s site u ->calls_here site f args ->
f=mutation_name del /\args=mutation_args del /\has_word u(strlit "t")tab /\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory u).
Proof.
intros J N Room Fit T K O Path Here.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
set(slot:=journal_slot log n)in *.
set(fields:=if del then delete_fields else journal_fields).
assert(Form:journal_record_for del=Dec(strlit "r")One journal_slot_exp(journal_store_list fields(publication del)))
by(destruct del;reflexivity).
rewrite Form in Path;apply lreach_dec_inv in Path;destruct Path as[[-> _]|(v & Read & _ & Path)];[contradiction|].
rewrite(journal_slot_eval s log n J N)in Read;injection Read as <-.
set(en:=set_var(strlit "r")(ValWord slot)s)in *.
assert(Sizes:forall off e,List.In(off,e)fields ->off+8<=32)
by(unfold fields;destruct del;intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(z:state 64 F)off e,locals z=locals en ->List.In(off,e)fields ->exists w,eval z e=Some(Val w)).
{ unfold fields;destruct del;intros z i e L [[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];
cbn[eval];rewrite ?L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;
first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity]. }
destruct(reached_journal_stores en u fields(publication del)slot site f args Sizes ltac:(lia)
ltac:(apply bind_same)Types Path Here)as(z & At & L & G & _ & _ & W).
destruct(publication_call z u del site f args At Here)as(-> & -> & Mem & Loc & Hp).
split;[reflexivity|split;[reflexivity|split;[|split]]].
- unfold has_word;rewrite Loc,L;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- rewrite Hp,G;reflexivity.
- intros a Out;rewrite Mem;apply(W a);unfold journal_record_cells;lia.
Qed.
End Qz1d58.

Module Qz1d59.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156 Qz1c6 Qz2ef Qz159 Qz12a6 Qz2f2 Qz4f Qz197 Qz1 Qz3 Qz5 Qz81 Qz31e Qze1 Qz48 Qz4d Qz40 Qz51 Qz1e Qz67.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1bc8 Qz4a Qzcf8 Qz17a Qz3de Qzcfc Qz23 Qz173 Qz150a.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1bd4 Qz12a7 Qz1bd5 Qz1bd1 Qz622 Qze3 Qz1010 Qz1218 Qz11fd Qz11fb Qz1262 Qz1263.

Import Qz1bd6 Qz1bd7 Qz1bd8 Qz1bd3 Qzab1 Qzcf9 Qz6ac Qzaa7 Qzaa9 Qz2ac Qz2c8 Qz450 Qzaae Qzab0 Qz18.

Import Qz1bd9 Qz1bdc Qz1bd2.

Import Qz1bdd Qz126e Qz101e Qz1230.

Import Qzdca Qz1533 Qzdcb Qzdcd Qzd72 Qzdcc Qz137b Qzd52.
Local Opaque evaluate guest_table guestAst.

Import Qz1bde Qz86 Qz1544 Qz150 Qz16a Qze0 Qz4f5 Qzef Qzdd2 Qz1547.
Import Qz1d58 Qz1d55 Qz1d57 Qz1d56 Qz101e Qz1011.

Definition mutation_frame {F}(en u:state 64 F)hp log tab del f args:=
f=mutation_name del /\args=mutation_args del /\has_word u(strlit "t")tab /\
exists next,heap_ptr_at u next /\w2n hp<=w2n next<=w2n heap_limit /\journal_write_frame en u hp next log.

Lemma suffix_mutation_frame {F}(en u:state 64 F)del hp log count tab x y site f args:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->
w2n count<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_suffix del)en site u ->calls_here site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->
mutation_frame en u hp log tab del f args.
Proof.
intros C Hp Hi J N Room Fit T Old L Here Kind.
apply lreach_dec_inv in L;destruct L as[[-> _]|(vv & Read & Sh & L)];[contradiction|].
destruct(shape_word vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in *.
apply lreach_deccall_inv in L;destruct L as[[-> _]|(pc & ls & rt & val & z & Entry & Alloc & Sh1 & Got & L)];[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct Entry as(vs & Av & Look & Tick).
assert(Klen:has_word e(strlit "klen")bytes)by apply bind_same.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as <-.
change(code e=guest_table)in C;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z bytes val C eq_refl Alloc)
as(base & Ptr & Bound & Limit & -> & Mem & G)end.
change(heap_ptr_at en base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in *.
apply lreach_seq_inv in L;destruct L as[[-> _]|[L|(after & Copy & L)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Inv;
destruct Kind as[->| ->];cbv in Inv;contradiction. }
assert(K:has_word a(strlit "kc")hp)by apply bind_same.
assert(B:has_word a(strlit "klen")bytes)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
destruct(Qz156.copy_call_range a after (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))
hp(w2n bytes) Ca K ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)
ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Loc & CopyFrame).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl a after _ Ca Copy).
change(globals a=globals en |+(strlit "heap_ptr",ValWord(heap_next hp bytes)))in G.

assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G,FLOOKUP_UPDATE;exact J).
assert(Na:FLOOKUP(globals after)(strlit "journal_n")=Some(ValWord count))by(rewrite Gl,G,FLOOKUP_UPDATE;exact N).
assert(Ta:has_word after(strlit "t")tab)by(unfold has_word;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ka:has_word after(strlit "kc")hp)by(unfold has_word;rewrite Loc;exact K).
assert(Oa:FLOOKUP(locals after)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))
by(rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old).
destruct(reached_journal_record after u del log count tab hp x y site f args Ja Na Room Fit Ta Ka Oa L Here)
as(-> & -> & Tu & Hu & W).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]].
exists(heap_next hp bytes);split;[unfold heap_ptr_at;rewrite Hu,Gl,G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
intros addr Outside Away;rewrite(W addr Away);rewrite(CopyFrame addr)by(destruct Outside;[left|right];lia).
change(memory z addr=memory en addr);now rewrite Mem.
Qed.

Import Qz19cc Qz318 Qz44a.
Definition update_marker(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")|_=>false end.
Definition journal_children:=Eval vm_compute in fwd_iter 24(callees(journal_root false)++callees(journal_root true)).
Definition journal_child f:=existsb(fun k=>bool_decide(f=k))journal_children.
Example journal_child_checks:
forallb(excluded_entry update_marker journal_child)(functions guestAst)=true /\
forall del,forallb journal_child(callees(journal_root del))=true.
Proof. split;[vm_compute;reflexivity|destruct del;vm_compute;reflexivity]. Qed.

Theorem journal_mutation_frame {F}(en u:state 64 F)del hp log tab site f args:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=dimword 64 ->has_word en(strlit "t")tab ->
reached(journal_root del)en site u ->calls_here site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->
mutation_frame en u hp log tab del f args.
Proof.
intros C Hp Hi J Cap Fit T Visit Here Kind.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & g & xs & body & ls & rt & Lex & Call & Entry & Path)].
2:{ destruct journal_child_checks as(Closed & Children).
pose proof((proj1(forallb_forall _ _))(Children del) _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Call))as Child.
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
pose proof(excluded_reach update_marker journal_child Closed body (set_locals ls(dec_clock st)) _ _ Cs
(excluded_body update_marker journal_child Closed _ _ _ _ _ _ Cs Entry Child)Path)as Off.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
change(bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=false)in Off;
assert(On:bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=true)by(apply bool_decide_spec;exact Kind);congruence. }
assert(Form:journal_root del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](after_old del))by(destruct del;reflexivity).
rewrite Form in L;apply lreach_deccall_inv in L;destruct L as[[-> _]|(pc & ls & rt & val & z & Entry & Get & Sh & Got & L)];
[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct(shaped_pair val Sh)as(x & y & ->).
destruct Entry as(vs & Av & Look & Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")
ltac:(vm_compute;reflexivity) vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in *.

assert(Guard:lreach(journal_guarded del)a site u).
{ destruct del;[|exact L]. unfold after_old in L;apply lreach_seq_inv in L.
destruct L as[[-> _]|[L|(st & Skip & L)]];[contradiction| |rewrite(present_delete_skip _ _ Skip)in L;exact L].
pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;destruct Kind as[->| ->];cbv in Bad;contradiction. }
apply lreach_seq_inv in Guard;destruct Guard as[[-> _]|[Cut|(st & Check & Cut)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Cut Here)as Bad;destruct Kind as[->| ->];destruct del;cbv in Bad;contradiction. }
assert(Ca:code a=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get) C).
assert(CapA:FLOOKUP(globals a)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Cap).
assert(Gr:st=a /\exists n,FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity).
{ destruct del;[exact(deletion_guard_has_room _ _ _ Ca CapA Check)|exact(guard_has_room _ _ _ Ca CapA Check)]. }
destruct Gr as(-> & n & N & Room).
assert(Ha:heap_ptr_at a hp)by(unfold heap_ptr_at;unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Hp).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact J).
assert(Ta:has_word a(strlit "t")tab)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(suffix_mutation_frame a u del hp log n tab x y site f args Ca Ha Hi Ja N Room Fit Ta
ltac:(unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Cut Here Kind)
as(-> & -> & Tu & next & Ptr & Bound & Frame).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]];exists next;split;[exact Ptr|split;[exact Bound|]].
intros addr Outside Away;rewrite(Frame addr Outside Away);change(memory z addr=memory en addr);now rewrite Mem.
Qed.
End Qz1d59.

Module Qz1d5a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaa3 Qz5 Qz3 Qz81 Qze1 Qz1e Qze3 Qz32b Qz318 Qz32a Qz609 Qz332 Qz454 Qz4e Qz44a Qz4f Qz18 Qz31e Qz173 Qz1 Qz67 Qz17c Qz2db Qz2f2 Qz6ab Qz625 Qz450 Qz23 Qz1bc7 Qz17a Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz101d Qz1010 Qz101e Qz1bd2 Qz12a6 Qz1bd3.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qz1218.
Import Qz1bc3 Qz623 Qz17a Qz1bc7 Qz159 Qz1bd9.

Import Qz126f Qz137b Qz126e Qz1270 Qz1024 Qz11f7 Qze97 Qze96 Qzc06 Qzc08 Qz6f5 Qz4a Qz1bd7 Qz1bd6 Qz1262 Qz1bd1 Qz622.
Example delete_calls_read:forall p,forallb(fun f=>checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)
(callees(function_body guestFn_htab_del))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem delete_writes_below_scratch {F}(s:state 64 F) args b ls rt addr r:
code s=guest_table ->Qz81.entry_call s(strlit "htab_del")args b ls rt ->
del_ready(set_locals ls(dec_clock s))r ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hd_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Ready as(_ & T & h & _ & _ & _ & Contents).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Head & Nodes & Ord) & _).
pose proof(Qz11f7.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & body & loc & sh & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v Dest Value.
match type of L with lreach _ _ (Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
* refine(htab_header_misses s u (strlit "htab_del") args _ ls rt (table_address r) addr _ _ dst v
ltac:(right;left;reflexivity) C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n heap_limit)with scratchStart in Ord;lia.
-- pose proof(w2n_lt heap_limit);lia.
* destruct(del_sites en u r _ _ dst Ready L Hdr Dest)as(Ar & Range).
apply len1_misses;[exact(shkp_store(fun d=>negb(hdr_de d))_ _ _ _ _ u v del_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
apply(arrays_miss (table_address r) _ _ _ addr dst Ar);[unfold arrays_apart;change(w2n heap_limit)with scratchStart in Ord;split;right;lia|exact Range].
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(function_body guestFn_htab_del))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(delete_calls_read p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (function_body guestFn_htab_del) en addr C
ltac:(intros;discriminate) 12 p st f xs body loc sh (lreach_reached _ _ _ _ Lex) Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qz1d5a.

Module Qz1d5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaa3 Qz5 Qz3 Qz81 Qze1 Qz1e Qze3 Qz32b Qz318 Qz32a Qz609 Qz332 Qz454 Qz4e Qz44a Qz4f Qz18 Qz31e Qz173 Qz1 Qz67 Qz17c Qz2db Qz2f2 Qz6ab Qz625 Qz450 Qz23 Qz1bc7 Qz17a Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz101d Qz1010 Qz101e Qz1bd2 Qz12a6 Qz1bd3.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qz1218.
Import Qz1bc3 Qz623 Qz17a Qz1bc7 Qz159 Qz1bd9.

Import Qz126f Qz137b Qz126e Qz1270 Qz1024 Qz11f7 Qze97 Qze96 Qzc06 Qzc08 Qz6f5 Qz4a Qz1bd7 Qz1bd6 Qz1262 Qz1bd1 Qz622.
Import Qz1d4a.
Definition alloc_writer f:=bool_decide(f=strlit "htab_new_leaf" \/ f=strlit "htab_new_internal").
Definition insertion_allocation_sites {F}(en:state 64 F)addr:=
forall p st f xs b loc sh,lreach(function_body guestFn_htab_set)en p st ->calls_here p f xs ->
alloc_writer f=true ->Qz81.entry_call st f xs b loc sh ->
table_writes_separate b(set_locals loc(dec_clock st))addr.
Example insert_calls_read:forall p,forallb(fun f=>alloc_writer f || checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)
(callees(function_body guestFn_htab_set))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem insertion_writes_below_scratch {F}(s:state 64 F) args b ls rt addr hp r:
code s=guest_table ->Qz81.entry_call s(strlit "htab_set")args b ls rt ->
set_ready(set_locals ls(dec_clock s))hp r ->scratchStart<=w2n addr ->
insertion_allocation_sites(set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High Alloc.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hs_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Ready as(_ & T & _ & _ & _ & _ & _ & Contents).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Head & Nodes & Ord) & _).
pose proof(Qz11f7.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & body & loc & sh & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v Dest Value.
match type of L with lreach _ _ (Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
* refine(htab_header_misses s u (strlit "htab_set") args _ ls rt (table_address r) addr _ _ dst v
ltac:(left;reflexivity) C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n heap_limit)with scratchStart in Ord;lia.
-- pose proof(w2n_lt heap_limit);lia.
* apply len1_misses;[exact(shkp_store(fun d=>negb(hdr_de d))_ _ _ _ _ u v set_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
refine(set_sites en u hp r addr _ _ dst Ready Shapes (or_intror High) _ L Hdr Dest).
unfold arrays_apart;change(w2n heap_limit)with scratchStart in Ord;split;right;lia.
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(function_body guestFn_htab_set))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(insert_calls_read p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Read.
apply Bool.orb_true_iff in Read;destruct Read as[Writer|Read].
{ pose proof(Alloc _ _ _ _ _ _ _ Lex Here Writer Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)]. }
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (function_body guestFn_htab_set) en addr C
ltac:(intros;discriminate) 12 p st f xs body loc sh (lreach_reached _ _ _ _ Lex) Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qz1d5b.

Module Qz1d5c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz1e Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition header_stmt(q:prog 64):bool:=match q with
|Store de _=>hdr_de de|StoreByte _ _=>false|_=>true end.
Lemma header_body_separate {F}(s:state 64 F) f args b ls rt tab addr:
In f hfams ->code s=guest_table ->Qz81.entry_call s f args b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "t")tab ->w2n tab+88<=scratchStart ->
scratchStart<=w2n addr ->forallb header_stmt(subs b)=true ->
(forall p st g xs body loc sh,lreach b(set_locals ls(dec_clock s))p st ->calls_here p g xs ->
Qz81.entry_call st g xs body loc sh ->table_writes_separate body(set_locals loc(dec_clock st))addr) ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros Family C Enter T Fit High Check Calls.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & g & xs & body & loc & sh & Lex & Here & Entry & Path)].
- pose proof((proj1(forallb_forall _ _))Check _ (lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;refine(htab_header_misses s u f args b ls rt tab addr _ _ dst v Family C Enter T
_ _ L Site Dest Value).
+ right;lia.
+ change scratchStart with (w2n heap_limit)in Fit;pose proof(w2n_lt heap_limit);lia.
- pose proof(Calls _ _ _ _ _ _ _ Lex Here Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Local Abbreviation grow_body:=(function_body guestFn_htab_grow).
Example grow_writer_checks:forallb header_stmt(subs grow_body)=true /\
forall p,forallb(fun f=>bool_decide(f=strlit "memcpy") || checked_writer_sites(fun _=>false)(fun _ _=>true) 10 p f)
(callees grow_body)=true.
Proof. split;[reflexivity|intro p;vm_compute;reflexivity]. Qed.
Theorem initialized_growth_writes input ctxt s0 k s args b ls rt (tab keys nodes order:word 64) cap stride addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Qz81.entry_call s(strlit "htab_grow")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached Qz1e.entry_call start b en ->has_word en(strlit "t")tab ->
gas_cell en tab 80=panSem.Word(n2w cap) ->gas_cell en tab 8=panSem.Word(n2w stride) ->
array_ranges tab nodes order cap ->w2n keys+(cap+1)*stride<=w2n nodes ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At T Cap Stride (Head & Nodes & Ord) Keys High.
assert(C:code s=guest_table)by exact(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ en At).
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(grow_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
change(w2n heap_limit)with scratchStart in Ord.
apply(header_body_separate s (strlit "htab_grow") args _ ls rt tab addr ltac:(cbn;tauto) C Enter T ltac:(lia) High(proj1 grow_writer_checks)).
intros p st g xs body loc sh Lex Here Entry.
pose proof((proj1(forallb_forall _ _))(proj2 grow_writer_checks p) g (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Mark.
apply Bool.orb_true_iff in Mark;destruct Mark as[Copy|Read].
- apply bool_decide_spec in Copy;subst g.
apply(reached_bulk_copy st xs body loc sh addr (lreach_code _ en _ st C Lex) Entry);[|exact High].
refine(table_grow_copy_bulk en st p xs tab cap stride C T Cap Stride _ _ Lex Here).
+ intros w [->|[->| ->]];lia.
+ intros nm shape a tail u Alloc.
destruct(initialized_allocation_room input ctxt s0 k nm shape a tail u D
(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Alloc)))as(hp & Ptr & _ & Bound & _).
exists hp;auto.
- exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) grow_body en addr C ltac:(intros;discriminate)
10 p st g xs body loc sh(lreach_reached _ _ _ _ Lex)Here Read Entry).
Qed.
End Qz1d5c.

Module Qz1d5d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz16b Qz101e Qz3 Qz1 Qz169 Qz189 Qz1019 Qz18 Qz31e Qz81 Qz1011 Qz1010 Qz5 Qze3 Qz1e Qzd4 Qz159 Qz2ac Qz60f Qz5d5 Qz1bca Qze7f.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation node_body:=(function_body guestFn_htab_new_node).
Local Abbreviation grow_body:=(function_body guestFn_htab_grow).

Lemma new_node_growth_state {F}(en caller:state 64 F) tab:
has_word en(strlit "t")tab ->lreach node_body en grow_call caller ->
has_word caller(strlit "t")tab /\memory caller=memory en.
Proof.
intros T At;rewrite new_node_shape in At.
pose proof(lreach_lkeep(strlit "t")node_body en grow_call caller eq_refl
ltac:(now rewrite new_node_shape))as Same.
split;[unfold has_word;now rewrite Same|].
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(v & _ & Route)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad & _)|[Left|(m & Test & Next)]];[discriminate Bad| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Left(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(ifskip_none _ _ _ _ Test)as(w & _ & [(_ & Free)|(_ & ->)]);[exfalso;eapply free_arm_exits;exact Free|].
unfold after_free in Next;destruct(lreach_dec _ _ _ _ _ _ _ Next)as[(Bad & _)|(u & _ & Route2)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route2)as[(Bad & _)|[Left|(z & _ & Rest)]];[discriminate Bad| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Rest(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(lreach_if _ _ _ _ _ _ Left)as[(Bad & _)|(flag & _ & Branch)];[discriminate Bad|].
destruct(negb _)in Branch.
- apply lreach_plain2 in Branch;destruct Branch as(_ & ->);reflexivity.
- pose proof(allcalls_reach _ _ _ _ _ _ Branch(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I).
Qed.
End Qz1d5d.

Module Qz1d5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1d5c Qze7f Qz1d5d Qz169 Qz126f Qz16b Qz189 Qz1011.
Local Abbreviation node_body:=(function_body guestFn_htab_new_node).
Definition is_call (p:prog 64):=match p with Call _ _ _|DecCall _ _ _ _ _=>true|_=>false end.
Lemma node_callee p f xs:In p(subs node_body) ->calls_here p f xs ->
p=grow_call /\f=strlit "htab_grow" /\xs=[Var Local(strlit "t")].
Proof.
intros Site Here;assert(H:is_call p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;reflexivity).
assert(I:In p(filter is_call(subs node_body)))by(apply filter_In;auto).
change(In p [grow_call])in I;destruct I as[<-|[]];cbn[calls_here]in Here;destruct Here as[<- <-];auto.
Qed.
Theorem initialized_node_writes input ctxt s0 k s args b ls rt tab keys nodes order pos size stride cap free next heap addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Qz81.entry_call s(strlit "htab_new_node")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached Qz1e.entry_call start b en ->node_ready en tab keys nodes order pos size stride cap free next heap ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C & T & ((Head & NR & Ord) & _ & Keys & _) & Header & _).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C nn_lookup Look)as ->.
change(w2n heap_limit)with scratchStart in Ord.
apply(header_body_separate s (strlit "htab_new_node") args _ ls rt tab addr ltac:(cbn;tauto) C Enter T ltac:(lia) High eq_refl).
intros p st g xs body loc sh Lex Here Entry.
destruct(node_callee p g xs(lreach_sub _ _ _ _ Lex)Here)as(-> & -> & ->).
destruct(new_node_growth_state en st tab T Lex)as(Tst & Same).
pose proof(lreach_code _ en _ st C Lex)as Cst.
pose proof(hfam_t_value st(strlit "htab_grow")(strlit "t")[] body loc sh ltac:(cbn;tauto) Cst Entry)as Arg.
assert(Inside:reached Qz1e.entry_call start body(set_locals loc(dec_clock st)))by
exact(call_lift _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex)) Here Entry _ _(reached_root _ _)).
apply(initialized_growth_writes input ctxt s0 k st _ body loc sh tab keys nodes order cap stride addr D Entry Inside).
- unfold has_word in *;now rewrite Arg.
- change(gas_cell st tab 80=panSem.Word(n2w cap));unfold gas_cell;rewrite Same;exact(proj2(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))).
- change(gas_cell st tab 8=panSem.Word(n2w stride));unfold gas_cell;rewrite Same;exact(proj2(Header 8 _ (or_intror(or_intror(or_intror eq_refl))))).
- exact(conj Head(conj NR Ord)).
- exact Keys.
- exact High.
Qed.
End Qz1d5e.

Module Qz1d5f.
Import Qz1bcd.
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
Import Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz68 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz188.
Import Qz189 Qz502.
Import Qz7 Qz19.
Import Qz503 Qz501 Qz187 Qz156 Qz152 Qz159 Qz16b Qz150.
Import Parameters.
Import Qz31e Qz81 Qz1010 Qz1bc3 Qz1bca Qz1011 Qz101e Qze77 Qzfbb.
(* htab_new_leaf's key copy memcpy([t+32]+n*stride,key,klen): n is the index returned by htab_new_node, a free-list entry
   or next after growth (allocated_node_layout covers both), and the post-call leaf_array_layout gives
   keys+n*stride+klen<=nodes<=heap_limit=scratchStart. *)
Theorem new_leaf_copy_after_node {F}(s u:state 64 F) q f args tab size stride pos:
has_word s(strlit "t")tab ->
(forall b ls rt id z,Qz81.entry_call s(strlit "htab_new_node")[Var Local(strlit "t")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return id),z) ->
exists actual ks ns ord capacity,id=ValWord actual /\ leaf_array_layout z tab actual size stride ks ns ord pos capacity) ->
lreach(function_body guestFn_htab_new_leaf)s q u ->calls_here q f args ->bulk_f f=true ->bulk_heap u f args.
Proof.
intros T Post R Here Bf.
destruct(bulk_cases f Bf)as[->| ->];[exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
unfold function_body in R;cbn[guestFn_htab_new_leaf body]in R.
(* n := htab_new_node(t) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & id & z & En & Node & Sh & R1)];[notsite Here|].
destruct(Post b ls rt id z En Node)as(actual & ks & ns & ord & capacity & -> & Layout).
set(pre:=set_var(strlit "n")(ValWord actual)(set_locals(locals s)z))in R1.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "n")actual)by exact(bind_same _ _ _).
destruct Layout as(Ranges & Ix & Bound & KLow & Room & Small & Len & Str & Key & Nodes & Count & Ord).
(* klen := [t+0]; stride := [t+8] *)
destruct(Qz1bcd.tdecl _ _ _ _ _ _ _ _ _(Qz1010.lr0 _ pre)R1)as[(-> & _)|(v1 & E1 & _ & R2)];[notsite Here|].
change(eval pre(table_arg 0)=Some v1)in E1;rewrite(header_read_at _ _ _ _ Tp(proj1 Len)(proj2 Len))in E1;injection E1 as <-.
set(one:=set_var(strlit "klen")(ValWord(n2w size))pre)in R2.
assert(T1:has_word one(strlit "t")tab)by(apply bind_other;[discriminate|exact Tp]).
destruct(Qz1bcd.tdecl _ _ _ _ _ _ _ _ _(Qz1010.lr0 _ one)R2)as[(-> & _)|(v2 & E2 & _ & R3)];[notsite Here|].
change(eval one(table_arg 8)=Some v2)in E2;rewrite(header_read_at _ _ _ _ T1(proj1 Str)(proj2 Str))in E2;injection E2 as <-.
set(two:=set_var(strlit "stride")(ValWord(n2w stride))one)in R3.
assert(T2:has_word two(strlit "t")tab)by(apply bind_other;[discriminate|exact T1]).
assert(I2:has_word two(strlit "n")(n2w(w2n actual)))by(rewrite n2w_w2n;repeat(apply bind_other;[discriminate|]);exact Ip).
assert(S2:has_word two(strlit "stride")(n2w stride))by exact(bind_same _ _ _).
assert(K2:has_word two(strlit "klen")(n2w size))by(apply bind_other;[discriminate|exact(bind_same _ _ _)]).
(* memcpy(keys+n*stride,key,klen) *)
destruct(lreach_seq _ _ _ _ _ R3)as[(-> & _)|[Rl|(w & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
apply lreach_plain2 in Rl;destruct Rl as(-> & ->).
cbn[calls_here]in Here;destruct Here as[_ <-].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite K2 in A3;injection A3 as <-.
assert(D:eval two leaf_copy_dest=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
{ unfold leaf_copy_dest;cbn[eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ T2(proj1 Key)(proj2 Key)),I2,S2.
change(Some(ValWord(ks+((n2w(w2n actual)*n2w stride)+n2w 0))%w)=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
change(eval two leaf_copy_dest=Some(ValWord d))in A1;rewrite D in A1;injection A1 as <-.
destruct Ranges as(NLow & NRoom & ORoom);change(w2n heap_limit)with 2952790016 in ORoom.
pose proof(w2n_lt ns)as Lns;change(dimword 64)with 18446744073709551616 in *.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia.
Qed.
End Qz1d5f.

Module Qz1d60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1d5c Qze7f Qz1d5d Qz169 Qz16b Qz189 Qz1011.

Import Qz1d5e Qz1d5f Qz1bda Qz1bca Qz1bc3 Qz187 Qz156 Qz11fd Qz126f.
Definition alloc_name leaf:=if leaf:bool then strlit "htab_new_leaf" else strlit "htab_new_internal".
Definition alloc_body leaf:=function_body(if leaf:bool then guestFn_htab_new_leaf else guestFn_htab_new_internal).
Definition alloc_stmt(q:prog 64):bool:=match q with
|Store de _=>hdr_de de || bc_de de|StoreByte _ _=>false|_=>true end.
Lemma alloc_checks leaf:forallb alloc_stmt(subs(alloc_body leaf))=true /\
forall (p:prog 64),forallb(fun f=>bool_decide(f=strlit "htab_new_node") || (leaf && bool_decide(f=strlit "memcpy")))
(callees(alloc_body leaf))=true.
Proof. destruct leaf;split;[reflexivity|intro;reflexivity|reflexivity|intro;reflexivity]. Qed.
Lemma alloc_node_origin {F} leaf(en st:state 64 F)p xs:
lreach(alloc_body leaf)en p st ->calls_here p(strlit "htab_new_node")xs ->
st=en /\xs=[Var Local(strlit "t")].
Proof.
intros Lex Here;destruct leaf;cbn[alloc_body function_body guestFn_htab_new_leaf guestFn_htab_new_internal body]in Lex;
apply lreach_deccall_inv in Lex;destruct Lex as[[-> ->]|(bd & ls & rt & val & z & _ & _ & _ & _ & Tail)];
try solve [cbn[calls_here]in Here;destruct Here as[_ <-];split;reflexivity];
pose proof(allcalls_reach _ _ _ _ _ _ Tail Here)as Bad;vm_compute in Bad;contradiction.
Qed.
Theorem initialized_allocation_writes input ctxt s0 k leaf s args b ls rt tab keys nodes order pos size stride cap free next heap addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Qz81.entry_call s(alloc_name leaf)args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached Qz1e.entry_call start b en ->node_ready en tab keys nodes order pos size stride cap free next heap ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C & T & ((Head & NR & Ord) & _) & _).
assert(Fam:In(alloc_name leaf)hfams)by(destruct leaf;cbn;tauto).
assert(B:b=alloc_body leaf).
{ destruct(halloc_lookup(alloc_name leaf)ltac:(destruct leaf;[left|right];reflexivity))as(ps & rf & Fn).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as Eq;rewrite Eq.
destruct leaf;reflexivity. } subst b.
pose proof(alloc_store_layout_high en tab keys nodes order pos size stride cap free next heap addr Ready High)as Layout.
pose proof(Qz11f7.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & bd & loc & sh & Lex & Here & Entry & Path)].
- pose proof((proj1(forallb_forall _ _))(proj1(alloc_checks leaf)) _ (lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;apply Bool.orb_true_iff in Site as[Hdr|BC].
+ refine(htab_header_misses s u _ args _ ls rt tab addr _ _ dst v Fam C Enter T _ _ L Hdr Dest Value).
* right;change(w2n heap_limit)with scratchStart in Ord;lia.
* pose proof(w2n_lt heap_limit);lia.
+ destruct leaf;[exact(leaf_store_layout en u addr _ _ dst v Layout Shapes L BC Dest Value)|
exact(int_store_layout en u addr _ _ dst v Layout Shapes L BC Dest Value)].
- pose proof((proj1(forallb_forall _ _))(proj2(alloc_checks leaf) p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Mark.
assert(S:table_writes_separate bd(set_locals loc(dec_clock st))addr).
{ apply Bool.orb_true_iff in Mark;destruct Mark as[Node|Copy].
- apply bool_decide_spec in Node;subst f;destruct(alloc_node_origin leaf en st p xs Lex Here)as(-> & ->).
destruct(node_ready_call en _ _ _ _ _ _ _ _ _ _ _ bd loc sh Ready Entry)as(_ & Child).
exact(initialized_node_writes input ctxt s0 k en _ bd loc sh tab keys nodes order pos size stride cap free next heap addr
D Entry (call_lift _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))Here Entry _ _(reached_root _ _)) Child High).
- apply Bool.andb_true_iff in Copy as[Lf Copy];subst leaf;apply bool_decide_spec in Copy;subst f.
apply(reached_bulk_copy st xs bd loc sh addr(lreach_code _ en _ st C Lex) Entry);[|exact High].
refine(new_leaf_copy_after_node en st p _ xs tab size stride pos T _ Lex Here eq_refl).
intros node env rt' id z E Run.
destruct(node_ready_call en _ _ _ _ _ _ _ _ _ _ _ node env rt' Ready E)as(-> & Child).
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Child Run)as(idx & ks & ns & ord & capacity & Ret & Lay & _).
exists idx,ks,ns,ord,capacity;auto. }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qz1d60.

Module Qz1d61.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz18 Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz101e Qz1218 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1d5c Qze7f Qz1d5d Qz169 Qz16b Qz189 Qz1011.

Import Qz1d5e Qz1d5f Qz1bda Qz1bca Qz1bc3 Qz187 Qz156 Qz11fd.
Import Qz1d5b Qze97 Qz4a Qz1d60 Qz1270 Qz1d4a Qz126f.
Theorem initialized_high_insertion input ctxt s0 k s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Qz81.entry_call s(strlit "htab_set")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached Qz1e.entry_call start b en ->scratchStart<=w2n addr ->
(exists hp r,set_ready en hp r) ->table_writes_separate b en addr.
Proof.
intros D start Enter en At High (hp & r & Ready).
pose proof Ready as(M & T & _).
pose proof(proj1 M)as C.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hs_lookup Look)as ->.
pose proof(Qz11f7.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply(insertion_writes_below_scratch s args _ ls rt addr hp r C Enter Ready High).
intros p st f xs body loc sh Lex Here Writer Entry.
destruct(set_node_ready en hp r Ready)as(pos & next & live & slots & Rd & _).
pose proof Rd as(_ & _ & ((Head & NR & Ord) & _) & _ & _ & Floor & _).
apply bool_decide_spec in Writer.
destruct(set_alloc_sites en st hp r(n2w 0)p f xs body loc sh Ready Shapes
ltac:(change(w2n(n2w 0:word 64))with 0;lia)
ltac:(unfold arrays_apart;change(w2n(n2w 0:word 64))with 0;split;left;lia) Lex Here Writer Entry)
as(tab & keys & nodes & order & position & size & stride & capacity & free & n & heap & Child & _).
assert(Origin:reached Qz1e.entry_call start body(set_locals loc(dec_clock st)))by
exact(call_lift _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
destruct Writer as[->| ->];
[exact(initialized_allocation_writes input ctxt s0 k true st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)|
exact(initialized_allocation_writes input ctxt s0 k false st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)].
Qed.
End Qz1d61.

Module Qz1d62.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156 Qz1c6 Qz2ef Qz159 Qz12a6 Qz2f2 Qz4f Qz197 Qz1 Qz3 Qz5 Qz81 Qz31e Qze1 Qz48 Qz4d Qz40 Qz51 Qz1e Qz67.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1bc8 Qz4a Qzcf8 Qz17a Qz3de Qzcfc Qz23 Qz173 Qz150a.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1bd4 Qz12a7 Qz1bd5 Qz1bd1 Qz622 Qze3 Qz1010 Qz1218 Qz11fd Qz11fb Qz1262 Qz1263.

Import Qz1bd6 Qz1bd7 Qz1bd8 Qz1bd3 Qzab1 Qzcf9 Qz6ac Qzaa7 Qzaa9 Qz2ac Qz2c8 Qz450 Qzaae Qzab0 Qz18.

Import Qz1bd9 Qz1bdc Qz1bd2.

Import Qz1bdd Qz126e Qz101e Qz1230.

Import Qzdca Qz1533 Qzdcb Qzdcd Qzd72 Qzdcc Qz137b Qzd52.
Local Opaque evaluate guest_table guestAst.

Import Qz1bde Qz86 Qz1544 Qze0 Qz4f5 Qzef Qzdd2 Qz1547.

Import Qz1d55 Qz1d56.

Import Qz1d57 Qz1bda Qz123d Qz1218 Qz1bc3.
Definition journal_name (del:bool):=if del then strlit "jdel" else strlit "jset".
Definition table_update f:=bool_decide(f=strlit "htab_set" \/ f=strlit "htab_del").
Definition table_update_sites {F} root(en:state 64 F)addr:=forall site s f args b ls rt,
reached root en site s ->calls_here site f args ->table_update f=true ->Qz81.entry_call s f args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Definition journal_params(del:bool):list(varname*shape):=
[(strlit "t",One);(strlit "key",One)]++ (if del then [] else [(strlit "value",One)]).
Example jname_declaration:forall del,FLOOKUP guest_table(journal_name del)=Some(journal_params del,(journal_root del,One)).
Proof. destruct del;vm_compute;reflexivity. Qed.
Example journal_sources:forall del,bodyof(journal_name del)=journal_root del /\List.In(journal_name del)bulkF1.
Proof. destruct del;split;[vm_compute;reflexivity|repeat first[left;reflexivity|right]|vm_compute;reflexivity|repeat first[left;reflexivity|right]]. Qed.
Definition journal_read_call f:=member_name(map strlit["htab_get";"trap_with";"alloc"])f.
Example journal_read_checks:forall p,checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "htab_get")=true /\
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "trap_with")=true /\
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "alloc")=true.
Proof. intro p;vm_compute;repeat split;reflexivity. Qed.
Example journal_lexical_calls:forall del,forallb(fun f=>journal_read_call f || table_update f ||
bool_decide(f=strlit "memcpy"))(callees(journal_root del))=true.
Proof. destruct del;vm_compute;reflexivity. Qed.

Theorem journal_update_writes input ctxt s0 k del p s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start p s ->calls_here p(journal_name del)args ->
Qz81.entry_call s(journal_name del)args b ls rt ->scratchStart<=w2n addr ->
table_update_sites (journal_root del)(set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Sites.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C0 _ _ At)as C.
destruct args as[|a args].
{ exfalso;destruct Enter as(vs & Av & L & _);injection Av as <-.
unfold lookup_code in L;rewrite C,jname_declaration in L;destruct(_ && _)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_ & Shapes);apply bool_decide_spec in Shapes;destruct del;inversion Shapes. }
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat (strlit "t")a C Enter (jname_declaration del)
eq_refl eq_refl)as(tab & -> & _ & T).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Origin.
set(en:=set_locals ls(dec_clock s))in *.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(site & st & f & xs & body & loc & sh & Lex & Call & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v;exact(initialized_journal_store input ctxt s0 k del en u tab addr _ _ dst v D Origin T High L).
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(journal_root del))=true)by(destruct del;reflexivity).
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(lreach_reached _ _ _ _ Lex)as Site.
pose proof(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex) Call)as In.
pose proof((proj1(forallb_forall _ _))(journal_lexical_calls del) f In)as Class.
assert(S:table_writes_separate body(set_locals loc(dec_clock st))addr).
{ apply orb_true_iff in Class as[Class|Eq].
- apply orb_true_iff in Class as[Read|Table];[|exact(Sites _ _ _ _ _ _ _ Site Call Table Entry)].
refine(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (journal_root del) en addr C _ 12
site st f xs body loc sh Site Call _ Entry);[intros;discriminate|].
unfold journal_read_call,member_name in Read;apply existsb_exists in Read as(g & InG & Eq);apply bool_decide_spec in Eq;subst g.
destruct InG as[<-|[<-|[<-|[]]]];apply journal_read_checks.
- apply bool_decide_spec in Eq;subst f;destruct(journal_sources del)as(Bd & G).
exact(initialized_bulk_copy input ctxt s0 k (journal_name del) en site st xs body loc sh addr D G
ltac:(now rewrite Bd) ltac:(now rewrite Bd) Call Entry High). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.

Import Qz1d5a Qz1d5b Qz1d61 Qz1270.
Definition journal_table_layouts {F} root(en:state 64 F):=forall site s f args b ls rt,
reached root en site s ->calls_here site f args ->table_update f=true ->Qz81.entry_call s f args b ls rt ->
if bool_decide(f=strlit "htab_del") then exists r,del_ready(set_locals ls(dec_clock s))r
else exists hp r,set_ready(set_locals ls(dec_clock s))hp r.

Lemma journal_table_layouts_sound input ctxt s0 k root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start root en ->scratchStart<=w2n addr ->journal_table_layouts root en ->table_update_sites root en addr.
Proof.
intros D start Origin High Tables site s f args b ls rt Visit Here Kind Enter.
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin)as C.
specialize(Tables site s f args b ls rt Visit Here Kind Enter).
destruct(bool_decide(f=strlit "htab_del"))eqn:Del in Tables.
2:{ unfold table_update in Kind;apply bool_decide_spec in Kind;destruct Kind as[->|Eq].
- exact(initialized_high_insertion input ctxt s0 k s args b ls rt addr D Enter
(entry_reached _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Origin Visit)Here Enter) High Tables).
- subst f;discriminate Del. }
apply bool_decide_spec in Del;subst f;destruct Tables as(r & Ready).
exact(delete_writes_below_scratch s args b ls rt addr r (path_code _ _ C _ _ Visit) Enter Ready High).
Qed.

Theorem initialized_journal_sites input ctxt s0 k root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start root en ->scratchStart<=w2n addr ->journal_table_layouts root en ->
forall site s f args b ls rt,reached root en site s ->calls_here site f args ->nonce_journal_call f=true ->
Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin High Layouts;pose proof(journal_table_layouts_sound input ctxt s0 k root en addr D Origin High Layouts)as Tables.
intros site s f args b ls rt Site Here Class Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin Site)as At.
assert(J:forall del,f=journal_name del ->table_writes_separate b(set_locals ls(dec_clock s))addr).
{ intros del ->;apply(journal_update_writes input ctxt s0 k del site s args b ls rt addr D At Here Enter High).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(path_code _ _ C _ _ At)(jname_declaration del)Look)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Inside.
intros p u g xs body loc sh Visit Call Kind Entry;exact(Tables _ _ _ _ _ _ _
(reached_trans _ _ _ _ _ _ Inside Visit) Call Kind Entry). }
unfold nonce_journal_call,member_name in Class;apply existsb_exists in Class as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct In as[<-|[<-|[<-|[]]]];[exact(Tables _ _ _ _ _ _ _ Site Here eq_refl Enter)|exact(J false eq_refl)|exact(J true eq_refl)].
Qed.
End Qz1d62.

Module Qz1d63.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d59 Qz1d58 Qz1d62 Qz1d57 Qz1d56 Qzd52 Qzdcd Qz1e Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23 Qz81 Qze1 Qze97 Qze99 Qze98 Qzc08 Qz670 Qz159 Qz1270 Qz137b Qz1d4a Qz4f Qz1 Qz123d Qze50.
Open Scope N_scope.
Local Opaque evaluate.

Definition journal_target_layout {F}(en:state 64 F):=exists hp log r,
heap_ptr_at en hp /\FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
has_word en(strlit "t")(table_address r) /\reusable_instance_ready en hp r /\
forall base size,instance_segments r base size ->segment_apart log journal_bytes base size.

Theorem journal_target_updates input ctxt s0 k del en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(journal_root del)en ->journal_target_layout en ->
journal_table_layouts(journal_root del)en.
Proof.
intros D start Origin(hp & log & r & Hp & J & T & Row & Apart) site s f args b ls rt Visit Here Kind Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(reached_journal_entry_layout start en (journal_root del) M(declaration_base _ _ _ D)
ltac:(destruct del;[right|left];reflexivity) Origin)as(h & log' & H' & Hi & Log & J' & Cap).
unfold heap_ptr_at in H',Hp;rewrite Hp in H';injection H' as <-;rewrite J in J';injection J' as <-.
unfold table_update in Kind;apply bool_decide_spec in Kind.
destruct(journal_mutation_frame en s del hp log (table_address r) site f args (proj1 Me) Hp Hi J Cap
ltac:(pose proof(w2n_lt heap_limit);lia) T Visit Here Kind)as(-> & -> & Named & next & Ptr & Bound & Frame).
set(entry:=set_locals ls(dec_clock s)).
assert(HereRow:reusable_instance_ready entry next r).
{ destruct Row as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame en entry hp next (table_address r)(table_bytes r)(table_stride r)(table_lanes r)
(table_arrays_at r) Contents (proj1 Bound) Width eq_refl (eq_trans(proj2 Ms)(eq_sym(proj2 Me)))
(reached_byte_order _ _ _ _ Visit) _).
intros base size a Seg Cell;destruct(Apart base size Seg)as[Low|High];
pose proof(reusable_table_contents_segments en hp _ _ _ _ Contents Base Wide base size Seg)as(_ & _ & End);
change(memory s a=memory en a);apply Frame;unfold contained_word in Cell;[left;lia|lia|left;lia|lia]. }
assert(Name:has_word entry(strlit "t")(table_address r)).
{ destruct del;cbn[mutation_name mutation_args]in Enter;
[destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat _ _ (proj1 Ms) Enter hd_lookup eq_refl eq_refl)as(w & _ & V & N)|
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat _ _ (proj1 Ms) Enter hs_lookup eq_refl eq_refl)as(w & _ & V & N)];
change(FLOOKUP(locals s)(strlit "t")=Some(ValWord w))in V;rewrite Named in V;injection V as <-;exact N. }
destruct del.
- change(exists r,del_ready entry r);exists r;split;[exact(proj1 Ms)|split;[exact Name|exists next;exact HereRow]].
- change(exists hp r,set_ready entry hp r);exists next,r;split;[exact Ms|split;[exact Name|split;[exact Ptr|exact(conj(proj2 Bound)HereRow)]]].
Qed.
End Qz1d63.

Module Qz1d64.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d63 Qz1d62 Qz1d58 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz150a Qzfcf SiteEm Qz1010 Qz1218 Qz81 Qz31e Qze1 Qz1e Qz18 Qz3 Qz5 Qz2ac Qz1270 Qz101e.
Open Scope N_scope.
Local Opaque evaluate.

Definition forwarded_update (p:prog 64):=match p with
| panLang.Call _ f xs | DecCall _ _ f xs _ =>
bool_decide(f=strlit "htab_del") || match xs with
| Var Local t::_=>bool_decide(f=strlit "htab_set") &&bool_decide(t=strlit "t")
| _=>false end
| _=>false end.

Example delegation_update_scope:
forallb(fun f=>memb f sender_callees)(callees deleg_body)=true /\
forallb(fun g=>forallb(fun f=>memb f sender_callees)(callees(bodyof g)))sender_callees=true /\
forallb(fun p=>negb(forwarded_update p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=journal_name false \/ g=journal_name true) ||
forallb(fun p=>negb(forwarded_update p))(subs(bodyof g))) sender_callees=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem forwarded_journal_origin {F}(en s:state 64 F) site:
code en=guest_table ->reached deleg_body en site s ->forwarded_update site=true ->
exists del u,reached deleg_body en (journal_root del)u /\ lreach(journal_root del)u site s.
Proof.
intros C Visit Mark;destruct delegation_update_scope as(A & B & No & Class).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(forwarded_update site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;destruct K as[->| ->];[exists false|exists true];
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(forwarded_update site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qz1d64.

Module Qz1d65.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d64 Qz1d63 Qz1d62 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qz137b Qz1d5a Qz1270 Qz101e Qz1218 Qz1010 Qz18 Qz5 Qz3 Qz1bd9.
Open Scope N_scope.
Local Opaque evaluate.

Definition authorization_table_inputs {F}(en:state 64 F):=
(forall del u,reached deleg_body en (journal_root del)u ->journal_target_layout u) /\
forall site s args b ls rt,reached deleg_body en site s ->calls_here site(strlit "htab_set")args ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
Qz81.entry_call s(strlit "htab_set")args b ls rt ->exists hp r,set_ready(set_locals ls(dec_clock s))hp r.

Theorem authorization_table_inputs_sound input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->authorization_table_inputs en ->journal_table_layouts deleg_body en.
Proof.
intros D start Root (Journal & Other) site s f args b ls rt Visit Here Kind Enter.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as C.
destruct(forwarded_update site)eqn:Forward.
- destruct(forwarded_journal_origin en s site C Visit Forward)as(del & u & At & L).
exact(journal_target_updates input ctxt s0 k del u D(reached_trans _ _ _ _ _ _ Root At)(Journal del u At)
site s f args b ls rt (lreach_reached _ _ _ _ L) Here Kind Enter).
- unfold table_update in Kind;apply bool_decide_spec in Kind;destruct Kind as[->| ->].
+ destruct(sender_setter site)eqn:Sender.
* exact(sender_setter_ready input ctxt s0 k en site s args b ls rt D Root Visit Sender Here Enter).
* destruct(recipient_setter site)eqn:Recipient;[|exact(Other _ _ _ _ _ _ Visit Here Forward Sender Recipient Enter)].
exact(recipient_setter_ready input ctxt s0 k en site s args b ls rt D Root Visit Recipient Here Enter).
+ destruct site;try contradiction;destruct Here as[-> _];discriminate Forward.
Qed.
End Qz1d65.

Module Qz1d66.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d65 Qz1d64 Qz1d4e Qz1d50 Qzfcf SiteEm Qz1218 Qz1010 Qzab0 Qz81 Qz31e Qze1 Qz18 Qz5 Qz3 Qz8c.
Open Scope N_scope.
Local Opaque evaluate.

Definition remaining_set_args (p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>
if bool_decide(f=strlit "htab_set") &&negb(forwarded_update p ||sender_setter p ||recipient_setter p)
then [xs] else []
|_=>[]end.
Definition delegation_nodes:=subs deleg_body++List.flat_map(fun g=>subs(bodyof g))sender_callees.
Definition delegated_set_arguments:=Eval vm_compute in List.flat_map remaining_set_args delegation_nodes.

Definition delegation_table_operand (x:exp 64):=
x=Var Local(strlit "written") \/x=Var Local(strlit "set_for") \/
x=gas_load(strlit "bs")72 \/x=gas_load(strlit "ts")8 \/x=gas_load(strlit "ts")24 \/
x=gas_load(strlit "ts")40 \/x=gas_load(strlit "ev")168.
Example delegated_set_arguments_checked:
List.Forall(fun xs=>exists x key value,xs=[x;key;value] /\delegation_table_operand x)delegated_set_arguments.
Proof.
repeat (apply List.Forall_cons;[eexists; eexists; eexists;split;[reflexivity|unfold delegation_table_operand;
repeat first[left;reflexivity|right];reflexivity]|]);apply List.Forall_nil.
Qed.

Lemma in_concatenated_sites {A B}(f:A->list B)l x y:
List.In x l ->List.In y(f x) ->List.In y(List.flat_map f l).
Proof. intros I J;apply List.in_flat_map;exists x;exact(conj I J). Qed.

Theorem remaining_setter_argument {F}(en s:state 64 F)site xs:
code en=guest_table ->reached deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
exists x key value,xs=[x;key;value] /\delegation_table_operand x.
Proof.
intros C Visit H Fw S R;destruct delegation_update_scope as(A & B & _).
assert(Node:List.In site delegation_nodes).
{ destruct(reached_closure deleg_body en sender_callees C
(fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig) f I))
_ _ Visit)as[L|(g & Ig & Ip)];apply List.in_or_app.
- left;exact(lreach_sub _ _ _ _ L).
- right;exact(in_concatenated_sites (fun n=>subs(bodyof n))sender_callees g site Ig Ip). }
apply(proj1(List.Forall_forall _ _)delegated_set_arguments_checked).
change(List.In xs(List.flat_map remaining_set_args delegation_nodes));apply(in_concatenated_sites remaining_set_args delegation_nodes site xs Node).
unfold remaining_set_args;rewrite Fw,S,R;destruct site;try contradiction;destruct H as[-> ->];left;reflexivity.
Qed.
End Qz1d66.

Module Qz1d67.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d64 Qz1d4e Qz1d62 Qz1541 Qz1d57 Qz1543 Qzfcf SiteEm Qz1010 Qz1218 Qzab0 Qz81 Qz31e Qze1 Qz1e Qz150a Qz18 Qz3 Qz5 Qz2ac Qz1270 Qz101e Qz31f Qz318 Qz173 Qz123d Qz1 Qz184 Qze3.
Open Scope N_scope.
Local Opaque evaluate.


Import lemmas.
Definition delegation_jset_args (args:list(exp 64)):=match args with
| panLang.Load One(Op asm.Add[Var Global g;Const off])::_ => bool_decide(g=strlit "ts") && ((w2n off=?16) || (w2n off=?48))
| _=>false end.
Lemma delegation_field_arg x xs:delegation_jset_args(x::xs)=true ->
x=journal_table_field 16 \/x=journal_table_field 48.
Proof.
cbn[delegation_jset_args];intros K.
repeat lazymatch type of K with (match ?q with _=>_ end = true)=>destruct q;try discriminate end.
apply andb_true_iff in K as[G O];apply bool_decide_spec in G;subst.
apply orb_true_iff in O as[O|O];apply N.eqb_eq in O;[left|right];
match type of O with w2n ?off=_=>rewrite <-(n2w_w2n off),O end;reflexivity.
Qed.
Definition delegation_jset_site (p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>negb(bool_decide(f=strlit "jset")) ||delegation_jset_args xs
|_=>true end.
Example delegation_jset_check:
forallb delegation_jset_site(subs deleg_body)=true /\
forallb(fun g=>forallb delegation_jset_site(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegation_jset_slot {F}(en u:state 64 F)tx:
code en=guest_table ->reached deleg_body en (journal_root false)u ->
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
exists tab,has_word u(strlit "t")tab /\(leaf_table_slot u tx 16 tab \/leaf_table_slot u tx 48 tab).
Proof.
intros C Visit Ts;destruct journal_origin_checks as(Names & Parents & _).
destruct(reached_incoming journal_function_start(fun _=>false)Qz1541.journal_name Names Parents
deleg_body en u (journal_root false) C eq_refl eq_refl Visit eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
pose proof(path_code _ _ C _ _ Prior)as Cs.
assert(Name:f=strlit "jset").
{ unfold Qz1541.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[reflexivity|].
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs (jname_declaration true)Look)as Bad;discriminate Bad. }
subst f;destruct delegation_update_scope as(A & B & _);destruct delegation_jset_check as(R & All).
assert(Ok:delegation_jset_site p=true).
{ destruct(reached_closure deleg_body en sender_callees C
(fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig) f I))
_ _ Prior)as[L|(g & Ig & Ip)].
- exact(proj1(forallb_forall _ _)R _ (lreach_sub _ _ _ _ L)).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)All _ Ig) _ Ip). }
assert(K:delegation_jset_args xs=true).
{ destruct p;try contradiction;destruct Here as[-> ->];exact Ok. }
destruct xs as[|x xs];[discriminate K|];apply delegation_field_arg in K.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 0%nat (strlit "t")x Cs Enter
(jname_declaration false)eq_refl eq_refl)as(tab & _ & V & T).
exists tab;split;[exact T|];destruct K as[->| ->];[left|right];apply(loaded_journal_slot s);assumption.
Qed.
End Qz1d67.

Module Qz1d68.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d67 Qz1d63 Qz1d57 Qz81 Qze1 Qz1e Qzab0 Qzf0d Qz1542 Qzd65 Qze97 Qz8c5 Qz4f Qz159 Qz31e Qz6a5 Qz1 Qzdcd Qzd52 Qz184 Qz1270 Qz101e Qz18 Qz3 Qz5 Qzc08 Qz670.
Open Scope N_scope.
Local Opaque evaluate.

Theorem catalog_slot_row {F}(en:state 64 F)bs tx msg fence first owns tab:
runtime_tables_owning en bs tx msg fence first owns ->
runtime_catalog_slot en bs tx msg tab ->exists hp r,
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready en hp r /\apart_from owns r.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & Fit & _ & _ & _ & _ & _ & _ & _ & B & T & W & Group & _)
(base & specs & spec & Which & Member & Slot).
assert(Row:exists r,List.In r ((old++fresh)++warm) /\table_address r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(catalog_member_address en bs _ _ spec tab B Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address en tx _ _ spec tab T Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address en msg _ _ spec tab W Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;auto|exact E]. }
destruct Row as(r & I & Address);destruct(proj1 Group r I)as(Ready & Apart).
exists hp,r;auto.
Qed.

Theorem journal_slot_layout {F}(en:state 64 F)bs tx msg fence first owns log tab:
runtime_tables_owning en bs tx msg fence first owns ->owns log journal_bytes ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->has_word en(strlit "t")tab ->
runtime_catalog_slot en bs tx msg tab ->journal_target_layout en.
Proof.
intros Tables Log G T Slot;destruct(catalog_slot_row en bs tx msg fence first owns tab Tables Slot)
as(hp & r & Ptr & Fit & <- & Ready & Apart).
exists hp,log,r;exact(conj Ptr(conj G(conj T(conj Ready(fun b n S=>Apart _ _ _ _ Log S))))).
Qed.

Theorem delegated_jset_layout {F}(en u:state 64 F)bs tx msg fence first owns log:
code en=guest_table ->reached deleg_body en (journal_root false)u ->
runtime_tables_owning u bs tx msg fence first owns ->owns log journal_bytes ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->journal_target_layout u.
Proof.
intros C Visit Tables O G.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(delegation_jset_slot en u tx C Visit Ts)as(tab & Named & Slots).
apply(journal_slot_layout u bs tx msg fence first owns log tab Tables O G Named).
destruct Slots as[Slot|Slot];[exists tx,tx_rows,(Build_record_table 16 20 24 32)|exists tx,tx_rows,(Build_record_table 48 32 32 8)];
split;[right;left;auto|split;[cbn;tauto|exact Slot]|right;left;auto|split;[cbn;tauto|exact Slot]].
Qed.
End Qz1d68.

Module Qz1d69.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d66 Qz1d68 Qz1d4b Qz1d4e Qz1d50 Qz1d64 Qzab0 Qz1270 Qz101e Qz18 Qz3 Qz5 Qz81 Qz31e Qze1 Qzf0d Qz1542 Qzd65 Qze97 Qz8c5 Qz6a5 Qz1 Qz184 Qz1d4a Qz8c Qzd4 Qz874 Qz6aa Qz123d Qz2ac Qz19d2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate.

Definition setter_row_input {F}(s e:state 64 F)(x:exp 64):=match x with
|Var Local name=>exists tab lo,sourceBase<=w2n tab /\has_word s name tab /\table_state s lo tab 20 24
|_=>exists bs tx msg fence first owns,runtime_tables_owning e bs tx msg fence first owns /\
(x=gas_load(strlit "ev")168 ->forall tab,eval s x=Some(ValWord tab) ->leaf_table_slot e msg 152 tab)
end.

Lemma loaded_global_slot {F}(s:state 64 F)g p off tab:
FLOOKUP(globals s)g=Some(ValWord p) ->eval s(gas_load g off)=Some(ValWord tab) ->leaf_table_slot s p off tab.
Proof.
intros G Read;destruct(table_field_loaded s g off _ Read)as(holder & w & Gl & Dom & Slot & E).
rewrite G in Gl;injection Gl as <-;injection E as <-;exact(conj Dom Slot).
Qed.

Theorem remaining_setter_rows {F}(en s:state 64 F)site xs b ls rt:
mapped en ->reached deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
Qz81.entry_call s(strlit "htab_set")xs b ls rt ->
(forall x key value,xs=[x;key;value] ->setter_row_input s(set_locals ls(dec_clock s))x) ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Visit Here Fw S R Enter Input;pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(remaining_setter_argument en s site xs(proj1 M)Visit Here Fw S R)as(x & key & value & -> & Cases).
specialize(Input x key value eq_refl).
destruct Cases as[->|[->|Fields]].
- destruct Input as(tab & lo & Base & T & St);exact(authorization_table_setter s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct Input as(tab & lo & Base & T & St);exact(authorization_table_setter s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat(strlit "t")x(proj1 Ms)Enter hs_lookup eq_refl eq_refl)
as(tab & _ & V & T).
set(e:=set_locals ls(dec_clock s))in *.
assert(Facts:exists bs tx msg fence first owns,runtime_tables_owning e bs tx msg fence first owns /\runtime_catalog_slot e bs tx msg tab).
{ destruct Fields as[->|[->|[->|[->| ->]]]];destruct Input as(bs & tx & msg & fence & first & owns & Tables & Warm);
exists bs,tx,msg,fence,first,owns;split;try exact Tables;
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
- exists bs,(block_rows++[account_index_table]),account_index_table;split;[auto|split;[apply List.in_or_app;right;now left|exact(loaded_global_slot s _ bs 72 tab Bs V)]].
- exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 8 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 24 52 56 32);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 24 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 40 tab Ts V)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Warm eq_refl tab V)]]. }
destruct Facts as(bs & tx & msg & fence & first & owns & Tables & Slot).
destruct(catalog_slot_row e bs tx msg fence first owns tab Tables Slot)as(hp & r & Ptr & Fit & <- & Ready & Apart).
exists hp,r;exact(conj Ms(conj T(conj Ptr(conj Fit Ready)))).
Qed.
End Qz1d69.

Module Qz1d6a.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz60c Qz479 Qz5f3 Qz365 Qz81 Qze1 Qz31e Qz477 Qz55 Qz5 Qz1010 Qz73 Qz473 Qz478.


Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1483 Qz1715 Qzfcf SiteEm Qz1218.
Section Prefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variables(leaf callee_mark:prog 64->bool)(callee:funname->bool).
Hypothesis same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f xs,callee f=true ->calls_here p f xs ->preserves_lexical_invocation root start P p f xs.
Hypothesis scope:forallb(fun p=>negb(leaf p) || forallb(fun q=>negb(callee_mark q))(subs p))(subs root)=true.
Theorem marked_lexical_invariant q t:
invariant_check leaf callee root=true ->P start ->lreach root start q t ->callee_mark q=true ->P t.
Proof.
intros Check Init At Mark.
assert(Both:forall p s,lreach root start p s ->lreach p s q t ->invariant_check leaf callee p=true /\ P s).
{ intros p s Path;induction Path as[|p s x v Path IH Edge];intros Tail;[auto|].
pose proof(join_lexical_paths _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lr0 _ _) Edge)Tail)as From.
destruct(IH From)as(Q & Own).
assert(Off:leaf p=false).
{ pose proof(proj1(forallb_forall _ _)scope _ (lreach_sub _ _ _ _ Path))as G.
apply orb_true_iff in G as[G|G];[exact(proj1(negb_true_iff _)G)|].
pose proof(proj1(forallb_forall _ _)G _ (lreach_sub _ _ _ _ From))as Bad.
change(negb(callee_mark q)=true)in Bad;rewrite Mark in Bad;discriminate. }
clear IH From Tail;rename x into next.
destruct Edge;cbn[invariant_check]in Q;rewrite Off in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s (set_var x val s) eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(lexical_phrase_check root start P same leaf callee leaves calls p A s None u
(lrs _ _ _ _ _ _ Path(l_seql p q0 s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s (dec_clock s) eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[invariant_check];rewrite Off,Ord,B;reflexivity|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+ exact(lexical_phrase_check root start P same leaf callee leaves calls p B (dec_clock s) None u
(lrs _ _ _ _ _ _ Path(l_wbody g p s w H H0 H1))(same s (dec_clock s) eq_refl Own)H2 Logic.I).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u (set_var key val(set_locals(locals s)u)) eq_refl).
exact(calls(DecCall key sh f args _)f args Ready(conj eq_refl eq_refl)
s body ls rt (Some(panSem.Return val))u Path Own H H0 Logic.I). }
exact(proj2(Both q t At(lr0 _ _))).
Qed.
End Prefix.
End Qz1d6a.

Module Qz1d6b.
Import Base.
Import panLang.
Import panSem panProps.
Import Qz1483 Qz60c Qz81 Qze1 Qz55 Qz18 Qze3 Qz7ca Qz5 Qz1010 Qz105f Qz31e Qz2ac.
Import Qz1d6a Qzfcf SiteEm Qz1218 Qz477.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variables (leaf mark:prog 64->bool)(callee:funname->bool).
Theorem observed_marked_heap q t:
mapped start ->invariant_check leaf callee root=true ->
forallb(fun p=>negb(leaf p) || forallb(fun q=>negb(mark q))(subs p))(subs root)=true ->
(forall p,leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p) ->
(forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start P p f args) ->
P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Check Scope Leaves Calls Init At Mark.
set(Q:=fun s:state 64 F=>forall u,memory_globals u=memory_globals s ->memaddrs u=memaddrs start ->be u=be start ->P u).
assert(Same:forall s t,memory_globals t=memory_globals s ->Q s ->Q t).
{ intros s v E Hold u Eu;rewrite E in Eu;exact(Hold u Eu). }
assert(Domain:forall p z,lreach root start p z ->memaddrs z=memaddrs start /\be z=be start).
{ intros p z R;pose proof(lreach_reached _ _ _ _ R)as Path;split;[rewrite(proj2(path_mapped _ _ _ _ M Path));exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ Path)]. }
assert(Work:forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start Q p f args).
{ intros p f args A H s body ls rt r z Site Inv Enter E Flow u Obs Dom Byte.
destruct(Domain _ _ Site)as(D & B).
pose proof(Calls p f args A H s body ls rt r z Site (Inv s eq_refl D B) Enter E Flow)as End.
destruct(evaluate_invariants _ _ _ _ E)as(Dz & _ & Bz & _).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
assert(Leaf:forall p,leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start Q p).
{ intros p On s o z Path Live Run Flow u Obs Dom Byte.
destruct(Domain _ _ Path)as(D & B).
pose proof(Leaves p On s o z Path (Live s eq_refl D B) Run Flow)as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
pose proof(marked_lexical_invariant root start Q leaf mark callee Same Leaf Work Scope q t Check
(fun u MG D B=>locality start u MG D B Init) At Mark)as Finish.
exact(Finish t eq_refl (proj1(Domain _ _ At))(proj2(Domain _ _ At))).
Qed.
End Heap.
End Qz1d6b.

Module Qz1d6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Definition pair_setter(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with Var Local n::_=>
bool_decide(f=strlit "htab_set") &&(bool_decide(n=strlit "written")||bool_decide(n=strlit "set_for"))
|_=>false end|_=>false end.
Example pair_local_scope:
forallb(excluded_entry pair_setter sender_member)(functions guestAst)=true /\
(keeps_local(strlit "written")after_set_for && nobind(strlit "written")after_set_for=true) /\
(keeps_local(strlit "set_for")after_set_for && nobind(strlit "set_for")after_set_for=true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma pair_member_input {F}(s e:state 64 F)written second name tab:
authorization_tables s written second ->(tab=written \/tab=second) ->has_word s name tab ->
setter_row_input s e (Var Local name).
Proof.
intros(hp & a & b & Ptr & Al & Max & Gr) InTab Named.
assert(I:exists ar,List.In(auth_row tab ar)[auth_row written a;auth_row second b]).
{ destruct InTab as[->| ->];[exists a;now left|exists b;right;now left]. }
destruct I as(ar & Member);pose proof(proj1(proj1 Gr _ Member))as Ready.
pose proof Ready as(Base & _ & _ & Contents).
exists tab,tab;split;[exact Base|split;[exact Named|]].
exists hp,ar;split;[exact Ptr|split;[exact Al|split;[exact Max|split;[exact Contents|]]]].
assert(A:apart_from(below_owns tab tab)(auth_row tab ar)).
{ intros d len c k (-> & ->) Seg;left;pose proof(proj1(instance_span s hp _ c k Ready Seg))as Low;
change(w2n tab<=w2n c)in Low;lia. }
exact(proj1(apart_as_segments _ _)A tab (w2n tab-w2n tab)(conj eq_refl eq_refl)).
Qed.

Definition local_pair_carry {F}(en:state 64 F):=forall gate written second site s xs,
lreach deleg_body en after_set_for gate ->lreach after_set_for gate site s ->
pair_setter site=true ->calls_here site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
authorization_tables gate written second ->authorization_tables s written second.

Theorem local_authorization_rows input ctxt s0 k en site s name key value e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->recipient_key_below en ->local_pair_carry en ->
reached deleg_body en site s ->calls_here site(strlit "htab_set")[Var Local name;key;value] ->
sender_setter site=false ->recipient_setter site=false ->(name=strlit "written" \/name=strlit "set_for") ->
setter_row_input s e(Var Local name).
Proof.
intros D start Root Keys Carry Visit Here S R Names.
assert(M:pair_setter site=true)by(destruct site;try contradiction;destruct Here as[-> ->];destruct Names as[->| ->];reflexivity).
destruct pair_local_scope as(Closed & KW & KS).
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
pose proof(marked_delegation_lexical pair_setter en s site Closed C Visit M)as Lex.
destruct(reached_local_pair input ctxt s0 k en site s _ D Root Lex Here S R Keys)
as(gate & tab & second & P & Path & Order & Pair & First & Second).
pose proof(Carry gate tab second site s _ P Path M Here Order First Second Pair)as Live.
destruct Names as[->| ->].
- apply(pair_member_input s e tab second _ tab Live (or_introl eq_refl));unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ KW Path);exact First.
- apply(pair_member_input s e tab second _ second Live (or_intror eq_refl));unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ KS Path);exact Second.
Qed.

Lemma pair_setter_name site x key value:
calls_here site(strlit "htab_set")[x;key;value] ->pair_setter site=true ->
exists name,x=Var Local name /\(name=strlit "written" \/name=strlit "set_for").
Proof.
destruct site;cbn[calls_here];try contradiction;intros[-> ->];destruct x;try discriminate;
match goal with |- context[Var ?sc _]=>destruct sc end;try discriminate;
cbn[pair_setter];intros P;apply andb_true_iff in P as(_ & N);apply orb_true_iff in N;
eexists;split;first [reflexivity|destruct N as[N|N];apply bool_decide_spec in N;auto].
Qed.
End Qz1d6c.

Module Qz1d6d.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qzaa3 Qz5 Qz3 Qz81 Qze1 Qz18 Qz173 Qz2ac Qze3 Qz54 Qz67 Qz477 Qz473 Qz123e Qz16f7 Qz378 Qz31e Qz4f Qz159 Qz19d2 Qz107e Qz19cc Qz16a Qz1c Qz17c Qz1 Qz4a Qze0 Qz23.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzab0 Qze50 Qz14f9 Qz165e Qz679 Qz9d Qze0d Qzfd Qzde.
Import Qz1010.
Lemma publisher_allocation_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists b ls rt val z last,Qz81.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "code")val(set_locals(locals s)z)in
lchild code_alloc s first_tail mid /\
evaluate(first_tail,mid)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M E Flow;unfold code_alloc in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
destruct(evaluate(first_tail,_))as[o last]eqn:Rest in E;injection E as <- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply l_cont;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.

Lemma publisher_copy_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(copy_tail,s)=(r,t) ->launch_flow r ->
exists b ls rt v z mid,Qz81.entry_call s(strlit "memcpy")copy_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\state_frame mid=state_frame z /\
evaluate(code_copy,s)=(None,mid) /\evaluate(publish_code,mid)=(r,t).
Proof.
intros M E Flow;unfold copy_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(code_copy,s))as[o mid]eqn:C in E.
assert(Out:launch_flow o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
pose proof C as Run;unfold code_copy in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call s(strlit "memcpy")copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];injection Run as <- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.

Lemma header_byte_then {F}(s t:state 64 F) dst i n tail r:
mapped s ->has_word s code_key dst ->i<3 ->w2n dst+23<=dimword 64 ->
evaluate(Seq(prefix_byte i n)tail,s)=(r,t) ->launch_flow r ->
exists u,evaluate(prefix_byte i n,s)=(None,u) /\evaluate(tail,u)=(r,t) /\
locals u=locals s /\globals u=globals s /\unchanged_around_bytes s u (w2n dst) 23.
Proof.
intros M D Off Fit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(prefix_byte i n,s))as[o u]eqn:B in E.
assert(Out:launch_flow o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
assert(Done:o=None).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(Qz14f9.storebyte_no_return _ _ _ _ _ B).
- change(tag=strlit "EvmErr")in Out;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 0) (prefix_byte i n) eq_refl s u _ (proj1 M) B). }
subst o.
assert(Addr:eval s(code_addr i)=Some(ValWord(dst+n2w i)%w)).
{ unfold code_addr;destruct(N.eqb_spec i 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact D|exact(increment_eval _ _ _ _ D)]. }
exists u;split;[exact B|split;[exact E|]].
apply(byte_write_range (code_addr i) (Const(n2w n)) s u (dst+n2w i)%w (w2n dst) 23 Addr);[rewrite frame_slot_offset by lia;lia|exact B].
Qed.

Lemma publisher_copy_range {F}(s t:state 64 F) dst:
mapped s ->has_word s code_key dst ->w2n dst+23<=dimword 64 ->evaluate(code_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 23.
Proof.
intros M D Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
change(extra.OPT_MMAP(eval s)[increment code_key(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(increment_eval s _ dst _ D)in Args.
destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Addr:w2n(dst+n2w 3)%w=w2n dst+3)by(rewrite frame_slot_offset by lia;reflexivity).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z (dst+n2w 3)%w 20 ret eq_refl eq_refl ltac:(reflexivity) ltac:(lia) Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[exact(eq_trans(f_equal (@globals _ _)Frame)Globals)|]].
intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;apply Cells;lia.
Qed.

Theorem publisher_prefix {F}(s t:state 64 F) hp r:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists mid last,lreach code_alloc s publish_code mid /\has_word mid code_key hp /\
evaluate(publish_code,mid)=(r,last) /\state_frame t=state_frame last /\
heap_ptr_at mid(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s /\be mid=be s /\unchanged_around_bytes s mid (w2n hp) 23.
Proof.
intros M H Max Eval Flow.
destruct(publisher_allocation_flow s t r M Eval Flow)as(b & ls & rt & val & z & last & En & Alloc & Edge & Tail & End).
destruct(alloc_call_frame s z _ b ls rt val (proj1 M) En Alloc)as(dst & nb & Hd & Arg & -> & Mem & Dom & Byte & Code & Keys & Top & Fit & Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as <-;injection Arg as N;subst nb.
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Room:w2n hp+23<=dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 24)));lia).
set(entry:=set_var code_key(ValWord hp)(set_locals(locals s)z))in *.
pose proof(lrs _ _ _ _ _ _ (lr0 _ _) Edge)as Lex.
pose proof(lreach_reached _ _ _ _ Lex)as Path.
change(reached code_alloc s first_tail entry)in Path.
assert(Dst:has_word entry code_key hp)by(unfold has_word,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(header_byte_then entry last hp 0 239 second_tail r (path_mapped _ _ _ _ M Path) Dst ltac:(lia) Room Tail Flow)
as(u0 & B0 & R0 & L0 & G0 & F0).
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run _ _ _ _ B0))as P0.
assert(D0:has_word u0 code_key hp)by(unfold has_word;rewrite L0;exact Dst).
destruct(header_byte_then u0 last hp 1 1 third_tail r (path_mapped _ _ _ _ M P0) D0 ltac:(lia) Room R0 Flow)
as(u1 & B1 & R1 & L1 & G1 & F1).
pose proof(reached_child _ _ _ _ _ _ P0 (seq_right_run _ _ _ _ B1))as P1.
assert(D1:has_word u1 code_key hp)by(unfold has_word;rewrite L1;exact D0).
destruct(header_byte_then u1 last hp 2 0 copy_tail r (path_mapped _ _ _ _ M P1) D1 ltac:(lia) Room R1 Flow)
as(u2 & B2 & R2 & L2 & G2 & F2).
pose proof(reached_child _ _ _ _ _ _ P1 (seq_right_run _ _ _ _ B2))as P2.
assert(D2:has_word u2 code_key hp)by(unfold has_word;rewrite L2;exact D1).

pose proof(path_mapped _ _ _ _ M P2)as Mu.
destruct(publisher_copy_flow u2 last r Mu R2 Flow)as(p & loc & sh & v & fin & mid & Call & Copy & Fr & Copied & Rest).
pose proof(reached_child _ _ _ _ _ _ P2 (seq_right_run _ _ _ _ Copied))as Reached.
destruct(publisher_copy_range u2 mid hp Mu D2 Room Copied)as(L & G & Fcopy).
assert(Named:has_word mid code_key hp)by(unfold has_word;rewrite L;exact D2).
assert(Gl:globals mid=globals z)by(rewrite G,G2,G1,G0;reflexivity).
pose proof(reached_byte_order _ _ _ _ Reached)as Order.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ Lex (l_seqr _ _ _ _ B0))(l_seqr _ _ _ _ B1))(l_seqr _ _ _ _ B2))(l_seqr _ _ _ _ Copied))|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold heap_ptr_at;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[rewrite(proj2(path_mapped _ _ _ _ M Reached)),(proj2 M);reflexivity|split;[exact Order|]]].
intros a Away;rewrite(Fcopy a Away),(F2 a Away),(F1 a Away),(F0 a Away);exact(f_equal(fun m=>m a)Mem).
Qed.

Import Qz170e Qz16af Qz170b.
Theorem registered_publisher_prefix {F}(s t:state 64 F) r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence (w2n first-w2n fence) ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists hp mid last,heap_ptr_at s hp /\lreach code_alloc s publish_code mid /\
has_word mid code_key hp /\evaluate(publish_code,mid)=(r,last) /\state_frame t=state_frame last /\scan mid /\
heap_ptr_at mid(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit /\
unchanged_around_bytes s mid (w2n hp) 23 /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
Proof.
intros scan M Gr Own E Out;pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
destruct(publisher_prefix s t hp r M Ptr Cap E Out)as(mid & last & At & Dst & Tail & Frame & Top & Size & Names & Dom & Byte & Mem).
exists hp,mid,last;split;[exact Ptr|split;[exact At|split;[exact Dst|split;[exact Tail|split;[exact Frame|]]]]].
split;[|exact(conj Top(conj Size (conj Mem Names)))].
refine(registered_scan_message_field s mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp _ 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own Ptr Top (aligned_heap_next _ _) ltac:(lia) _ Dom Byte _).
- intros k InK;apply Names;destruct InK as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- intros a Fit _;exact(Mem a(or_introl Fit)).
Qed.
End Qz1d6d.

Module Qz1d6e.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz1d1a Qz48f Qz491 Qze01.
Import Qz31e Qz1d1b Qzab0 Qzef Qz323.
Import asm.
Import panLang.
Import Qzf7 Qz1d4c Qz1d19 Qz48e Qzde Qz66f Qz672 Qz1c6.
Import extra.
Import Qz1d1c Qz1d4d Qz19d2 Qz5ad.
Import Qz1c7 Qze50 Qz1d4f Qz1d30 Qz4f5.
Import Qz1d51.
Import Qz1d52 Qz477 Qz8b8.
Local Opaque evaluate guest_table.
Definition authorizations_loop:prog 64:=match after_set_for with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq loop _)))=>loop|_=>Skip end.
Definition te_read n:exp 64:=panLang.Load One(increment(strlit "te")(n2w n)).
Example authorization_loop_shape:after_set_for=
Dec(strlit "auths")One(te_read 144)(Dec(strlit "n")One(te_read 152)(Dec(strlit "i")One(Const(n2w 0))
(Seq authorizations_loop (panLang.Return(Const(n2w 0)))))).
Proof. reflexivity. Qed.
Local Opaque authorizations_loop.

Theorem authorization_loop_cut {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop head last te ben auths count r,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in head prefix_base written 20 24 second /\created_table head second stop 20 24 /\scan head /\written_frame s head written /\
reached deleg_body s authorizations_loop head /\evaluate(authorizations_loop,head)=(r,last) /\launch_flow r /\clock t<=clock last /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\gas_cell head te 144=Word auths /\gas_cell head te 152=Word count /\
has_word head(strlit "written")written /\has_word head(strlit "set_for")second /\
has_word head(strlit "msg")msg /\has_word head(strlit "te")te /\has_word head(strlit "benv")ben /\
has_word head(strlit "auths")auths /\has_word head(strlit "n")count /\has_word head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(fresh_authorization_pair deleg_body s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec (reached_root _ _) Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
rewrite authorization_loop_shape in Site,Tail.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached deleg_body s authorizations_loop head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(authorizations_loop,head))as[r z]eqn:E.
assert(Exit:launch_flow r /\state_frame t=state_frame z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first [reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(frame_operand_cell _ _ _ _ ReadA)as(a & La & A);change(has_word gate(strlit "te")a)in La;unfold has_word in La,Lt;rewrite Lt in La;injection La as <-.
destruct(frame_operand_cell _ _ _ _ ReadN)as(a & La & Nn);unfold has_word in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(registered_scan_same_data gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns (path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold has_word in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End Qz1d6e.

Module Qz1d6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.
Import Qz1715 Qz1010.
Definition authorization_writer (f:funname):bool:=existsb (fun g=>bool_decide(f=g))
(List.map strlit ["recover_authority";"warm_address";"validate_authorization_checks";"account_exists";
"charge_state_gas";"charge_gas";"htab_set";"get_pre_state_account";"get_code";"set_code";"increment_nonce"]).
End Qz1d6f.

Module Qz1d70.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import Qz32b Qz1d6d Qz4a.
Definition insert_before_publication:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "set_for");Var Local(strlit "authority");Const(n2w 1)].
Example publisher_parent:sole_parent alloc_code_mark (Seq insert_before_publication code_alloc).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem publisher_identified {F}(start s:state 64 F) q:
code start=guest_table ->reached Qz1e.entry_call start q s ->alloc_code_mark q=true ->q=code_alloc.
Proof.
intros C At Pass;destruct(recover_sole_parent _ _ _ _ _ publisher_parent C At Pass)as(u & Site & Child).
inversion Child;subst;try reflexivity;discriminate Pass.
Qed.
End Qz1d70.

Module Qz1d71.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz1715 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Definition pair_leaf(q:prog 64):=alloc_code_mark q || pure_statement q.
Definition pair_callee f:=authorization_writer f || arithmetic_reader 8 f.



Lemma pair_same_data {F}(s t:state 64 F)written second:
w2n written<=w2n second ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
authorization_tables s written second ->authorization_tables t written second.
Proof.
intros Order Data Dom Byte Pair;pose proof Pair as(hp & a & b & H & A & Cap & _).
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
exact(authorization_tables_frame s t written second hp hp Pair H Top A ltac:(lia) Dom Byte
(fun c _ _=>f_equal(fun m=>m c)(f_equal fst Data))Order).
Qed.




Lemma pair_phrase_rules {F}(start en:state 64 F) root written second:
mapped start ->reached Qz1e.entry_call start root en ->w2n written<=w2n second ->
let P:=fun t:state 64 F=>authorization_tables t written second in
(forall site f xs,authorization_writer f=true ->calls_here site f xs ->
preserves_lexical_invocation root en P site f xs) ->
(forall q,pair_leaf q=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root en P q) /\
(forall q f args,pair_callee f=true ->calls_here q f args ->preserves_lexical_invocation root en P q f args).
Proof.
intros M At Order P Writers;pose proof(path_mapped _ _ _ _ M At)as Mg;split.
- intros q Leaf x o t Lex Live Run Flow;pose proof(lreach_reached _ _ _ _ Lex)as Visit;pose proof(path_mapped _ _ _ _ Mg Visit)as Mx.
apply orb_true_iff in Leaf as[Code|Pure].
+ pose proof(publisher_identified start x q (proj1 M)(reached_trans _ _ _ _ _ _ At Visit)Code)as ->.
pose proof Live as(hp & a & b & H & Al & Max & _).
destruct(publisher_prefix x t hp o Mx H Max Run Flow)as(mid & last & Sub & Name & Pub & End & Top & Size & _ & Dom & Byte & Mem).
assert(Lm:P mid).
{ apply(authorization_tables_frame x mid written second hp _ Live H Top (aligned_heap_next _ _) ltac:(lia) Dom Byte);[intros;apply Mem;left;lia|lia]. }
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Sub)as Within.
assert(Final:P last).
{ refine(mapped_lexical_check publish_code mid P(fun _=>false) authorization_writer
(path_mapped _ _ _ _ Mx(lreach_reached _ _ _ _ Sub))
(fun x y _=>pair_same_data x y written second ltac:(lia)) _ _ _ o last Lm Pub Flow).
- intros p Bad;discriminate Bad.
- intros p f args Write Call u body loc sh r v V Inv Enter E Out;
exact(Writers p f args Write Call u body loc sh r v(join_lexical_paths _ _ _ _ _ _ Within V)Inv Enter E Out).
- vm_compute;reflexivity.
}
exact(pair_same_data last t written second ltac:(lia)(f_equal (@memory_globals _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End)Final).
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data x t written second ltac:(lia)(arithmetic_read_only_sound no_reads no_reads_sound q Pure x t o (proj1 Mx)Run)D B Live).
- intros q f args Allow Call;apply orb_true_iff in Allow as[Write|Read];[exact(Writers q f args Write Call)|].
intros x body ls rt r z Lex Live (vs & Args & Look & _) Run _;pose proof(lreach_code _ _ _ _ (proj1 Mg)Lex)as C.
rewrite C in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data x z written second ltac:(lia)(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z r C Run)D B Live).
Qed.
End Qz1d71.

Module Qz1d72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Example charge_heap_check:forallb(entry_ok(strlit "heap_ptr")fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1d72.

Module Qz1d73.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzfbb Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefe Qz64c Qze97 Qz16fc Qz55 Qz54 Qz123d Qz5 Qz81 Qze98 Qze96 Qze1.
Import lemmas.
Import Qz17cc Qzf0d Qzd60 Qzc0c Qz184 Qz6a5 Qz8c5 Qzd65 Qz1542 Qze05 Qz48e Qz48f Qz1218.

Import Qz1be0 Qz2db Qz2f2 Qz332 Qz31b Qz319 Qz31e Qz1646 Qz5be Qz7c1 Qz3ab Qz197 Qz318 Qz44a Qz454 Qz1483 Qz1010 Qz2ac Qze3 Qz81.

Example recovery_frontier_checks:
check_marks [] recovery_body=true /\ writes_other_heap recovery_body=true /\
excludes_site mem_init_mark after_memory_init recovery_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem recovery_heap_frontier {F}(s t:state 64 F) hp out:
code s=guest_table ->base_addr s=n2w sourceBase ->heap_ptr_at s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(recovery_body,s)=(out,t) ->heap_resumes out ->
exists top,heap_ptr_at t top /\ aligned 3 top /\ w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C Base H Low A Cap Run Resume.
destruct recovery_frontier_checks as(Marks & Pure & No).
assert(Init:heap_in_range s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:releases_in_range_from recovery_body s 0).
{ apply(all_release_values_valid recovery_body s C Marks);intros lower Old key sh tail st Visit Bound.
exact(reached_heap_observer recovery_body s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(heap_run_post recovery_body s 0 C Base Rel (recovery_body,s) (reached_root _ _)Pure _ t Run Resume (N.le_0_l _)Init)
as(top & Top & _ & _ & Al).
assert(Floor:allocated_through (w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(resuming_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h & Ptr & Size).
rewrite Top in Ptr;injection Ptr as <-;exists top;auto.
Qed.

Definition recovery_old_cells {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt out t hp,lreach root gate site u ->
Qz81.entry_call u(strlit "recover_authority")xs b ls rt ->
authorization_tables u written second ->heap_ptr_at u hp ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->
forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell.

Theorem recovery_pair_invocation {F} root(gate:state 64 F)site xs written second:
mapped gate ->base_addr gate=n2w sourceBase ->w2n written<=w2n second ->
recovery_old_cells root gate site xs written second ->
preserves_lexical_invocation root gate(fun t=>authorization_tables t written second)site(strlit "recover_authority")xs.
Proof.
intros M Base Order Cells u b ls rt out t Path Pair Enter Run Good.
pose proof(lreach_reached _ _ _ _ Path)as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Enter)as Id.
change(b=recovery_body)in Id;subst b.
pose proof Pair as(hp & a & d & H & A & Cap & Group).
pose proof(proj1(proj1(proj1 Group _ (or_introl eq_refl))))as BaseW.
change(sourceBase<=w2n written)in BaseW.
pose proof(authorization_tables_floor u written second hp Pair H)as Floor.
assert(Res:heap_resumes out)by(destruct out as[[| | | |v|tag err|event]|];cbn in *;tauto).
destruct(recovery_heap_frontier (set_locals ls(dec_clock u)) t hp out (proj1 Mu)
(eq_trans(path_base_address _ _ _ _ At)Base) H ltac:(lia) A Cap Run Res)as(top & Top & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(authorization_tables_frame u t written second hp top Pair H Top Al Size D B
(Cells u _ ls rt out t hp Path Enter Pair H Run Good)Order).
Qed.
End Qz1d73.

Module Qz1d74.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz19d2 Qz1d1c Qz6a4 Qzc08 Qzc09 Qzd5b Qzc06 Qz670 Qz5ad Qz159 Qz4f Qz4a.
Open Scope N_scope.

Import Qz1be0 Qz1bdf Qz3 Qz1 Qz81 Qzd5f Qz18 Qz1e Qze1 Qz2ac Qz662.

Definition with_authority (owns:word 64->N->Prop) (key b:word 64) n :=
owns b n \/ (b=key /\ n=24).




Theorem set_from_recovered_query {F}(s t:state 64 F) hp owns prefix row suffix key value ret:
instance_group s hp (with_authority owns key)(prefix++row::suffix) ->
List.NoDup(map table_address(prefix++row::suffix)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n key ->w2n key+24<=w2n hp ->table_bytes row=20 ->
(forall a,query_words key 20 a ->contained_word key 24 a) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop (with_authority owns key)(prefix++replace_arrays row new::suffix) /\
forall b n a,other_segments (with_authority owns key)(prefix++suffix)b n ->
contained_word b n a ->memory t a=memory s a.
Proof.
intros Group Unique Bounds Base Room Width Query Hp Al Cap M Tab K V Run.
apply(set_group_member s t hp (with_authority owns key) prefix row suffix key value ret Group Unique).
- intros b n [Owned|(-> & ->)];[exact(Bounds b n Owned)|lia].
- intros cell Q;exists key,24;split;[left;right;auto|apply Query;rewrite <-Width;exact Q].
- rewrite Width;pose proof(w2n_lt hp);lia.
- exact Hp.
- exact Al.
- exact Cap.
- exact M.
- exact Tab.
- exact K.
- exact V.
- exact Run.
Qed.
End Qz1d74.

Module Qz1d75.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz19d2 Qz1d1c Qz6a4 Qzc08 Qzc09 Qzd5b Qzc06 Qz670 Qz5ad Qz159 Qz4f Qz4a.
Open Scope N_scope.

Import Qz1be0 Qz1bdf Qz3 Qz1 Qz81 Qzd5f Qz18 Qz1e Qze1 Qz2ac Qz662.

Import Qz1d74 Qz663 Qz1d1d.


Theorem set_with_peer {F}(s t:state 64 F) hp owns row peer key value ret:
instance_group s hp owns[row;peer] ->table_address row<>table_address peer ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n key ->w2n key+24<=w2n hp ->table_bytes row=20 ->
(forall b n,instance_segments row b n ->segment_apart key 24 b n) ->
(forall a,query_words key 20 a ->contained_word key 24 a) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top a,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_group t top owns[replace_arrays row a;peer] /\
forall b n c,other_segments owns [peer] b n ->contained_word b n c ->memory t c=memory s c.
Proof.
intros(Items & Apart) Ne Bounds Low High Width KeySafe Query Hp Al Cap M Tab K V Run.
set(Y:=other_segments owns [peer]).
destruct(Items row (or_introl eq_refl))as(R & Safe).
destruct(Items peer (or_intror(or_introl eq_refl)))as(P & PSafe).
assert(PeerFit:forall b n,instance_segments peer b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n Seg;destruct P as(B & _ & S & Ct);exact(table_contents_segments _ _ _ _ _ _ Ct B S b n Seg). }
assert(YFit:forall b n,Y b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(p & [<-|[]] & S)];[exact(Bounds b n O)|exact(PeerFit b n S)]. }
assert(Single:instance_group s hp (with_authority Y key) [row]).
{ split;[|intros p q [<-|[]][<-|[]] N;contradiction].
intros p [<-|[]];split;[exact R|];intros b n c k [[O|(p & [<-|[]] & S)]|(-> & ->)] C.
- exact(Safe b n c k O C).
- exact(Apart row peer(or_introl eq_refl)(or_intror(or_introl eq_refl))Ne b n c k S C).
- exact(KeySafe c k C). }
destruct(set_from_recovered_query s t hp Y [] row [] key value ret Single
ltac:(constructor;[intros []|constructor]) YFit Low High Width Query Hp Al Cap M Tab K V Run)
as(top & a & Top & AlTop & Span & G & Keep).
assert(Frame:forall b n c,Y b n ->contained_word b n c ->memory t c=memory s c).
{ intros b n c O C;exact(Keep b n c (or_introl(or_introl O)) C). }
destruct(proj1 G _ (or_introl eq_refl))as(New & NewTableApart).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Pnew:instance_ready t top peer).
{ destruct P as(B & W & S & Ct);split;[exact B|split;[exact W|split;[exact S|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes peer) _ Ct(proj1 Span) W eq_refl D Byte _).
intros b n c Seg C;apply(Frame b n c);[right;exists peer;exact(conj (or_introl eq_refl) Seg)|exact C]. }
assert(Cross:apart_from(instance_segments peer)(replace_arrays row a)).
{ intros b n c k S C;apply(NewTableApart b n c k);[left;right;exists peer;exact(conj (or_introl eq_refl) S)|exact C]. }
exists top,a;split;[exact Top|split;[exact AlTop|split;[exact Span|split;[|exact Frame]]]].
split.
- intros r [<-|[<-|[]]];[split;[exact New|]|exact(conj Pnew PSafe)].
intros b n c k O C;exact(NewTableApart b n c k (or_introl(or_introl O)) C).
- intros p q [<-|[<-|[]]][<-|[<-|[]]] Different;try contradiction;[exact Cross|exact(apart_instances _ _ Cross)].
Qed.

Lemma flip_pair {F}(s:state 64 F)hp owns a b:
instance_group s hp owns[a;b] ->instance_group s hp owns[b;a].
Proof. apply same_table_members;cbn;tauto. Qed.

Theorem set_selected_authorization {F}(s t:state 64 F) hp (X extra:word 64->N->Prop) written second a b tab key ret:
let kept:=fun base len=>X base len \/ extra base len in
instance_group s hp kept[auth_row written a;auth_row second b] ->
(forall p k,kept p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n hp) ->
written<>second ->(tab=written \/tab=second) ->88<=w2n key ->w2n key+24<=w2n hp ->
(forall row,instance_ready s hp row ->table_address row=tab -> forall p k,instance_segments row p k ->segment_apart key 24 p k) ->
(forall c,query_words key 20 c ->contained_word key 24 c) ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top a1 b1,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_group t top kept[auth_row written a1;auth_row second b1] /\
forall p k c,X p k ->contained_word p k c ->memory t c=memory s c.
Proof.
intros kept Gr Fits Ne [->| ->] Low High Away Query H Al Cap M Tab K V Run.
- destruct(set_with_peer s t hp kept (auth_row written a)(auth_row second b)key (n2w 1)ret Gr Ne Fits Low High eq_refl
(Away _ (proj1(proj1 Gr _ (or_introl eq_refl)))eq_refl) Query H Al Cap M Tab K V Run)as(top & a1 & T & A & Bound & Pair & Frame).
exists top,a1,b;split;[exact T|split;[exact A|split;[exact Bound|split;[exact Pair|]]]].
intros p k c O C;exact(Frame p k c (or_introl(or_introl O)) C).
- destruct(set_with_peer s t hp kept (auth_row second b)(auth_row written a)key (n2w 1)ret (flip_pair _ _ _ _ _ Gr)
ltac:(change(second<>written);congruence) Fits Low High eq_refl
(Away _ (proj1(proj1 Gr _ (or_intror(or_introl eq_refl))))eq_refl) Query H Al Cap M Tab K V Run)as(top & b1 & T & A & Bound & Pair & Frame).
exists top,a,b1;split;[exact T|split;[exact A|split;[exact Bound|split;[exact(flip_pair _ _ _ _ _ Pair)|]]]].
intros p k c O C;exact(Frame p k c (or_introl(or_introl O)) C).
Qed.
End Qz1d75.

Module Qz1d76.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz19d2 Qz1d1c Qz6a4 Qzc08 Qzc09 Qzd5b Qzc06 Qz670 Qz5ad Qz159 Qz4f Qz4a.
Open Scope N_scope.

Import Qz1be0 Qz1bdf Qz3 Qz1 Qz81 Qzd5f Qz18 Qz1e Qze1 Qz2ac Qz662.


Import extra.
Import Qz173 Qz1d6e Qz649 Qz101e Qzc14 Qz1010 Qz31e Qz23.

Definition delegation_insert_args (name:mlstring):list(exp 64):=
[Var Local name;Var Local(strlit "authority");Const(n2w 1)].
Example delegation_insert_sites:
allcalls(strlit "htab_set")authorizations_loop=
[delegation_insert_args(strlit "written");delegation_insert_args(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Example delegation_table_locals:
forallb(fun k=>keeps_local k authorizations_loop &&nobind k authorizations_loop)
[strlit "written";strlit "set_for"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem delegation_setter_operands {F}(head u:state 64 F) q args body ls rt written second:
mapped head ->has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->
Qz81.entry_call u(strlit "htab_set")args body ls rt ->
let call:=set_locals ls(dec_clock u) in
body=function_body guestFn_htab_set /\
exists tab key,(tab=written \/tab=second) /\has_word u(strlit "authority")key /\
has_word call(strlit "t")tab /\has_word call(strlit "key")key /\has_word call(strlit "value")(n2w 1).
Proof.
intros M W S Lex Here (vs & Args & Look & Tick) call.
pose proof(lreach_code _ _ _ _ (proj1 M) Lex)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C setter_decl Look)as ->;split;[reflexivity|].
rewrite C in Look;destruct(setter_lookup_words _ _ _ Look)as(tab & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as In;rewrite delegation_insert_sites in In.
assert(Slots:forall k,List.In k [strlit "written";strlit "set_for"] ->FLOOKUP(locals u)k=FLOOKUP(locals head)k).
{ intros k I;exact(lreach_lkeep k _ _ _ _ (proj1(forallb_forall _ _)delegation_table_locals k I) Lex). }
assert(Operands:forall name,args=delegation_insert_args name ->
has_word u name tab /\has_word u(strlit "authority")key /\val=n2w 1).
{ intros name ->.
destruct(mmap_nth _ _ _ 0%nat _ Args eq_refl)as(x & [= <-] & A).
destruct(mmap_nth _ _ _ 1%nat _ Args eq_refl)as(y & [= <-] & B).
destruct(mmap_nth _ _ _ 2%nat _ Args eq_refl)as(z & [= <-] & D).
injection D as Eq;exact(conj A(conj B(eq_sym Eq))). }
exists tab,key;destruct In as[Eq|[Eq|[]]];destruct(Operands _ (eq_sym Eq))as(LocalTab & Auth & ->).
all: split;[|exact(conj Auth(conj T(conj K V)))].
- left;unfold has_word in W,LocalTab;rewrite(Slots _ (or_introl eq_refl)),W in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
- right;unfold has_word in S,LocalTab;rewrite(Slots _ (or_intror(or_introl eq_refl))),S in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
Qed.

Import Qz1d74 Qz1d1d Qz8d6 Qz473 Qz477.
End Qz1d76.

Module Qz1d77.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz19d2 Qz1d1c Qz6a4 Qzc08 Qzc09 Qzd5b Qzc06 Qz670 Qz5ad Qz159 Qz4f Qz4a.
Open Scope N_scope.

Import Qz1be0 Qz1bdf Qz3 Qz1 Qz81 Qzd5f Qz18 Qz1e Qze1 Qz2ac Qz662.

Import Qz1d74 Qz663 Qz1d1d.


Import Qzed2 Qz10e4 Qzd4.
Definition authorization_array_end {F}(s:state 64 F) tab:=
let a:=table_arrays_at(read_table_instance s tab) in w2n(array_order a)+(array_capacity a+1)*8.

Lemma authorization_array_end_bounded {F}(s:state 64 F) hp row:
instance_ready s hp row ->authorization_array_end s (table_address row)<=w2n hp.
Proof.
intros R;unfold authorization_array_end;rewrite(read_reusable_instance s hp row(fresh_instance_is_reusable _ _ _ R)).
destruct R as(_ & _ & _ & _ & _ & _ & _ & Bound & _);exact Bound.
Qed.

Lemma authorization_array_end_frame {F}(s t:state 64 F) tab:
gas_cell t tab 48=gas_cell s tab 48 ->gas_cell t tab 80=gas_cell s tab 80 ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros Ord Cap;unfold authorization_array_end,read_table_instance,read_table_word;cbn[table_arrays_at array_order array_capacity array_half];now rewrite Ord,Cap.
Qed.

Lemma authorization_array_end_apart {F}(s:state 64 F) hp row key:
instance_ready s hp row ->authorization_array_end s (table_address row)<=w2n key ->
forall p k,instance_segments row p k ->segment_apart key 24 p k.
Proof.
intros R End p k Seg;unfold authorization_array_end in End;rewrite(read_reusable_instance s hp row(fresh_instance_is_reusable _ _ _ R))in End.
assert(AtKey:instance_ready s key row).
{ destruct R as(Base & Width & Stride & Min & Ks & Ns & Ord & Size & Shape).
exact(conj Base(conj Width(conj Stride(conj Min(conj Ks(conj Ns(conj Ord(conj End Shape)))))))). }
right;exact(proj2(instance_span s key row p k AtKey Seg)).
Qed.
End Qz1d77.

Module Qz1d78.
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
Import Ast.
Import Qz6b Qz1ac Qz69 Qz18 Qzd0 Qzf0 Qz4d.
Definition fixed_len_cell:=Op asm.Add[Var Local(strlit "arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Lemma fixed_len_address {F}(s:state 64 F) arr idx:has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->
eval s fixed_len_cell=Some(ValWord(slice_address arr idx+n2w 8)%w).
Proof.
intros A I;cbn [fixed_len_cell eval extra.OPT_MMAP];rewrite A,I;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
Qed.
Lemma fixed_address_slice {F}(s t:state 64 F) arr idx p n width hi ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->has_word s(strlit "width")width ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(function_body guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->
exists address,ret=ValWord address /\w2n p<=w2n address /\w2n address+w2n width<=hi.
Proof.
intros M A I Width (P & N) Fit High Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & fin & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One fixed_len_cell]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16))) as[v|] eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One fixed_len_cell)) as[w|] eqn:S in Args;[injection Args as <-|discriminate Args].
destruct(scalar_load_word _ _ _ R) as(a & ->);destruct(scalar_load_word _ _ _ S) as(b & ->).
pose proof(read_cell_word _ _ _ _ (indexed_eval s _ _ _ _ 16 A I) R) as W;change(memory s(slice_address arr idx)=panSem.Word a) in W;rewrite P in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ (fixed_len_address s arr idx A I) S) as W;rewrite N in W;injection W as <-.
rewrite(proj1 M) in Look;destruct(item_slice_contained p n val hi (guest_item_slice p n pc ls rt (dec_clock s) z val M Look Call) Fit High)
as(flag & addr & size & total & -> & Low & Size & Pos & End & Range).
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as(_ & Next);destruct(after_raise_guard _ _ _ _ _ _ _ Next) as(G & Done).
lazymatch type of Done with evaluate(_,?st)=_ =>set(en:=st) in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Wi:has_word en(strlit "width")width) by(apply bind_other;[discriminate|exact Width]).
pose proof(returned_expression _ _ _ _ Done) as V;cbn [eval] in V;rewrite It in V;change(Some(ValWord addr)=Some ret) in V;injection V as <-.
cbn [eval] in G;rewrite It,Wi in G;cbn [ValWord word_cmp] in G;destruct(decide(size=width)) as[->|Ne];[exists addr;auto|].
change(Some(ValWord(if negb(bool_decide(size=width)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64))) in G.
destruct(bool_decide(size=width)) eqn:Z in G;[apply bool_decide_spec in Z;contradiction|discriminate G].
Qed.
Lemma address_from_descriptor_table {F}(s t:state 64 F) arr count lo hi j (tab:word 64) ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "width")(n2w 20) ->
bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->
evaluate(function_body guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\lo<=w2n key /\w2n key+27<=w2n tab.
Proof.
intros M A I W Rows J End Run;destruct(Rows j J) as(p & n & Row & L & _ & Room).
destruct(fixed_address_slice s t arr _ p n(n2w 20) hi ret M A I W Row Room ltac:(pose proof(w2n_lt tab);lia) Run) as(k & -> & Low & Fit).
change(w2n(n2w 20:word 64)) with 20 in Fit;exists k;repeat split;lia.
Qed.
End Qz1d78.

Module Qz1d79.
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
Import Ast.
Import Qz6b Qz1ac Qz69 Qz18 Qzd0 Qzf0 Qz4d.
Import Qz1d78.
Lemma optional_recipient_slice {F}(s t:state 64 F) arr idx p n hi ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(function_body guestFn_tx_to_item,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\(key=n2w 0 \/ w2n p<=w2n key /\w2n key+20<=hi).
Proof.
intros M A I (P & N) Fit High Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & fin & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One fixed_len_cell]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16))) as[v|] eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One fixed_len_cell)) as[w|] eqn:S in Args;[injection Args as <-|discriminate Args].
destruct(scalar_load_word _ _ _ R) as(a & ->);destruct(scalar_load_word _ _ _ S) as(b & ->).
pose proof(read_cell_word _ _ _ _ (indexed_eval s _ _ _ _ 16 A I) R) as W;change(memory s(slice_address arr idx)=panSem.Word a) in W;rewrite P in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ (fixed_len_address s arr idx A I) S) as W;rewrite N in W;injection W as <-.
rewrite(proj1 M) in Look;destruct(item_slice_contained p n val hi (guest_item_slice p n pc ls rt (dec_clock s) z val M Look Call) Fit High)
as(flag & addr & size & total & -> & Low & Size & Pos & End & Range).
destruct(after_raise_guard _ _ _ _ _ _ _ Body)as(_ & Next).
lazymatch type of Next with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _)) in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Next.
assert(Test:eval en(Cmp Equal(RField 2(Var Local(strlit "it")))(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(size=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite It;reflexivity. }
cbn[evaluate_body]in Next;rewrite Test in Next.
destruct(bool_decide(size=n2w 0))eqn:Zero in Next;cbn[ValWord negb]in Next.
- rewrite(evaluate_eqn(panLang.Return _))in Next;cbn[evaluate_body eval]in Next;destruct(_<=?_)in Next;[injection Next as <- _|discriminate];exists(n2w 0);auto.
- rewrite(evaluate_eqn panLang.Skip)in Next;cbn[evaluate_body]in Next.
destruct(after_raise_guard _ _ _ _ _ _ _ Next)as(G & Done).
pose proof(returned_expression _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as <-.
cbn[eval]in G;rewrite It in G;cbn[ValWord word_cmp]in G.
change(Some(ValWord(if negb(bool_decide(size=n2w 20)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=n2w 20))eqn:W in G;[apply bool_decide_spec in W;subst size|discriminate].
exists addr;split;[reflexivity|right;change(w2n(n2w 20:word 64))with 20 in *;lia].
Qed.
Theorem decoded_recipient_range {F}(s t:state 64 F) arr count lo hi j (tab:word 64) ret p:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->
(p=function_body guestFn_tx_to_item \/(p=function_body guestFn_tx_fixed_bytes /\has_word s(strlit "width")(n2w 20))) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M A I Rows J End [->|(-> & Width)] Run.
- destruct(Rows j J)as(ptr & n & Row & Low & _ & Room).
destruct(optional_recipient_slice s t arr _ ptr n hi ret M A I Row Room ltac:(pose proof(w2n_lt tab);lia) Run)as(key & -> & [Null|(L & Bound)]).
+ exists key;auto.
+ exists key;split;[reflexivity|right;lia].
- destruct(address_from_descriptor_table s t arr count lo hi j tab ret M A I Width Rows J End Run)as(key & -> & L & Bound);exists key;auto.
Qed.
End Qz1d79.

Module Qz1d7a.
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
Import Qz16 Qz4a Qz18.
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
End Qz1d7a.

Module Qz1d7b.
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
Import SourceSemantics Parameters.
Import Qz18 Qz1d7a Qz16 Qz150 Qz779.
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
assert(Au:has_word u(strlit "al_addrs")array)by(unfold has_word;rewrite(Qz42.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
rewrite(IH(clock u) ltac:(lia) (j+1) u eq_refl t (mapped_preserved _ _ _ _ Row M) Au Iu Before ltac:(replace(j+1+1)with(j+2)by lia;exact Next) Run);exact Keep.
Qed.
Import Qz77d Qz3b8.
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
End Qz1d7b.

Module Qz1d7c.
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
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz161d Qze0.
Theorem normal_cut_prefix {F} early late p q:first_before early late p=Some q ->
forall(s t:state 64 F),evaluate(before_mark late p,s)=(None,t) ->
exists u last,caller_path early q u p s /\evaluate(before_mark late q,u)=(None,last) /\memory t=memory last /\clock t=clock last.
Proof.
induction p;intros Found st0 t Run;cbn [first_before]in Found;
match type of Found with context[if ?v then _ else _]=>destruct v eqn:Here in Found end;
try solve[injection Found as <-;exists st0,t;split;[apply at_mark;exact Here|auto]].
all:match type of Found with context[if ?v then _ else _]=>destruct v eqn:Late in Found end;try discriminate Found.
all:cbn [before_mark]in Run;rewrite Late in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
- destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(before_mark late p,_))as[r z]eqn:Tail;injection Run as -> <-.
destruct(IHp Found _ _ Tail)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_dec;eassumption|auto].
- rewrite fix_clock_evaluate in Run;destruct(evaluate(p1,st0))as[[r|]z]eqn:A;[discriminate Run|].
destruct(IHp2 Found _ _ Run)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock st0=?0)eqn:C;[discriminate Run|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct(evaluate(pc,_))as[[r|]mid]eqn:R;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
match type of Run with context[evaluate(before_mark late p,?st)]=>destruct(evaluate(before_mark late p,st))as[o z]eqn:Tail end.
injection Run as -> <-;destruct(IHp Found _ _ Tail)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_bind;[exact Here|exists vs;auto|exact R|exact X|exact Y|exact Path]|auto].
all: repeat split;assumption.
Qed.
End Qz1d7c.

Module Qz1d7d.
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
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b Qz2cb.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Import Qz19c8 Qz392 Qz38e.
Import Qz19c9 Qz38d.
Import Qz19ca Qz41b.
Import Qz19cb.


Definition preceding_journal_words (aa top:word 64) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n aa<=w2n a /\w2n a+8<=w2n top;
holds:=fun m=>forall a,w2n aa<=w2n a ->w2n a+8<=w2n top ->m a=old a|}.
intros m m' Same H a Lower Upper;rewrite(Same a(conj Lower Upper));exact(H a Lower Upper).
Defined.


Import Qz40 Qz4bb.
End Qz1d7d.

Module Qz1d7e.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Definition admission_body:=function_body guestFn_check_transaction.
Definition admission_origin(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "price" /\f=strlit "check_transaction")|_=>false end.
Example admission_after_record:
forallb(cut_entry alloc_output_mark admission_origin before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark admission_origin before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark admission_origin before_block_output admission_binding=false /\
forallb(excluded_entry admission_origin Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site admission_origin Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry admission_origin clear_family)(functions guestAst)=true /\excludes_site admission_origin clear_family clear_output=true /\
admission_origin output_init=false /\admission_origin(Seq clear_output output_tail)=false /\admission_origin admission_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1d7e.

Module Qz1d7f.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz2db Qz23 Qz450 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qz159 ProtectedGlobal.
Import Qzfe0 Qz6ac Qz8e9 Qz16a Qz17c Qz876 Qze4 Qz173 Qzfda Qz3ae Qz3ad Qz3ac Qz333 Qz5bf.
Import Qz1d7e Qz121e Qz709 Qz64e Qz898 Qz419 Qz629 Qz600 Qz124e Qz4a.
Import Qzfde Qz329 Qzaac Qz106a Qz32a Qz31f Qz9d Qze1 Qzc8d Qzab2 Qz15c9 Qz4ff Qz15d6.
Definition price_callees f:=existsb(fun k=>bool_decide(f=strlit k))["_rlp_validate_items_body";"acct_empty";"acct_new";"alloc";"calculate_blob_gas_price";"calculate_total_blob_gas";"check_transaction";"decode_account_from_leaf";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fee_mul";"get_account";"get_account_optional";"get_code";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"is_valid_delegation";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"min";"mpt_fail";"mul64x64";"nlz32";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"taylor_exponential";"trap_with";"trie_lookup";"trie_walk";"u256_add";"u256_add_carry";"u256_div";"u256_divmod";"u256_fits_word";"u256_from_word";"u256_is_zero";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_digits";"udivmod";"ws_account_leaf";"ws_get_account_optional";"ws_get_code"].
End Qz1d7f.
