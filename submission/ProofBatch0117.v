From Candidate Require Import ProofBatch0036 ProofBatch0076 ProofBatch0087 ProofBatch0042 ProofBatch0054 ProofBatch0043 ProofBatch0024 ProofBatch0064 ProofBatch0027 ProofBatch0018 ProofBatch0056 ProofBatch0034 ProofBatch0077 ProofBatch0073 ProofBatch0055 ProofBatch0029 ProofBatch0057 ProofBatch0053 ProofBatch0075 ProofBatch0070 ProofBatch0046 ProofBatch0013 ProofBatch0009 ProofBatch0004 ProofBatch0014 ProofBatch0015 ProofBatch0005 ProofBatch0047 ProofBatch0000 ProofBatch0023 ProofBatch0022 ProofBatch0026 ProofBatch0001 ProofBatch0016 ProofBatch0069 ProofBatch0086 ProofBatch0012 ProofBatch0049 ProofBatch0038 ProofBatch0033 ProofBatch0006 ProofBatch0037 ProofBatch0035 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0021 ProofBatch0051 ProofBatch0044 ProofBatch0080 ProofBatch0071 ProofBatch0041 ProofBatch0074 ProofBatch0063 ProofBatch0058 ProofBatch0072 ProofBatch0007 ProofBatch0030 ProofBatch0059 ProofBatch0019 ProofBatch0003 ProofBatch0011 ProofBatch0045 ProofBatch0010 ProofBatch0068 ProofBatch0025 ProofBatch0048 ProofBatch0031 ProofBatch0061 ProofBatch0028 ProofBatch0008 ProofBatch0032 ProofBatch0066 ProofBatch0065 ProofBatch0060 ProofBatch0020 ProofBatch0067 ProofBatch0078 ProofBatch0079 ProofBatch0088 ProofBatch0084 ProofBatch0062 ProofBatch0089 ProofBatch0081 ProofBatch0101 ProofBatch0116 ProofBatch0082 ProofBatch0083 ProofBatch0085 ProofBatch0091 ProofBatch0090 ProofBatch0017 ProofBatch0092 ProofBatch0095.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE Observations SubmissionModel SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith Relations List.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz2d00.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz483 Qz18d6 Qz1e3d Qz791 Qzde1 Qz85b Qz793 Qz30f Qz12dc Qz37d Qz255 Qz1e39 Qz1e3c Qzed2 Qz4f8 Qz36b Qz45f Qz196e Qz18ce Qz1773 Qz18cb Qze16 Qzd81 Qz176e Qz18bb Qz18c0 Qzf20 Qz1e32 Qz1e34 Qz18d5 Qzd80 Qzd77 Qz1839 Qz15af Qz819 Qz9f5 Qz9f4 Qze9e Qzdfe Qz1a0 Qz12c Qz96 Qz9b Qze92 Qzed1 Qz3bb Qze91 Qzda3 Qz312 Qz1d1 Qz3ba Qz1e3 Qza0 Qza1 Qza14 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz2ef Qz2c4 Qz34c Qzb Qz26 Qz7ca Qze0d Qz209 Qz1e33 ProtectedGlobal Qz258.
Import Qz18dd Qz18de Qz1e42 Qzde7.
Import Qz1e3b.
Import Qz1e41 Qz1e44 Qz987 Qz18dc Qz18ea Qz1847 Qz45e Qz1518 Qz9cc Qz1e45 Qza01 Qz18fd Qzd9f Qz1e46 Qzeb4 Qz1e47 Qz18e1 Qz876 Qz1e2 Qz79a Qz79d Qz79c Qz7a2 Qz7a3.
Import Qz1e48 Qz1e50 Qz1e5b Qz1dbd Qz1e51 Qz1e53 Qz1e4e Qzec5 Qz864 Qz489 Qz1e4b Qz1e4a Qz1e49 Qz1e4d Qz1e54 Qz7a1 Qz18df Qzd7d.
Import Qz136 Qz1de3 Qz1dab Qz1dc4 Qz1dc1 Qz85c Qz847 Qz186a Qze8f Qz487 Qz190.
Import Qz1e5c Qz1e60 Qz1dac Qz1de4.
Import Qz85e Qz256 Qz257.
Import Qz1e5f.
Import Qz84b Qz84d.
Import alignment.
Import Qzd78 Qz847 Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qzd76.
Import Qzd7c Qzc45.

Import Qzd8c.
Import Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qz1bd Qzd7d Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f.
Import Qzea5 Qzd80.
Import Qza0c Qz80c Qza11 Qz80b.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qz9f8 Qz9cc Qzd2d.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qzf11 Qz136 Qz769.
Import panSem.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import Qzf Qzd Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qza12 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz17d9.
Import Qz1607 Qze6a.
Import Qzd78.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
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
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qzf1f Qz769 Qz136 Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qz96 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz1607 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd80 Qzd7d Qzd79 Qzd78.
Import Qzf20 Qzf0f Qze32.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qz1bd Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736 Qzd7b.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c Qzd81.
Import Qz174a Qz1794 Qz1793 Qz819 Qza12 Qz1a0 Qz1210 Qzdff Qz162b Qz1629 Qz170b Qz281 Qzd6c.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qzd77.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qz150d Qzd5b.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa.
Import Qz14fe Qz1566.
Import Qzd71 Qzd6c Qzdee Qzf2c Qzdf4.

Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.




Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz19f9 Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e.
Import Qz849.


Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1de9 Qz1de3 Qz1c Qz1a79 Qz7f2 Qz9a2.
Import Qz1a25.
Import Qz1a23.


Import Qzd8c.
Import Qz1e77 Qz1e61 Qz1e6b Qz19cd.
Import Qz1e7c Qz1ef5 Qze9e.
Import Qzf1f Qz769.
Import Qzf43 Qzd9f Qz793 Qz859 Qz3ba Qz791 Qz489 Qz864 Qz4f8 Qz2e6 Qzc0 Qz190.
Import Qz18d6 Qz18d7 Qz18ce Qz1773 Qz18d5 Qz15af Qz79a Qz79c Qz799 Qz18d9 Qz12dc Qz95a Qz17d4 Qz13fc Qz3bb Qz7a2 Qz7a3.
Import Qz7a1 Qz18da.
Import Qz18db Qz18de Qz18e0.
Import Qz18d2 Qzd7d.
Import Qz137.
Import Qz1d1 Qz1cad.
Import Qz3ce ProtectedGlobal Qz348 Qz24e Qz754 Qzdaa.
Import Qz258 Qz1030.
Import Qz18e1.
Import Qz99 Qz1c6 Qzb4 Qz129.
Import Qz970 Qza2d Qz13b Qz8a.
Import Qz10c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qzc4.
Import Qz1000.
Import Qz7da Qz19d.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz1439.
Import Qz143d Qz1436 Qz1431.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz14fd Qz1e5d Qz145a.
Import Qz1ef7 Qz1e78 Qz14ff.
Import Qze0e Qza01 Qzd5.
Import Qzd80 Qz84d Qz84b Qzc45 Qzd81 Qzd7b.
Import Qz1210 Qzdff Qzf20.
Import Qzf0f Qza0f.
Import Qz1e62 Qz176f Qz192c Qz1ae9 Qz1ef6.
Import Qz9a8 Qz525.
Import Qz7f3 Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz55b.
Import Qz822 Qz2c1 Qz3cf Qz1a1 Qz5c0.
Import Qz989.
Import Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Import Qz9d8.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qza02.
Import Qza04 Qza05 Qza03 Qz80b Qz80c.
Import Qza06.
Import Qza08 Qza0a.
Import Qza0b Qz83c.
Import Qz1b6 Qz19f Qz81b Qz1c0 Qz1bd.

Import Qza11.
Import Qza07 Qz848 Qz81f.

Import Qz1efa Qz1ef9 Qz1e5f.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1700 Qz180c Qz45f.
Import Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.
Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qza0 Qze0d.
Import Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz2da Qz79b.
Import Qz1de7 Qz17de Qze32 Qz1791 Qzd75.
Import Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e29 Qz1e22 Qz1e23 Qz1e25 Qz5d8.
Import Qz1e27.
Import Qzc7 Qz1ee Qz3d4 Qz2e9 Qz11 Qz509 Qz181b.
Import Qz110d Qz351 Qz16e9.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz342 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd.
Import Qz1826 Qz1827 Qz1031.
Import Qz1828 Qz1829.
Import Qz1822 Qz1823.
Import Qz1e2a Qz1e2b Qz182a Qz16ee Qz16e7 Qz1825 Qz7a5 Qz7a6 Qz7b2 Qz16de Qz427 Qzefb Qz1265 Qz192f Qz4a1 Qz49f.
Import Qz1192 Qzf Qzd Qz1d0 Qz1dd Qz30f Qz1e3 Qz9b Qz255 Qz2ef Qz16fb Qz1c9f Qz79f Qz1029 Qz1697 Qz1e2 Qz1ca8 Qz1ca5 Qz1ca9 Qz1a0 Qz96 Qz125c Qzb Qz12c.
Import Qz1c9c Qz1c9b Qzfc9 Qz102a Qz3de Qz16c8 Qz1e Qz169d Qz136 Qz16f8 Qz16a3 Qz1cac Qz1c95 Qz8e Qz9d Qz306 Qz13ba Qz1038 Qzb0.
Import Qz7d2 Qz953 Qz5d4 Qz7b4 Qz5d5 Qz5d6 Qz432 Qz1283 Qz248 Qz459 Qz1cae.
Import Qz45c Qz5ef Qz15 Qz462 Qz45e Qz26 Qz45d Qz428 Qz5d7 Qz633.
Import Qz785 Qz1248 Qz1974 Qza1 Qz483 Qz487 Qz1e1e Qz1e1f Qz1e0b Qz1e0c Qz954 Qz256.
Import Qz1e2d Qz1e2c Qz1e20 Qz1e21.

Import Qz1e16 Qzefb Qz1e1a Qz1e1d Qz1e19 Qz3d8 Qz1e12 Qz1e14 Qz1caa Qz1c92 Qz1c91 Qz1ca7.
Import Qz1791 Qzfc9 Qze32 Qz87b.
Import Qzf12 Qz7f5 Qz17d9 Qzd8d Qza0f.
Import Qz1a0e Qzd7b Qz1bd Qz163e Qze93.
Import Qz1248.

Import Qz2be Qz9af Qz7d2.
Import Qz1e27 Qz1dc0 Qz1dc1 Qz1e5f Qz1e7b Qz1dac Qz1e03 Qz1e81 Qze0e Qzd6c Qzd6e Qza01 Qzd02 Qz5d5 Qze13 Qzd77.
Import Qz1e82.
Import Qzcbc Qz9fb Qz9f7.

Import Qz14 Qz20 Qz7b Qz7c Qz11 Qz13 Qze Qz1f.
Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.
Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qzeb Qzfc.
Import Qza8.

Import Qz129.
Import Qz12a.


Import Qzd7 Qz135.
Import Qz78 Qz79.
Import Qz1e6b Qz1e62 Qz1e7c Qz1ef5 Qze9e.
Import Qz1ae9.
Import Qz1efb.
Import Qz1033 Qz1283 Qz953 Qz102a Qz1029 Qz1038.
Import Qz1de3 Qz10e2 Qz1dff Qz1974.
Import Qz1e00 Qz4a3 Qz2fc Qz16f2.
Import Qz7ad Qz1dc7 Qz1e06 Qz310 Qz342 Qz174f Qz1e05.
Import Qz1265.
Import Qz1efc Qz1e07 Qz17de Qz1a25 Qz1a23.
Import Qzd81 Qzd80 Qz89e Qz848 Qzd79 Qzd78 Qzd7d.
Import Qz1eff Qzcbd Qza02 Qz9fa Qz7a5 Qz9b0 Qz1dcb.
Import Qz1f01 Qz1efe Qz1e1e Qz1de8 Qz1b7c Qz125c Qz1ef6 Qzf1f Qz769 Qz19cd.
Import Qz1dab Qz847 Qza12 Qzd75 Qza0c Qz5bd.
Import Qzd7a.
Import Qz1efa Qzdff.
Import Qz186a Qz13fc Qz180c Qz1b8 Qz1d1.
Import Qz754 Qz5cd Qz343 Qzbf.
Import Qz137.
Import Qz16e8 Qzdaa.
Import Qz2c1 Qz2e9 Qz1d9 Qz80b.
Import Qz251b Qz1cad Qz1cae.
Import Qz1e77 Qz1e6a.
Import Qz1efd Qz2c9a.
Import Qz2c9b Qz1de9 Qz176f.
Import Qz2dd Qz2da Qz2d6.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz2dc.
Import Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz366 Qz2c6 Qz2d0.
Import Qz36c Qz376 Qz374 Qz2e8 Qz200.
Import Qz378 Qz37a.
Import Qz2c4 Qz312 Qzc7 Qz33e.

Import Qz256.
Import Qz33f Qz781 Qz479.
Import Qz34e Qz341 Qz4af.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz78e Qz78b Qz9c Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz459 Qz8e Qz509.
Import Qz789 Qz796.
Import Qz79a Qz79b Qz799.
Import Qz1df.
Import Qz79c Qz7a1.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz45f.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz863.
Import Qz865 Qz988 Qz989 Qz994 Qz1db Qz209 Qz990 Qz993 Qz998 Qz876 Qz991.
Import Qzd21 Qzec7 Qzec6 Qzec5 Qzec8.
Import Qz250 Qzafe Qz822 Qza27.
Import Qz18e1 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qzc42 Qzc45 Qz96 Qz255 Qz2ef Qz26 Qz864.
Import Qz79d Qz18eb Qz505 Qz18d7 Qze0d Qz18fb Qz969 Qz17d4 Qz1e2.
Import Qz9cc Qz487 Qz987 Qz18dc.
Import Qz18fc.
Import Qz787 Qz37b Qz782 Qz786 Qz489 Qz483 Qz1d0 Qz1dd Qz30f Qz257 Qz37d Qz3c6 Qz375 Qz959.
Import Qzf Qzb Qz9a.
Import Qza1 Qza2 Qzd.
Import Qza0.
Import ProtectedGlobal.
Import Qz22 Qz18e Qz136 Qz99 Qz9d Qz12c.
Import Qz2c9c Qz18fd Qz1f00 Qz95a Qz258.
Import Qz30a Qz1857 Qz306 Qz5d7 Qz633 Qz5d8 Qz5d6 Qz432 Qz5d4.
Import Qz30c Qz15 Qz79e Qz463 Qz464 Qz1ee Qz309 Qz248 Qz12dc Qza14 Qz1e3 Qz9b Qz1a0.
Import Qz1f02 Qz1e01.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz11c Qz11d Qz139 Qz37a Qz8e2 Qz10f1 Qz1057 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Qz15 Qzd Qzf Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d.
Import Qzf62 Qz87a Qz87e Qz46a Qz7ca.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qz1bd1 Qz1bd2 Qz1bd3 Qz1bd5 Qzfaa Qzfb4 Qzfc5 Qz1bd4 Qzaf Qz2ce Qz769.
Import Qz1bd6 Qz1bd9.
Import HostMemory.
Import Qz1bda Qz1bdb.
Import Qz1930 Qzf3a Qz1bdd Qz1bde Qz1bd8 Qz11c0 Qz11be.
Import Qz1bdf Qz1031 Qz160 Qz133 Qz1be0 Qz1be3 Qz1915 Qz36b Qz190 Qzda6 Qz12b Qz48f Qz166 Qz165 Qz1416 Qz486 Qzfda Qz1427 Qzfac Qzfc2.
Import Qz1be5 Qz1029 Qz795 Qz1be7.
Import Qz1bec Qz1beb Qz1be9 Qz7cd Qz207 Qz2df Qzf59 Qzfe5 Qz959 Qz1026.
Import Qz1bed Qz487 Qzef0 Qz256 Qz7f7 Qz10e5.
Import Qz344.
Import Qz7b Qzbf Qzb1 Qzd9 Qz171 Qz2c1 Qz1d1.
Import Qz420 Qz7c Qz343 Qz10.
Import Qz421 Qz13b Qz1df Qz2c0.
Import Qz422 Qz2bb Qz2bd Qz2bc Qz258 Qzd4.

Import Qz425.
Import Qz426 Qz427 Qz3da Qz3d7 Qz3d8 Qzd7.

Import Qz648 Qz428 Qz647 Qz424.
Import Qz1bee Qz4cb Qz3d4 Qz506 Qzfd5 Qz16c3 Qz102a Qz1be8 Qz11.


Import ProtectedGlobal Qzfc9.


Import Qzed Qz3f6 Qz4d4.
Import Qzeec Qz11ad Qz1c24 Qz1bff Qz1bd7 Qz1c2c Qz1418 Qz13e3 Qzfaa Qz1bd3 Qzeeb Qz1c25 Qz489 Qz4c5 Qz1c1d Qzaf.
Import Qz1e2 Qz505 Qz34d Qz1d6 Qza27.
Import Qzd13 Qza07.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze84.
Import Qze85.
Import Qzfc5 Qz37c Qz5eb.
Import Qz1175.
Import Qz1176.
Import Qz49d Qz95.
Import Qz4a0.
Import Qz16b7.
Import Qz192f Qz49f Qz49e Qz483.
Import Qz18e2 Qz176e.
Import Qz1e6c.
Import Qz1efb Qz19cf.

Import Qz1901 Qz1e3f Qz18d5 Qz15af Qz18cb.
Import Qz6f Qzeb Qz19e Qz1ae Qzfc Qz175 Qz191.
Import Qz99 Qzc7 Qzc4 Qz19d Qz199 Qzb4 Qz22 Qzfe.
Import Qz19c Qzd6 Qz1b5 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.

Import Qz1bc.
Import Qz1be Qz1bf.

Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz192.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Qz524 Qz1aa.
Import Qz52c Qz515.
Import Qza10 Qza0e.
Import Qza13 Qze03 Qze19.
Import Qzd90 Qz53c Qz55d Qze1a Qze1b Qze1c Qze1e Qz53d Qz318.
Import Qze25 Qze2c Qze1f.
Import Qze2d.
Import Qze2e Qze2f.
Import Qze33.
Import Qze35 Qze52 Qze4e Qze51 Qz80c.
Import Qze59 Qze5d Qze34.
Import Qz9a2 Qze5e.
Import Qze61.
Import Qze65 Qze62.
Import Qz2c9e Qz2c9d Qz1e40 Qz1e7c Qz1569 Qz18c3 Qz1457 Qz19cd Qz1a23.
Import Qz1dac Qz1e5f Qz186a.
Import Qzf20.
Import Qz8a Qzb0 Qza1 Qza2 Qz8e Qz2e9 Qz9c Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d.
Import Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ad.
Import Qz7da Qz7d9 Qz7b1.
Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz818.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz592 Qza0f Qza0d.
Import Qzdb5 Qzdb0 Qze24 Qze2a Qze29 Qzd8d Qzdbe Qz76f.
Import Qze69 Qze01 Qze00.
Import Qz2c9f Qz1e62 Qzf1f Qz769 Qz1ae9 Qz1c13 Qz18d2 Qz136.

Import Qz174d Qz155b Qz1559 Qz14d4 Qz1564 Qz1508 Qze78 Qz1e3 Qzc42 Qzd79 Qzd75 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz2ef Qz3c6.
Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.
Import Qz183a Qz1839 Qz150a.
Import Qz1813 Qze0e Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzd5 Qzafb Qz1578.
Import Qz9a8 Qz9a9 Qz80b.
Import Qz1888 Qz188a Qz1889.
Import Qz1899 Qz1898 Qz1897 Qzd7a Qz145a Qz849.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c Qz525 Qz81f.


Import Qz9a7 Qz822.
Import Qz1e78 Qz1ef6 Qz14ff Qz1ef8.
Import Qz1ef9 Qz1ef7.
Import Qz1f01.
Import Qz1efa.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qze66.

Import Qza0c Qzf95 Qze32.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf12 Qzf8b Qzf96 Qzf8d Qze6a Qzc45.
Import Qz116e.
Import Qz116f.
Import Qz119a.
Import Qzd80 Qz84d Qz84b Qzd78 Qzdff Qza12 Qz848 Qzd7b Qz89e.
Import Qz309 Qz45f Qz45e Qz26 Qz1ee Qz30c Qz1198 Qz465 Qz1e Qz7ca Qz30f Qzc8c Qz1187 Qzd81 Qz1197 Qz1a0 Qzd8a Qzdfb Qzd22 Qz9b Qzd2e.
Import Qz819.
Import Qzd01 Qz9cc Qzd Qz257 Qz342 Qz9af Qzd2d Qz9b0 Qz9f8 Qz957 Qz1dd Qz1d0 Qz8a5 Qzf Qz15 Qzcac Qzaff.
Import Qz1885.
Import Ast HostMemory.
Import Qz1876 Qz118c Qzc41 Qz1197.
Import Qz4cf Qz4d4.
Import Qz12b Qz190 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba.
Import Qz972 Qz277 Qz27c Qza8 Qz278.
Import Qz982 Qz27b Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qz34d Qze07.
Import Qze08.
Import Qze09 Qzdac Qzdab Qzda6 Qz2d2 Qz4ae Qz2d0 Qze06 Qz377.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4.
Import Qzf0c Qzecf Qzf0e Qze0d Qzf64 Qzf65 Qzf33 Qzddd Qzf67.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.

Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83.
Import Qze33 Qze5d Qzf88 Qze6a Qzd7d Qz4f8 Qzd9f.
Import Qzf8c Qzf0f Qze5e Qza0f.
Import Qze35 Qzf8e.
Import Qze6d Qzf8f Qzf8d Qzf27 Qzf26 Qzf28 Qz55b Qz80c.
Import Qzf95.




Import Qz9a8 Qz9cc Qz1abb Qzd0f.
Import Qz9a9.
Import Qze02 Qzd7b.
Import Qze0f.
Import Qze10.
Import Qzf22 Qz769.

Import Qzf12.
Import Qzea6 Qzea7 Qzdfd Qze13 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.

Import Qzebd Qze11 Qzebe Qzecb Qz79a.
Import Qzecd Qz876 Qzf11 Qzf1f Qz1172 Qz1173 Qzf14 Qz1163 Qzf2e Qz1174 Qzf2b.
Import Qza01 Qz1171.
Import Qzea8.

Import Qz1183.
Import Qz11a0 Qz119f Qz11a4.
Import Qz11a6 Qz11a7 Qz1177.
Import Qz11a8 Qz1175 Qz11aa.
Import Qze29.
Import Qzf20 Qzd8d Qz196f Qz196e Qzc45 Qzd80 Qz89e Qza12 Qza0c Qz1607.
Import Qz1178 Qz117a Qz1179 Qz117e Qze32.
Import Qz1186 Qz1185 Qz1169 Qz11ab Qz1180 Qz117f Qz1a68 Qz1abc Qz1abd.
Import Qzf96.

Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz823 Qz83c.
Import Qz847.
Import Qz848.
Import Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311.
Import Qz9e2 Qz9fa Qz9af Qz4b6.
Import Qz9fb Qzc2c Qz7a5.
Import Qzcfd Qz9d1 Qz5d1 Qz9d5.
Import Qzcfe.
Import Qzcff Qz8a5 Qz9f8 Qzd00 Qzaff.


Import Qzd01 Qz1187.
Import Qz11b6 Qz1ac3 Qz1ac4 Qz1ac2 Qz1ac1 Qz1abe Qz1abf Qz1ac0 Qzdff Qzdfe Qz1184 Qz1182.

Import Qz1199 Qzd81 Qz116e Qz116d Qz116b Qzf2c.
Import Qz116f Qz1170 Qz119b Qz119e.
Import Qz1ac5 Qz1aba Qz1ac6 Qzf8b.
Import Qz13d0.
Import Qz640 Qz5cb Qz3d4.
Import Qz969 Qz508 Qz1d5 Qz2c1.
Import Qza03 Qzcf3 Qzcf4 Qzc81.
Import Qzb1b.
Import Qzec9 Qz489.

Import Qz1ac8 Qz1ac7 Qzeca Qza27 Qzafe Qz1886 Qz95b.

Import Qz3ba Qz2c4.
Import Qz98c Qz11b2 Qz11b1.

Import Qz381 Qzff Qz9a Qz2e9 Qz382 Qzed.

Import Qz383 Qz100 Qz159.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f.
Import Qz343 Qz250.
Import Qz137 Qz3de.

Import Qzb1 Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.

Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz459 Qz45c Qz45a Qz15 Qz26 Qz45f.


Import Qz465 Qz464 Qz5ec Qz348.
Import Qz255 Qz1dd Qz256 ProtectedGlobal.
Import Qz257 Qz309.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.
Import Qza17 Qz3b0 Qz1df.
Import Qz5d5 Qz5d4 Qz463 Qza1f.
Import Qz128 Qzd9 Qzb0 Qz25 Qz191 Qz8e.
Import Qz1f Qz171.
Import Qz193 Qz13a Qz129.
Import Qz194 Qz8b.


Import Qz1a7.
Import Qz196 Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.

Import Qz18e.
Import Qz572 Qz571 Qz52e.
Import Qz1a0 Qz5c8 Qz9b Qz1ae Qz1b9 Qz19d Qzd5 Qz9c Qz9d Qzc4 Qzb Qzc7 Qz136 Qz1b8 Qzfe Qz1bd Qz819 Qz12c Qzb4 Qz96 Qz199 Qz99 Qz8a Qzf Qzd Qz318 Qz1700 Qz1ad8 Qz198 Qz195.
Import Qz1b5 Qz19c Qz7e2 Qz1bb Qz22 Qz99e.
Import Qz7e3 Qz512 Qz5a4 Qz514 Qz16fe Qz16fd Qz1ac9 Qz16ff Qz1b7 Qz1bc Qz1ad0 Qz515 Qz197 Qz564 Qz1b6 Qz1e Qz19a Qz59c Qz594 Qz1c3 Qz1b0 Qz1b3 Qz54d Qza0 Qz1ad9 Qz534 Qz192 Qz1ad Qz1ad7.
Import Qz1adc Qz1adb Qz5ca Qz432 Qz1aca Qz19f Qz1acd Qz1ada Qz53d Qz7fc Qz7fe Qz2ef Qz1ad3 Qz1acb Qz1ad2.
Import SourceAllocation.
Import Qz1b02.
Import Qz1b06.
Import Qz1adc.




Import Qzd9e Qzda2.
Import Qze04.


Import Qz160.
Import Qzee7.


Import Qzf34 Qzf37.

Import Qz13d7 Qz13d8.
Import Qz13df.
Import Qz363.


Import Qz4fb Qz4f9.
Import Qz4ce Qz4cd.


Import Qzfcb Qz13dd.
Import Qz13de Qzee8 Qzf35 Qzeee Qz4d0 Qzf36.









Import Qzf17 Qz504 Qz500 Qz6f3 Qzf18.



Import Qz6eb Qz6ec Qz6f5.
Import Qz13e9 Qz13ea.


Import Qz1ba8.

Import Qz1c30.

Import Qz1c3c Qz1c33 Qz186a Qz1c3b Qz1c32 Qz1b42 Qzfc9 Qz1265.

Import Qz1c40.
Import Qz1c4b Qz1c50 Qz1c52 Qz1c4c.

Import Qz1c51 Qz49b Qz35f Qz1c4f Qz1ba9.


Import Qzfe5 Qz1ff Qz157f Qzfaa.
Import Qz1c53.
Import Qz1c56.

Import Qz120c.
Import Qz1c57 Qze8f Qz1c58.

Import Qz1b2d Qz1b2a.

Import Qzf1a Qzf15.
Import Qzf1d Qzf55.
Import Qz122e.
Import Qz13d9.
Import Qz13da Qz13dc.
Import Qz13e4.

Import Qz13ff Qz1400.
Import Qz1401 Qz140f Qz1416 Qzf40.
Import Qz1b2f Qz1403 Qz1417.


Import Qz1c59.


Import Qz1c5c Qz1156.

Import Qz191f Qze74.
Import Qz1c47 Qz1c5f.
Import Qz1c65 Qz1ba5.
Import Qz1c66.
Import Qz1c4a.


Import Qz1cbc.
Import Qz480 Qz9f4.


Import Qz1c6c Qz274 Qz122d Qz1b0f.
Import Qz1c6e Qz121e.

Import Qz1bf2 Qz1bf1.

Import Qz1c02.

Import Qz1bc8.
Import Qz1c71 Qz1c70.
Import Qz1c17 Qz1c73.
Import Qz1c85.
Import Qz1bd9.
Import Qz1c2c.

Import Qz1c8c.
Import Qz1cb3 Qz1cb2 Qz1cb1.
Import Qz1c3e Qz1c3d Qz1c31 Qz1c2e.
Import Qzf6b.
Import Qzf6e.
Import Qzf6f.


Import Qz13d4.
Import Qz1b80.

Import Qz37c Qzefe Qz1192 Qz957.
Import Qz1b82.
Import Qz1b81.


Import Qz760 Qz981.
Import Qz1b7e Qz4c6 Qz965.

Import Qzf70 Qzef5.

Import Qzf68.
Import Qz9c5.



Import Qz980.
Import Qz1c68.

Import Qz1adb Qz1b6.

Import Qz1cb6 Qz1c5a Qz1c67 Qz1cb7.
Import Qz1cb9 Qz16d1 Qzee1.




Import Qz959.
Import Qz102a Qz8e0 Qz1cbf Qz3bd.


Import Qz1c54 Qz4a0 Qz27a Qz1252 Qzdaa.
Import Qz1cbe.
Import Qz1cba Qz1c55.


Import Qz305.

Import Qz314.
Import Qz315.
Import Qz316.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz313.
Import Qz33b Qz82.
Import Qz37e.
Import Qz37f.
Import Qz380 Qz471.
Import Qz33d.

Import Qz473 Qz475.
Import Qz478 Qz477.
Import Qz37a.
Import Qz47d.
Import Qz481 Qz47c.


Import Qz1de Qz476.
Import Qz484 Qz479.
Import Qz485.


Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz492.
Import Qz2dc.
Import Qz12a.
Import Qz496.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4a5.
Import Qz4a6 Qz4a7 Qz359 Qz35e Qz1d2 Qz358 Qz36a Qz2dd.

Import Qz4a8.
Import Qz1cc3.
Import Qz1cc5 Qz1cc9.

Import Qz1c2f.
Import Qz11b3.

Import Qzf46 Qzf48.

Import Qz1bf7 Qz4cb Qz1e5 Qz1bfa Qz1bf9.
Import Qz13e6 Qz1bfe.


Import Qz1c03 Qz1915.

Import Qz1c04.
Import Qzeef.
Import Qz1bf4 Qz1bf5 Qz4d6.
Import Qz6e2 Qz164 Qz275.
Import Qz1bf8 Qzf1c.

Import Qz754.
Import Qz438 Qz1bf6 Qz1e8.
Import Qz1bee Qzf47 Qz1c0f Qz1bf0 Qz1bff.
Import Qz1c11 Qz1c12 Qz1c0e Qz1c0b Qz1c0d Qz1414 Qzf0d.
Import Qz1c21 Qz1c22.
Import Qz16 Qzfab Qz15d Qz15e Qz35c.
Import Qz13e2.

Import Qz1419 Qzfda Qz1427 Qzfd9.
Import Qz1c1a Qz1c1b.
Import Qz1c1c Qz12ca.
Import Qz1bd7 Qz1bcb Qz1bdc Qz1bd8.
Import Qz1bdd Qz506 Qzeed Qzef2 Qzef4.
Import Qz1bdf Qz1e4.
Import Qz1c25 Qz1c23 Qz13b Qz1b8 Qz1c26 Qz1be7 Qz1be5.
Import Qz1bd3 Qz1c24 Qz1c1d Qz95 Qz1bea.

Import Qz192c.
Import Qz1bc6 Qz1c19 Qz1c18.
Import Qz1c27 Qz502 Qz1c28 Qz1c29 Qz1c2a Qz1c2b.

Import Qz1c06 Qz1928.



Import Qz2d1 Qz2bb.


Import Qz97c.

Import Qz1b08.
Import Qz2cb Qz978 Qz979.
Import Qz2cc Qz1b09 Qzda5 Qz97b Qz977.


Import Qz787 Qz951 Qz78a.
Import Qz967.
Import Qz1ad3 Qz1ad2 Qz1ad4 Qz2cd Qz2c6.
Import Qz1b0b.
Import Qz1b0a Qz1b0c Qz1b01.
Import Qz1b0e Qz1b16 Qz1af1 Qz10c4.
Import Qz1b13 Qz1af5 Qz1af3.
Import Qzed Qz383.
Import Qz1b1b Qz1b07 Qz1acd Qz1700.
Import Qz970 Qz1b1c.
Import Qz14dd.
Import Qz1af2 Qz1b1e.

Import Qz1b19.
Import Qz1569 Qz1210.
Import Qz1b2c Qz1212 Qz1add Qz1b03.
Import Qz18f.
Import Qz1b0d Qz1b14.

Import Qz1a68 Qz196e.


Import Qzf02 Qz143a.
Import Qz1b32 Qz361 Qz374 Qzda0.
Import Qz17aa Qzdfe.
Import Qz1b47 Qz1b46.
Import Qz1b25.
Import Qz15d0.
Import Qz524.
Import Qz51f Qz5c1 Qz5c0.
Import Qz53d Qz19a Qz1ac9 Qz16fe.
Import Qz1aca Qz16fd Qz579.
Import Qz1ccf Qz1ccc Qz1acb.
Import Qz7f5 Qz382.
Import Qz1cca Qz1ccb.
Import Qz4c7 Qz4cc Qz4c9.
Import Qzf19.
Import Qzf41 Qzf42 Qzf44 Qz799 Qz798.
Import Qzf45 Qz1411.
Import Qz13e0 Qz13e1 Qz1418 Qz13e7 Qzf43.
Import Qz1bcf Qz1bb6 Qz1bef Qz16b6 Qz98d.

Import Qz1c6f Qz1bfc.
Import Qz1bb9 Qz1c07 Qz1b2b Qz1bf3 Qz362 Qz121f Qz486.
Import Qz1c00 Qz1719 Qzf20 Qz13b8 Qz1bfd.
Import Qz16b7 Qz130d Qzd44.
Import Qz1412 Qz13fe Qz1410 Qze14 Qzeeb Qzeec Qz13fd Qz192e Qzef3.
Import Qz1931.
Import Qz1c10 Qz1b2e Qz1b1f Qz1b26 Qz1b1d Qz1b21.
Import Qz19ce Qz18d2 Qz1c13 Qz1a35.
Import Qz1cef.
Import Qz1c78.

Import Qz793.
Import Qz9ea Qz9d6 Qzec1 Qzda4 Qz859 Qz87a Qz87e.
Import Qz868 Qz34c.
Import Qzc1 Qz97d Qz97a Qz13c3 Qz13c4 Qz13c5 Qz2e6.


Import Qzede Qz95c Qz37d Qz33e.
Import Qz13d3 Qz6de.
Import Qz1230 Qz197c Qz1b33 Qz122f Qz13c8 Qz13d6 Qz3bb Qz340 Qzef0 Qzec0.
Import Qzda1 Qzee5 Qz378 Qz4af.
Import Qz1b3b Qz786 Qz487.
Import Qz13c7 Qz1b3c Qz1b34 Qz1cf1 Qz1ba6 Qz1b20 Qz1b17 Qz1c60 Qz1b29 Qz1b1a Qz5dd Qz1b41 Qz13c6.
Import Qz1b4a Qz375 Qz1b31.
Import Qz1b27 Qz1b30 Qz13e3 Qz782.
Import Qz111c Qz13e8 Qz1b7d.
Import Qz1cb4 Qz1ba7 Qz1c5b.
Import Qzd08.
Import Qze11 Qzea5 Qza14 Qza2a Qzb48 Qzb49 Qzb33.
Import Qz7b3 Qz7ce.
Import Qz7b1 Qz9b1.
Import Qz9c8 Qz50f.
Import Qz9c9 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351.
Import Qz462 Qz9e1 Qz849 Qz7f3.
Import Qz988 Qz9ca Qz81f Qz9d9 Qz9fb Qz9fa.
Import Qza02 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20.
Import Qza29 Qza17 Qzb2d Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67.
Import Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7.
Import Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qzce3 Qzce4 Qzcaf.
Import Qzc9b Qzc98 Qz50a Qzce5 Qz208 Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72.
Import Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd02 Qzcef Qzd74.
Import Qzd69 Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qz80b Qzd79.
Import Qzd78 Qzd7a Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz309.
Import Qzdfc Qze79 Qze0f Qzd0f Qzea6 Qzea7.
Import Qzdfd Qze13 Qzea8 Qzd0e Qzcf7 Qze7b Qzd8c Qzebd Qzebe.
Import Qzecb Qzecd Qzf11 Qz1172 Qz1173 Qzf14 Qz1163 Qzf2e.
Import Qz1174 Qzf2b Qzdff Qz1171 Qz116d.
Import Qz1182 Qz1184 Qz11a0 Qz119f Qz11a4 Qz11a6 Qz11a7.
Import Qz4cf Qz4d4 Qz12b Qz190 Qz352 Qz960 Qz4ff Qz423.
Import Qz1ba Qz22 Qz972 Qz277 Qz27c.
Import Qz982 Qze06 Qz27b Qz4fe Qz2ce Qz250 Qz34d Qz311 Qze07.
Import Qze08 Qze09 Qzdac Qzdab Qz769 Qzda6 Qz191 Qz2d2 Qz4ae Qz2d0.
Import Qze0a Qze05 Qz4f7 Qze0c Qzddc Qzdd4 Qz258 Qzf0c.
Import Qzecf Qze0d Qzf64 Qzf65 Qzddd Qzf67 Qza0f Qzf74.
Import Qzf73 Qzf77 Qz2d4 Qzf78 Qzda3 Qzf76 Qzf75 Qzf7b.
Import Qzf7d Qzf7a Qzf7f Qz986.

Import Qzfa6 Qzfa7.
Import Qz918 Qz11bd Qz11c9 Qz11ce Qz11d3.


Import Qz11d5 Qz11b9.

Import Qzf81.
Import Qzf86 Qz985 Qzf83 Qzf82 Qz2da.
Import Qzf80 Qzf87.
Import Qzf9b.

Import Qzfa2 Qzf9d.
Import Qzee9 Qzfa4 Qz197.
Import Qzfa5 Qzfa3.
Import Qzf9c Qzf9e Qzfa8.
Import Qz11d7.
Import Qz10bb Qz11e7 Qz11d6.

Import Qz1cf6 Qz11e8.


Import Qz203 Qz200 Qz206.
Import Qzf56 Qz70 Qz207 Qz1cf7 Qzf57.
Import Qz1d5f.
Import Qz1cbb Qz1d60.
Import Qz1d61 Qz1d64 Qz963 Qzf85 Qz490.
Import Qz1d65 Qz1d66 Qz1d5d Qzf69.
Import Qz1d67 Qz1d6b.
Import Qz1d6e Qzfa9 Qz11d4 Qz1d54.
Import Qz1d73.
Import Qz1ae9 Qz1d74 Qzf1f Qz357.
Import Qz1b7f Qz1d75.
Import Qz1d76.

Import Qz1d77.
Import Qz1d78 Qz482 Qz2df Qz47f.
Import Qz1d84.

Import Qz1ced Qz1cee Qz1cf0.
Import Qz99 Qz135 Qz128 Qzd9 Qz171 Qzfa.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz8a.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.


Import Qz1ee.
Import Qz25e Qz25f.
Import Qz2e8.
Import Qze6d Qz116f Qz116e Qzc45 Qza0 Qzf0f Qz847 Qzd81 Qzd7b Qz89e Qze32.
Import Qz1cce Qz1ac0 Qz1ccd Qz2e9 Qzc41.
Import Qzf39 Qzf0e.
Import Qz166 Qz165 Qz4c5.

Import Qz1930 Qz1219 Qz202 Qz1cea Qz36b.
Import Qzb4.
Import Qz120d.
Import Qz278 Qz253 Qz24b Qz252 Qz251 Qz24e Qz6f Qzeb Qzec Qz116 Qzfc Qz127 Qz144.
Import Qz279 Qz209.

Import Qz1cc0 Qz1cc1 Qz1cc2 Qz1cc4 Qz1cc6 Qz1cc7 Qz1c2d.
Import Qz1cd0 Qz1cec Qz120e Qz1ceb Qz1cb5 Qz1cc8 Qz95b.
Import Qzf58 Qz11c0 Qz11be Qzef1.
Import Qz11c1 Qz11c3.
Import Qz11c5.
Import Qz11c6.
Import Qz1ae5 Qzf3a Qzf38 Qz9e8 Qzf4d Qzf4b Qzf33.
Import Qz1ae6 Qz121d Qz121b Qz11e9 Qz121c Qzf4f Qzf54.
Import Qz1ae7.
Import Qz13eb Qz11f0.
Import Qze66 Qzf8b Qz1abe Qz1d85.
Import Qze33 Qze5d Qzf88 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qz822 Qz2c1 Qza27 Qz1e6 Qz1bd Qzc4.
Import Qzf89 Qzf24.
Import Qzf98 Qzf99 Qzf8a.
Import Qzf9a Qzfc5 Qz11ad.
Import Qz1183 Qz1186 Qzf2c.
Import Qza01 Qz11a8 Qz11ca Qz116c Qz116b Qz1170 Qz11d0.
Import Qz11d2 Qze02.
Import Qz1c4.
Import Qzf96 Qz11d1.
Import Qz1d86.
Import Qz1169 Qz1176.
Import Qza07.
Import Qz1e62 Qz2ca0 Qz1d8e Qz116a Qze0e.
Import Qz2ca1 Qz2ca2 Qz9a8.
Import Qz1177.
Import Qz7a5 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz18fb Qz969 Qz192f Qzefb.
Import Qz1e7a.
Import Qz46a Qzd5.
Import Qzff7 Qz10ba Qzffe ProtectedGlobal Qz7b5.
Import Qz1e28 Qz1e27 Qze93 Qz87b Qzc7 Qz7f7.
Import Qz1e0c Qz1e2d Qz1dc2 Qz1dc1 Qz1cae Qz1029 Qz85c Qz1dc7.


Import Qzd24 Qzff5 Qz428 Qz7d6.
Import Qzff6 Qz10bd Qzfff Qz45d Qz34b.
Import Qzc93 Qz10dc Qz10be Qz10bf Qz1107.


Import Qz1f00 Qz18e1.
Import Qzcff Qzcfe Qz9d3 Qz9d1 Qz5d1 Qz9d4 Qzcac.
Import Qz8a5.
Import Qzd2d Qz1f02 Qzd01.
Import Qz1f03.
Import Qz7a0.

Import Qz648 Qz647 Qz422 Qz424 Qz11 Qz49e Qz49f.


Import Qz876 Qz4b2 Qzd29 Qz79a Qz96.
Import Qz852 Qz312 Qz79d Qz867 Qz4a1.

Import Qz310 Qz348 Qz5ec Qz9b0 Qz7b0.
Import Qz1dad Qz10d1 Qzd28 Qzd25 Qz377 Qz7f8 Qz10d0 Qz10c0 Qz1db Qzffb.
Import Qz98c Qzff4 Qz2e3.


Import Qz1e2e.
Import Qz468 Qz872 Qz788 Qz259 Qz3ba Qz469 Qz46c.
Import Qz873 Qz869 Qz870 Qz9f5.
Import Qz1dbd Qz18fd.
Import Qz1dbe Qz862.
Import Qzd23 Qz349 Qz5d6 Qz5d4.

Import Qz7d2 Qz7b4 Qz7cd.
Import Qz78f Qza2 Qz505 Qz785 Qz489 Qza1 Qz256 Qz795.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz1d6.
Import Qz84e.
Import Qz857 Qz79c.
Import Qz12c Qz5d5 Qz84f Qz2c4 Qzd21 Qzb12 Qz9f7 Qz9af Qzaff Qz858 Qz7a4 Qz850 Qz350.

Import Qz9d8 Qz9cd.
Import Qzeba Qz1314 Qz130e Qzc46 Qz9c3 Qzc8c Qz30c Qz432 Qz9f9 Qz459 Qz2ef Qz45e Qz8a6 Qzc76 Qzebc.
Import Qz863.
Import Qz7ad Qzb2e Qz1d1 Qzd2a.
Import Qzb0 Qz342 Qz5ef Qz341 Qz248 Qz30e Qz79e Qz306 Qz465 Qz381 Qz255 Qz30a.
Import Qzd Qz34e Qzb Qz463 Qz464.
Import Qz18e7.
Import Qz98a Qz9cc Qz257 Qz990 Qz85d Qz45f Qz26 Qz3c6 Qz1e Qz864 Qz9f8 Qz7ca Qz13ce Qz1dd Qz7d9 Qz30f Qz1d0 Qz1e3 Qzf Qz1a0 Qz483 Qz15 Qz1e2 Qzd22 Qzd2c Qz13cf Qz9b Qzd2e.
Import Qz1e2f Qz13d0 Qz991 Qz998 Qz993 Qzaf.
Import Qz1e30.

Import Qz136.
Import Qz2ca3 Qz993.
Import Qz1e31 Qz1f04.
Import Qz18fe Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz96 Qz819 Qz1bd.
Import Qz18df Qz18dc Qz7f2 Qz310 Qz850.
Import Qz202 Qz375 Qz983 Qz1ba.
Import Qzf43.
Import Qze0d.

Import Qz2ca1 Qz1904 Qz988 Qz987.
Import Qz18ea Qz9cc Qz785 Qz489 Qz505 Qza2 Qza0 Qz487 Qz483 Qz78f Qz1e Qz15 Qz1dd Qz2ef Qzdfe Qz1a0 Qz18bb Qzf20 Qz13fc Qzb Qzf Qzd Qzb0 Qz18fd Qz18fb Qz969 Qz18e1 Qz95a Qz258 ProtectedGlobal Qz49f Qz12dc.
Import Qz2ca5 Qz2ca4.
Import Qz2ca6 Qz18eb.
Import Qz18d7.
Import Qz1e83.
Import Qz25f.
Import Qzefd Qz9b Qz327 Qzc4 Qz459 Qz98 Qz99 Qz25d Qz248 Qz98b Qz954.
Import Qz1d0 Qz1e3 Qz30f Qz957 Qz257 Qz12c Qz8e Qz256 Qz1e2 Qz2e9 Qz255.
Import Qz2ca7 Qz2ca8 Qz1e01 Qz1c2d Qzfc9.
Import Qza1 Qz8a Qz22 Qz2fc Qz186a Qza14 Qz1265.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qz2ca9 Qz2cac Qz49f Qz1efb Qz1db5 Qz2ca7 Qz1e2 Qz1265.
Import Qz1de3.
Import Qz1dac Qz1dab Qz847.
Import Qz1e5f.
Import Qz1e60 Qz1e62 Qz2c91 Qz1dc4 Qz1daa Qzd77.


Import Qz988 Qz987 Qz5c6 Qz5be Qz5bd Qz55b Qz5c0 Qz1c0 Qz5c2 Qz5b4 Qz248 Qz87b Qz795 Qz202 Qza1 Qz255 Qz483.
Import Qz2cad Qz2ca1 Qzf8b Qz989 Qz1ae9 Qz2c9f.
Import Qz85c Qz12ca Qz192f Qze9a.

Import Qz18ce Qz1773 Qz18cb.
Import Qz2c94 Qz1efa Qz176f.
Import Qz1974 Qz1029.
Import Qz1de4 Qz1e01.
Import Qz2c93 Qz1e00.
Import Qz34e.
Import Qz2cae Qz1de5 Qz1de2 Qz18d7 Qza14.

Import Qz251b.
Import Qz1a86 Qz4a9 Qz477 Qz13db Qze0d Qz209.
Import Qz2da Qz4a6 Qz256 ProtectedGlobal Qz258 Qzc4.
Import Qz1a84 Qz822 Qzf11 Qz1163 Qz13b Qzd5 Qzf60 Qz1bd Qz9d.
Import Qz11 Qz424 Qz422 Qz648 Qz428 Qz647 Qz426 Qz3c6 Qz17c2 Qza12 Qza0c Qzdff Qze32 Qze6a Qz769.
Import Qz101.
Import Qz13fc.
Import Qz251c Qz1ea8 Qz186a.
Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qz1e Qz136 Qzf63 Qz1ea0 Qz1ea1 Qz953 Qzb1 Qzc7 Qz754 Qz7f8.
Import Qz1a88.
Import Qz1ea2 Qz1ea4 Qz1ea5 Qzdfe Qza0 Qz12c Qz314 Qzb Qz2ef Qz9b Qz1a0 Qz96 Qz1ea3.
Import Parameters.

Import Qzdfc Qzdfd.
Import Qz2caf Qz1ea6.
Import Qz7d9.
Import Qz2ca6 Qz2ca5.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qz18c4 Qz81c.
Import Qz190a Qz7f8 Qz190b Qzd85 Qzdfe.
Import Qz1e92.
Import Qz1939 Qz1659.
Import Qz1a7c Qz2c9d.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz176a Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz176f.
Import Qz18cd Qz18cc Qzd8d.
Import Qz18e3 Qz1e3e Qz18c3 Qzf12.
Import Qz2c9f Qz2cb0 Qz1e3f Qzf8b.
Import Qz2ca1.
Import Qz2ca0.
Import Qzd98.
Import Qz2cb1 Qz2cad.
Import Qz1e Qz1bd Qz19f Qz829 Qz1dd Qz163 Qz827 Qz197.
Import Qz15 Qz1e3 Qz5f2 Qz5cd Qz489 Qz8e Qzc7.
Import Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz351.
Import Qz820 Qzd6c Qz9d.
Import Qz95 Qzdeb.
Import Qzdec Qz8a.
Import Qzc41 Qz19d Qz13b Qzdf1 Qz1a0 Qzfe Qz1b8 Qzded.

Import Qzdee Qzdf2 Qz1d6.
Import Qzdf3 Qz9c9.
Import Qz190f Qz18d2.
Import Qz1a7b Qze6a Qze32 Qz1605.
Import Qzdf4 Qz1e91.
Import Qz2cb2 Qz1e8d.
Import Qzd Qzf Qzb Qzfa Qz9f4 Qzd9e Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256.
Import Qz1904.
Import Qz785.
Import Qz78f.
Import Qz2ca4 Qz18eb Qz18d7 Qza14.
Import list rich_list.
Import Qz1264 Qz1257 Qz1d6 Qz98b Qz7a0 Qz502.
Import Qz2ca5 Qz2ca6 Qz2ca4.
Import Qz2ca8.

Import Qz1265.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1ca2 Qz1e8a Qz1e8e Qz795 Qz87b.
Import Qz1ea7 Qz1ea1 Qz1ea8.
Import Qz509.
Import Qz30f.
Import Qz79b.
Import Qz85c Qz859 Qz858 Qz3f8.
Import Qz1c95 Qz16c3.
Import Qz248 Qz45e Qz15.
Import Qz459 Qz45d Qz428 Qz45f Qza Qz5ef Qz45c.
Import Qz469 Qz7cd Qz7ca Qzaf Qz7ad Qz5d5 Qz464.
Import Qz1eaa Qz1ca0 Qz1ea9.
Import Qz2c1 Qzd Qzb Qz96 Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qz1e2 Qzc7 Qz255 Qz9b.
Import Qzf.
Import Qz1194.
Import Qz258 Qz2e9 Qz8e.
Import Qz2cb5 Qzdfe.
Import Qz1e8f Qz2cb4.

Import Qz2cb6 Qz2cb7 Qz2cb3 Qz1de4 Qz2cae Qz1038.
Import Qz2c93 Qz1e00 Qz125c.
Import Qz2cb8 Qz2cb9 Qz2caa Qz2cab Qz2cac.
Import Qz2cba Qz1e5f.
Import Qz18c4.
Import Qz2cbe Qz2cbf Qz2ce8 Qz2cc3 Qz2cc7 Qz2cd1 Qz2cd2 Qz2ce9 Qz2cc9 Qz2cea Qz2cff.
Open Scope N_scope.

(* selection_site_joint with the authority key reserved through the accepted chain; no segment-separation premise. *)
Theorem selection_site_joint_rd input ctxt s0 k(head depth after edel:state 64 HostMemory.HostMemory)(child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)
(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib jl initial:word 64)(lower:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start authorizations_loop head ->
reached Qz15.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st authorizations_loop head ->
reached Qz15.entry_call start depth_prepare depth ->memory_globals depth=memory_globals after ->opened_child_layout after child ->
reached depth_prepare depth authorizations_loop head ->
panSem.code edel=guest_table ->reached deleg_body edel authorizations_loop head ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n sponge_frontier<=w2n bsF ->w2n bsF<=w2n heap_limit ->
(forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)workspace_key=Some(ValWord wsF) /\FLOOKUP(globals u)nibble_key=Some(ValWord nib)) ->
(forall q u,reached authorizations_loop head q u ->active_child u child) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
frame_record child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
owns(block_key_address bs)64 ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n(block_key_address bs)+64<=w2n written ->
owns jl journal_bytes ->w2n bs+80<=w2n jl ->w2n jl+journal_bytes<=w2n tx ->w2n jl+journal_bytes<=w2n arr+128 ->w2n jl+journal_bytes<=w2n written ->
(forall hs,lreach authorizations_loop head valid_authority_body hs ->forall p u,reached valid_authority_body hs p u ->creation_journal_names u jl) ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->written<>second ->w2n fence<=w2n written ->
heap_ptr_at head initial ->w2n initial<=w2n heap_limit ->
let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in
(forall c,watch c ->w2n c+8<=w2n written \/w2n heap_limit<=w2n c) ->
let J:=fun u:state 64 HostMemory.HostMemory=>(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun _ _=>False) /\
(registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns /\index_message_separation u msg) /\
authorization_tables u written second /\forall a,watch a ->memory u a=memory head a) /\
prep_links u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child /\storage_before u tx fence /\tx_rows_ready u tx in
forall s o t,lreach authorizations_loop head selection_site s ->evaluate(selection_site,s)=(o,t) ->launch_flow o ->lower<=clock t ->J s ->J t.
Proof.
intros D start Rhead Visit RtH AtD Eqd Lay RDH Cdel RdelH U P RoomW RoomN Sp BsH Keys ActAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW
OwnLog JLo JHi JArr JWl JNames W S Dist FWs Init InitCap watch Outside J s o t Lex Run Flow Cut Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(lreach_reached _ _ _ _ Lex)as Rsite.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rhead Rsite))as Ms.
destruct selection_shapes as(_ & _ & _ & _ & Shape & _).
assert(Rtest:reached authorizations_loop head selection_test s).
{ pose proof Rsite as R1;rewrite Shape in R1;exact(reached_child _ _ _ _ _ _ R1(Qz1d0.seq_left_run _ _ _)). }
pose proof(reached_trans _ _ _ _ _ _ Rhead Rtest)as Rsel.
pose proof(reached_trans _ _ _ _ _ _ RtH Rtest)as Rtl.
pose proof(reached_trans _ _ _ _ _ _ RDH Rtest)as RD.
assert(EvAll:forall q u,reached selection_test s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child))
by(intros q u Rq;exact(ActAll q u(reached_trans _ _ _ _ _ _ Rtest Rq))).
assert(SameJ:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:runtime_tables_owning x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@joint_same_data_rd _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)
bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm(conj Jx Rx))). }
assert(Flow0:forall o0 m,evaluate(selection_test,s)=(o0,m) ->launch_flow o0 ->lower<=clock m ->J m).
{ intros o0 m Sel Fl Lo.
exact(selection_flow_joint_rd input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib lower
D Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW o0 Sel Fl Lo Js). }
refine(selection_site_step s t o J lower Ms SameJ _ _ _ Run Flow Cut Js).
- intros r m Sel Fl Lo _;exact(Flow0 _ m Sel Fl Lo).
- intros m Sel Lo _;exact(Flow0 None m Sel Logic.I Lo).
- intros m key r last Sel K Nz _ RunB FlB CutB.
pose proof(evaluate_clock _ _ _ _ RunB)as Cm;change(clock last<=clock m)in Cm.
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
pose proof(selection_site_zero head s(proj1 Mh)Lex)as Zero.
pose proof Js as((LayS & RestS) & PLs).
pose proof(selection_seed_ex written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s m key Ms LayS Zero Sel K Nz)as LayK.
pose proof(conj(conj LayK RestS)PLs)as JsK.
destruct(selection_exit_key_rd input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib key lower
D Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW
Zero Sel ltac:(lia)K Nz JsK)as(Jm & KRm & Fit & Words).
assert(BsEq:bsF=bs).
{ pose proof Js as((_ & (Sc & _) & _ & _) & _);pose proof(proj1 Sc)as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gbs & _).
pose proof(proj1(Keys _ _ Rtl))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(Guard:eval m valid_authority_guard=Some(ValWord(n2w 1))).
{ rewrite(authority_guard_value m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof Lex as P0;rewrite Shape in P0.
pose proof(lrs _ _ _ _ _ _ P0(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(LexB:lreach authorizations_loop head valid_authority_body m)by exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
pose proof(lreach_reached _ _ _ _ LexB)as RB.
assert(QK:forall x,query_words key 20 x ->exists b len,(fun b0 len0=>b0=key /\len0=24)b len /\contained_word b len x)
by(intros x W0;exists key,24;split;[split;reflexivity|exact(Words x W0)]).
destruct(valid_body_joint_rd input ctxt s0 k head m edel head depth after last child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key /\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key jl initial lower r
D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDH RB)(reached_trans _ _ _ _ _ _ RtH RB)Visit Cdel(reached_trans _ _ _ _ _ _ RdelH RB)U P RoomN Sp
(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Sp
(fun p0 u0 R=>proj1(Keys p0 u0 R))OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl(JNames m LexB)
(fun p0 u0 R=>ActAll p0 u0(reached_trans _ _ _ _ _ _ RB R))Rhead W S Dist FWs LexB Init InitCap Outside RunB FlB CutB(conj Jm KRm))as(((LayL & RestL) & PLl) & _).
exact(conj(conj(authorization_layout_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ LayL)RestL)PLl).
Qed.
End Qz2d00.

Module Qz2d01.
Import Qz12c.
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
Import Qzede Qz95c Qz2df Qz377 Qz45f Qz33e Qz2c4 Qz207 Qz206.
Import Qz13d3 Qz111c Qz70 Qzf58 Qz6de.
Import Qz13e8 Qz1230 Qz197c Qz1b33 Qz122f Qzf0e Qz7cd Qzaf Qz13c8 Qz869 Qz13d6 Qz5dd Qz3bb Qz340 Qzef0 Qz36b Qzec0 Qz34e Qz9d.
Import Qz1b34 Qz6f Qzeb Qzda1 Qzee5 Qz378 Qza1 Qzda3 Qzc7 Qz4af.
Import Qz786 Qz785 Qz487 Qz505 Qza2 Qz30c Qz489 Qz1930.
Import Qz1f77.
Import Qzb.
Import Qz1c64 Qz2d4 Qzf02 Qz9c Qz96 Qz483 Qz2d0 Qzd9f Qz1029 Qz95b Qz1e3 Qz97d Qz955 Qz18e.
Import Qz1c65 Qz1b97 Qz16d1 Qz78f Qz257 Qz37d Qz255 Qz125c.
Import Qz1b3b Qz341 Qz1e2 Qz1c63 Qz1ee3.
Import Qz362.
Import Qzf68.
Import Qz12c Qzd Qz2e6 Qz136 Qzc4 Qz1ba0 Qz7ca Qz375 Qz1c62 Qz1ee8 Qz1dd Qz1d0 Qza0 Qz312 Qz37b Qzf Qz15 Qz13c7 Qz95e Qz787 Qz1ee9.
Import Qz1eea Qz1b40 Qz1b3f Qz782 Qz791 Qz3ba Qz4f8 Qz13c3 Qz13c4 Qz876 Qz1b41 Qze6e Qz79a Qz1e Qz26 Qz2ef Qz30f Qz13cc.
Import Qzda0 Qzee1 Qz1cb9.
Import Qz1b4a Qz788.
Import Base.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.
Import Qz1abb Qz1ee2 Qz12c Qz136 Qz36b Qzd9f Qz375 Qz1ee3 Qz1b4a Qz202 Qz12dc Qz788 Qz1ee4 Qz9cc Qza1.
Import Parameters.
Import extra.
Import Qz12ca Qz118d Qze0d.
Import Qz1ee8 Qz1b41 Qz13cc.
Import Qz1ca6 Qz1eeb Qz861 Qz860 Qz85f Qz12dc Qz255 Qz85c Qz85b Qz85e Qz85a Qzb4 Qz45f.

Import Qz1eec.
Import Qz2008 Qz95e Qz95d.
Import Qz95a Qz1c61 Qz1b4d Qz1b49 Qz16db Qz2e6 Qz787 Qz16ca Qz959 Qzfe8 Qz957 Qz248 Qz13c7 Qz1b4c Qz7ca Qz87a Qz312 Qz37b Qz788 Qz782.
Import Qza0 Qz95b.
Import Qz13c3 Qz1029.
Import Qz1b83 Qz1c63 Qz1c5e Qz786 Qz13c4 Qz96 Qz1b4a Qzd9f Qz1e.
Import Qz1b3b Qz362 Qz2d0 Qz953 Qz9c Qza14 Qz6f.
Import Qz785 Qz489 Qza1 Qz375 Qz4bc Qz15 Qz1d0 Qz1dd Qzf Qzd Qz30f Qz1e3 Qz483 Qz487 Qz78f Qz1b97 Qz1ba0 Qz136 Qz257 Qz37d.
Import Qzc4 Qzee1 Qz12c Qz1cb8.
Import Qz200a Qz2011.
Import Qz16d1.
Import list.
Import Qz1b85 Qz78f Qz13ba Qz13c0 Qz16c5 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz16db Qz16ca Qz16af Qz1257 Qz125c Qzfe8 SiteEm.
Import Qz1b97 Qz200a Qz200b Qz200c Qz200d Qz200e Qz200f.
Import Qz1ba0.
Import Qz1c62 Qz1c64 Qz2012 Qz2010 Qz1b4a Qz1eec Qz13c7 Qz13c4.
Import Qz1b34.
Import Qz37c Qz1b83 Qz11ad Qzede Qz11bf.

Import Qz9f5 Qz9f6 Qz312 Qz9e8 Qz964 Qz2c1 Qzc7.

Import Qz482 Qz47f Qz8a Qzf16.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf54 Qzf40 Qzd81.
Import Qzf57.
Import Qz11c0 Qz11be Qzef1.
Import Qz11c1 Qz11c3.
Import Qz11c5.
Import Qz11c6.

Import Qz1b3d Qz95b Qz111c.
Import Qz1c81 Qz1c82.
Import Qz1c85.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qzd9f Qzda2 Qz2c4 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf.
Import Qz13ff Qz1400.
Import Qz981 Qz983 Qz1b7e Qz476 Qz6de Qz207 Qz782 Qz1b7f Qz13cc Qz1239 Qz7cd Qz36a Qz275 Qz6f7 Qz6e7 Qz6df Qz777 Qz774 Qz369 Qz202 Qz35c Qz2dc Qz87e Qz87a Qz6e8.
Import Qz1c74 Qz357 Qz4c6 Qz1b7d Qz363.
Import Qz1c75 Qz1c76 Qz1c01 Qz377 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e.
Import Qz1c72 Qz1bf2 Qz1414 Qz1418.
Import Qz1c80 Qz1c0f Qzfc5.
Import Qzf59 Qz30c.
Import Qz1fe8 Qz1923 Qz2013 Qz1ff0 Qz1c84.
Import Qz191c.
Import Qz2014.
Import Qz2015 Qz1ffb Qz1ffc Qz1f62 Qz2016.
Import Qz1b41 Qz7ca Qz1b3c Qz1c83 Qz1c73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fe7 Qz1fe0 Qz13d4 Qz13d3 Qz87a Qz111c Qz777 Qz1eec Qz1ee8 Qz1eeb Qz1ff1 Qz1ff2 Qz782 Qz1ff3 Qz783 Qz13e8 Qz1b7f Qz1fef Qz139 Qz11c Qz11d Qz0 Qz1308 Qz130b Qz12f2 Qzcf0 Qz87e.
Import Qz2017.
Import Qz2008 Qz2018 Qz2007.

Import Qz1ca6 Qz9f5 Qz1b40 Qz1b3d Qz861 Qz12dc Qz1b41 Qz15 Qz1e Qzd Qzf Qz1d0 Qz96 Qz45f Qz26 Qzb Qz12c Qz1e3 Qza0 Qz375 Qz791 Qz79a Qz85a Qz85e Qz85d Qz85c Qz858 Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz30f Qz7a4 Qz789 Qz1b3c Qz1c84 Qz13cc Qz1c85 Qz7ca Qz3ba Qz255 Qz1dd Qz85b Qz85f Qz860 Qz257 Qz37d Qz1c83 Qz1c73.
Import Qzd9f Qza1 Qz1fe9 Qz1923 Qz1925 Qzc4 Qz206 Qz203 Qz275 Qz200 Qz274 Qz1418 Qz13e7 Qz13e3 Qz2c4 Qz6f Qzeb Qz136 Qz2e6 Qzaf Qzfa.
Import Qz1feb Qz1fea Qz1f62.

Import Relations.
Import Qzfce Qz1c1a Qzf58 Qz1fea Qz7ca Qz87a Qz30c Qz13d6 Qzf59 Qz207 Qz206 Qzb Qzd9f Qz96 Qz769 Qz2dc Qz275 Qz352 Qz1e3 Qz2ef Qz1ff0 Qz12c Qz70 Qz2df Qz377 Qz1feb Qz368 Qz2e5 Qz2c4.
Import Qz2015.
Import Qz1b7d Qz1b7e Qz782 Qz111c Qz13d4 Qz980 Qz981 Qz36a.
Import panSem.
Import Qz760 Qz769 Qz981 Qz980 Qz13b8 Qzaf Qz869 Qz788 Qzef0 Qz122f Qz136 Qz96 Qz12c Qz352 Qz9c Qza0.
Import Qz13e4 Qzf0e.
Import lemmas.
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.
Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Import Qz12a.

Import Qz12b.
Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.


Import Qz18f Qz37d.
Import Qz472 Qz477 Qz313 Qz255 Qz1de.
Import Qz33d.

Import Qz497 Qz121d Qzef0 Qz120c Qz11e9 Qzd9f Qze74.
Import Qz121e Qz1219 Qzf0d Qz1218 Qz121f Qzf4f Qz47c Qz2dc Qz206 Qz274.
Import Qz2d9 Qz47d Qzeeb Qz171 Qze14 Qzeec Qz487 Qz8a Qz197 Qz120e Qz488.
Import Qz1207.
Import Qz973 Qz4a2 Qz4a4 Qz49c Qz1221 Qz314.
Import Qz4a6 Qz256 Qz2d7 Qz1222.
Import Qz1ae2 Qz122c Qz1ade Qz1adf Qz1227 Qz1223 Qz1ae1 Qz1ae0 Qz1720 Qz499 Qz49e.
Import Qz11ad Qz1ae4.
Import Qz1ae7 Qz1aeb Qz1aec Qzee9 Qz171d.

Import Qz49a.
Import Qz11be Qz7ca.
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qza8 Qz278.
Import Qz982 Qz27b Qz2e3 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qzfb4.
Import Qz1b7e Qzfc5.
Import Qz1f71 Qz1c84 Qzf58.
Import Qz1418.
Import Qz1b7f Qz1b7d Qz13e2.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Import Qz305.
Import Qz8e.
Import Qz306.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz206 Qz37a.
Import Qz479 Qz2ef.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz0 Qz15 Qzaf Qz233 Qz246 Qz268 Qz26c Qz26a.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import Qz207 Qz206 Qz2d3 Qz2d6 Qz12c Qzfc Qz70 Qzbf.
Import Qz2db.
Import Qz2dc Qz352.
Import Qz2e4 Qz35b Qz368 Qz364.
Import Qz36a Qz119 Qz145 Qz18d Qz104.
Import Qz781 Qz479 Qz379.
Import Qz782 Qz13e7.
Import Qz1c83.
Import Qz1f72.
Import Qz30f Qz1dd Qz30a Qz468 Qz466 Qz871 Qz795 Qz3ba Qz259 ProtectedGlobal Qz30d Qz788 Qz46c Qz46f Qz37c Qz248.
Import Qz256 Qz1e3 Qz30c Qz872 Qz463 Qz469 Qz957 Qzefd.
Import Qz9b Qzb0 Qzf Qzb.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Qz128 Qz137 Qz3de.
Import alist.
Import panProps.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qzf2 Qz76 Qz3d6 Qz32d.

Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz45c Qz45a.
Import Qz307 Qz308.

Import Qz336 Qz317 Qz313 Qz25e.
Import Qz46b Qz46f Qz464.
Import Qz207.
Import Qz7cc Qz7aa.
Import Qz773 Qz747 Qz470.



Import Qz129 Qz13a Qza8 Qz1d9.
Import Qz1da Qz162.
Import MessageFields Qz9a.
Import Qz25b Qz1c6.
Import Qz25c.


Import Qz25f.


Import Qz10f9.
Import Qz1149.
Import Qz10fa.
Import Qz3ba.
Import Qz1159 Qz33f.
Import Qzd4 Qz8a Qz9c Qz9d.
Import Qz1e5 Qz1e9 Qz1fe Qz1e7.
Import Qz1ae Qz1c4 Qzec.
Import Qzfc3 Qz1237.
Import Qz201.
Import Qz202.
Import Qz203 Qz205.
Import Qz479.



Import Qz1f72 Qz2019 Qz47f.
Import Qz11c1.
Import Qz1b7f Qz1bf1.
Import Qz1c70 Qz1c04 Qz1bfd Qz1c00 Qz1c02.
Import Qz1c17 Qz1c0f Qzfc5.
Import Qz1c1d.
Import Qz1c1a Qzfc2.
Import Qz1401 Qz140f Qz4a1 Qz49e Qz1416.
Import Qz201a Qz1bf2 Qz1c72 Qz1c84 Qz1c83.

Import Qz201b Qz482 Qz1c01.
Import Qz1910 Qz1911.
Import Qz1412 Qz1914.
Import Qzef1 Qz1410 Qz1915 Qz1918 Qz1919.

Import Qz1928 Qz1ba7 Qz17aa.
Import Qz1c05 Qz1ba8 Qz1b30 Qz13e7 Qz1b20 Qz1b1f Qz13b8 Qz1b27 Qz13eb Qz13e3 Qz1b21.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qzf18 Qz506.
Import Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c.
Import Qz1c06 Qzf1d Qzf40 Qz1418.
Import Qz1c82 Qz1c73 Qz7cd Qz13d6.
Import Qz201d Qz201e Qz1414.
Import BBJump Qz2020 Qz1417.
Import BBSwap Qz2022.
Import Qz2023 Qz2024 Qz1fea Qz1925.
Import Qz2025 Qz2026.
Import Qz2027 BBPc.
Import Qz2028 Qz2029 Qz1bd9.
Import Qz202a Qz202b Qz202c Qz202d Qz1cb1 Qz1429 Qz1c85 Qz1c22 Qz1c2b.
Import BBCopy Qz2084.
Import Qz12f2 Qz7f8 Qz13c1.

Import Qze15 Qz17cf Qz785.
Import Qz1974.
Import Qz174a Qz17ce Qz17d1 Qz17d2 Qz1936 Qz13fd Qz281.
Import Qz1973 Qz1983 Qz1982 Qz1793 Qz191 Qzd93 Qzdd1 Qz1976 Qz1984 Qz1985.
Import Qz1c41 Qz125c.
Import Qz1c44 Qz1c42 Qz1c43 Qz16f3.



Import Qz47e Qz47d Qzf54 Qzf4f Qz47c Qz280 Qz22 Qz474 Qz47b Qz2de Qzf55.
Import Qz178c Qzf56.
Import Qz311 Qz33d Qz480 Qz143.
Import Qz18bb Qz18c0 Qzf20.
Import Qz1980 Qz203b Qz1972 Qz12dc Qz1929 Qz1971 Qz196f Qz196e Qz197c.
Import Qz197b Qz1b51 Qz2045 Qz2046 Qz1977 Qz1720 Qz95a.
Import Qz1b52 Qz1b56.
Import Qz1975 Qz13e2 Qz17d0 Qz1248.
Import Qz16c9 Qz13e1.

Import Qz2048 Qz1ebb Qz2047 Qz1970 Qz337 Qz1c45.


Import Qz1eb9 Qz1ebc Qz1c9c Qz1c9b Qz18f Qz477 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12a Qzf0e Qz314 Qz2c0 Qz11ad.
Import Qz101 Qza2 Qzed.
Import Qz1eba Qz2038 Qz1c6b.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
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
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qzdeb Qz169d.

Import Qz428 Qz429.
Import Qz170b.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qzf1f Qz348 Qz1709 Qze13 Qz84f Qzd6c.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzf95 Qzf26 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz1607 Qz1636 Qz162b.
Import Qz1707.
Import Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz15cf Qz161b Qz15da Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz1629 Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec.
Import Qz1737 Qze03 Qze2a.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1729 Qz281.
Import Qz174a Qz17ce Qz17cd Qz174c Qz17d1.
Import Qze14 Qze15.
Import Qzdfe.
Import Qzee9 Qz4d0.
Import Qz1025.
Import Qzee8 Qz17d2.



Import Qz1c6.
Import Qzec Qz1205 Qz972 Qzf9.
Import Qz1208 Qz1e7 Qz1225 Qz1c4.
Import Qz71e.

Import Qz1c98.
Import Qz1226 Qz1c9d Qz204b Qz192f.
Import SiteEm Qzfed Qzfea Qz469 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz956 Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz1037 Qzfd8 Qz1031 Qz1e4 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz1258 Qz1259 Qz13ba.
Import Qz16c5 Qz16c6 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz3d4 Qzcc5 Qz16c7.
Import Qz204a Qz16c8.
Import Qz1973 Qz2034.


Import Qz204e Qz204f Qz2050 Qz2051.
Import Qz2039 Qz2052 Qz2053 Qz1c45.
Import Qz2054 Qz2055 Qz49b.
Import Qz2e9 Qz2056 Qz2058 Qz1afd.
Import Qz2059 Qz2049.
Import Qz310 Qz342.
Import Qzf59.
Import Qzf5a.
Import Qzf5d Qze73.

Import Qz7f8 Qz7f7 Qz7b2.

Import Qz46a.



Import Qz205a Qz13db Qze0d Qz1a84.
Import Qz1ea1 Qz1ea2 Qz1ea4 Qz1ee6 Qz1e56 Qz205b.
Import Qz205e.
Import Qz205f Qz2061 Qz2038.
Import Qz13b6 Qzf5b Qz13b7.
Import Qz364 Qz775.


Import Qzf4e.
Import Qzb1 Qz47f Qz274 Qz482 Qz499.

Import Qz481 Qz280 Qz47e.
Import Qz49d Qz95.
Import Qz49e.
Import Qz49f Qz4a1 Qz4a9.
Import Qz975.
Import Qz2062 Qz1a86 Qz976 Qz20.
Import Qz125c Qz1708 Qz2063 Qz960 Qz16f2 Qz11.
Import Qz2065.
Import Qza14.

Import Qz468 Qz46c Qzefe Qz957 Qz45e Qz6de.
Import Qz785 Qz10b3 Qz487 Qz12dc.
Import Qz13b4 Qz955 Qz47c.
Import Qz13b9 Qzf5f Qzf5e Qz13c1.
Import Qz47b Qz47a.
Import Qzf63.


Import Qz4fb Qz4f9 Qz4c7.
Import Qz4d4 Qz4ce Qz4c9 Qzeee Qzeef Qz4cf Qz4cd Qz4cc.
Import Qz78 Qz79.

Import Qz1eb9 Qz1c6b Qz1eba Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12a Qzeec Qz314 Qz2c0 Qz11ad.
Import Qzf11 Qz1720 Qz197a Qzf60 Qz1ae1 Qz496 Qze32 Qza12 Qze00.
Import Qz143a Qzf46.
Import Qz122d Qzfc5.
Import Qz1192 Qz309 Qz463 Qz248 Qz45c Qz464 Qz462 Qz459.
Import Qz1ebd Qz1ebc Qz2035 Qz2085.
Import Qz2069 Qz2086.
Import Qz87e.
Import Qz7ca Qz95f Qz777 Qz111c Qz87a Qz1e3 Qzf58 Qzf5c Qzf61 Qz47d Qzf62 Qzf54 Qzf4f Qz350 Qz50f Qz7ad Qz339 Qz351 Qz30c Qz473 Qzd9f Qz380.
Import Qz878 Qz25e Qz13c2 Qz13d2 Qz7d9 Qz13c8 Qzede Qz95c Qz33b Qz950 Qz13c7 Qzda1.
Import Qz1c6d Qz1b7f.
Import Qzef0.
Import Qz2d1 Qz2ce Qz2bb Qz25c.
Import Qz2d2.

Import Qz97c Qz869.

Import Qz1b08.
Import Qz2cb Qz978 Qz979.
Import Qz2cc Qz1b09 Qzda5 Qzed Qz97b Qz977.


Import Qz2dd Qz2da Qz2d6.
Import Qz165 Qz164 Qz203 Qzfa.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz2d3 Qz190.
Import Qz358.
Import Qz359.
Import Qz2e7 Qz35a Qz35b Qz2db Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362.
Import Qz36a Qz366.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1.
Import Qz378 Qz37a.
Import Qz2c4 Qz312 Qz33e Qz209 Qz1dd Qz15.
Import Qz26.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz33f Qz781 Qz479.
Import Qz787 Qz951 Qz78a.
Import Qz12b Qz4f8 Qz2d0 Qz377 Qz967.
Import Qz1ad4 Qz2cd Qz2c6.
Import Qz1b0b Qzaf.
Import Qz1b0a Qz1b0c Qz1b0d Qz1add Qz1b01 Qz769.
Import Qz1b0e Qz1b16 Qz1af5 Qz97d Qz97a Qz1b14 Qz1af3 Qz1af1 Qz3c6 Qz10c4.
Import Qz1b17 Qz1b19 Qz1b1a.

Import Qzf33 Qzf34 Qzf37.
Import Qzf76 Qzf38.
Import Qz122e Qz13d7 Qz13d8.
Import Qz13de Qz13df Qz13dd Qz13d4 Qz13dc.
Import Qz13e0 Qz363 Qz357 Qz4c6 Qz2e6.
Import Qz965 Qz207.
Import Qz1b1f Qz13e7 Qz13e1.
Import Qz204c Qz788 Qz981 Qz980.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d.
Import Qz474.
Import Qz2068 Qz204d Qz2064 Qz475 Qz13d6 Qz2df Qzda6.
Import Qz13d3 Qz36b.
Import Qz1f71 Qz1b80 Qz1c6e Qz1b7e Qz13e2 Qz352 Qz476 Qz13b8 Qz122f Qzf0e Qz13e3.
Import Qz2087 Qz2028 Qz45f Qz2047.
Import Qz2088.
Import Qz128 Qzd9 Qzb0 Qz25 Qz191 Qz8e.
Import Qz1f Qz171.
Import Qz193 Qz13a Qz129.
Import Qz194 Qz8b.


Import Qz1a7.
Import Qz196 Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.

Import Qz18e.
Import Qz572 Qz571 Qz52e.
Import Qz1a0 Qz5c8 Qz9b Qz1ae Qz1b9 Qz19d Qzd5 Qz9c Qz9d Qzc4 Qzb Qzc7 Qz136 Qz1b8 Qzfe Qz1bd Qz819 Qz12c Qzb4 Qz96 Qz199 Qz99 Qz8a Qzf Qzd Qz318 Qz1700 Qz1ad8 Qz198 Qz195.
Import Qz1b5 Qz19c Qz7e2 Qz1bb Qz22 Qz99e.
Import Qz7e3 Qz512 Qz5a4 Qz514 Qz16fe Qz16fd Qz1ac9 Qz16ff Qz1b7 Qz1bc Qz1ad0 Qz515 Qz197 Qz564 Qz1b6 Qz1e Qz19a Qz59c Qz594 Qz1c3 Qz1b0 Qz1b3 Qz54d Qza0 Qz1ad9 Qz534 Qz192 Qz1ad Qz1ad7.
Import Qz1adc Qz1adb Qz5ca Qz432 Qz1aca Qz19f Qz1acd Qz1ada Qz53d Qz7fc Qz7fe Qz2ef Qz1ad3 Qz1acb Qz1ad2.
Import SourceAllocation.
Import Qz1b02.
Import Qz1b06.
Import Qz1b07 Qz1adc Qz1b25.
Import Qz7f5.



Import Qz4cd.
Import Qz13fd Qzeed.

Import Qzf76.
Import Qzfcb Qz13dd Qz13d4.
Import Qz13de Qzee8 Qzeef Qzf35 Qzeee Qz4d4 Qz4d0 Qzf36.
Import Qz1e8 Qz4d6.


Import Qz19ce.
Import Qz1210.
Import Qz1ba8.

Import Qz1c30.
Import Qzc1.
Import Qz1c3c Qz1c33 Qz13fe Qz2e9 Qz186a Qz1c3b Qz1c32 Qz1b42 Qzfc9 Qz1265 Qz1c1d Qz95.
Import Qz4c5 Qz1c24.
Import Qz1c40 Qz17aa.
Import Qz1c4b Qz1c50.

Import Qze14 Qz1c4f Qz277 Qz1ba9.


Import Qz1c2f Qzfe5 Qz1ff Qz157f Qz1bd3 Qzeeb Qz1e4 Qz192f Qzfaa.
Import Qz1c53.
Import Qz1c56.


Import Qz1c57 Qze8f Qz1c58.

Import Qz1bff.
Import Qz1d7f.
Import Qz1bf0 Qz1414 Qzf45.

Import Qzf39.
Import Qz11bf Qzef1.
Import Qz11c0.
Import Qz480 Qz9f4.
Import Qz2089.
Import Qz208a Qz208b Qz202a Qz2088.
Import Qz1bd7.
Import Qz959.
Import Qz102a Qz8e0 Qz1cbf Qz3bd.

Import Qz4cc Qz129 Qz135 Qz4c9 Qz9d.
Import Qzf33 Qzf19.
Import Qz120e Qz120c.
Import Qz1c4c Qz49b Qz35f Qz4f8 Qz876.
Import Qz1c5c Qz1156.
Import Qzf73 Qzf38.
Import Qz11e9 Qz191f Qze74.
Import Qz1c47 Qz1c5f Qzddd.
Import Qzf6b.
Import Qzf69 Qzf6e.
Import Qzf6f.
Import Qz1b14 Qz1b0d Qz196e.

Import Qz1b33 Qz1b80 Qz473.

Import Qz1b34 Qz1b3c Qz788 Qzefe Qz468 Qz46c Qz1192 Qz312.
Import Qz1b82.
Import Qz1b81 Qz471 Qz2d4.

Import Qz1b3b.
Import Qzf0c Qz4ae Qz2d2 Qzecf Qz4c6 Qz3c6 Qzb4 Qz2d0 Qz965 Qzef3 Qzda6.

Import Qzda3 Qzf70 Qzef5 Qzd9 Qz1d8 Qz99.

Import Qzf68.
Import Qz9c5.

Import Qz27b Qz27c Qz37f Qz380 Qz37e MessageFields.


Import Qz1c60 Qz1c65 Qz13c4 Qzf02 Qz1b17 Qz1ba5 Qz13c3.
Import Qz1c66 Qz1b4a Qz375 Qz1ba6 Qz143a.
Import Qzf7d Qz982 Qz2ce.
Import Qzd9f.

Import Qz1acd Qz1b03 Qz1acb Qz1add Qz1adb Qz16fe.
Import Qz1b2b Qz1b2d Qz1401 Qz13ff Qz1b2a Qz1b1d Qzef0 Qz4c7.
Import Qz1b2e Qz1b2f Qz1403 Qz1417 Qz2e8 Qz361 Qzee5 Qz362.
Import Qz13e9 Qz13d9 Qz122e Qz122f.
Import Qz13e0 Qz13d3 Qz769.

Import Qz1b26.
Import Qz1b31 Qz13eb.
Import Qz1c59 Qz1b20 Qz1b27 Qz1b1a Qz1b21 Qz1b29.
Import Qz13b8.
Import Qz1c67 Qz1cb7.
Import Qz1cb9 Qz16d1 Qzee1 Qz197c.




Import Qz1c54 Qz4a1 Qz49e Qz49f Qz4a0 Qz27a Qz1252 Qzdaa.
Import Qz1c52 Qz1f40 Qz1c51 Qz972 Qz22.
Import Qz13e1 Qzf58.
Import Qz1ba7 Qz1c4a.
Import Qz1cb6 Qz1cb4 Qz95b Qz1c5b.

Import Qz1cbc Qz1cbb Qz1930.
Import Qz986 Qz489 Qz980.
Import Qz2df.
Import Qz1c6c Qz18e Qz274 Qz1ae7 Qzf1f Qz122d Qz1b0f.
Import Qz1b7f Qz1c6e Qz121e Qz13e3 Qz1b1f.
Import Qz1c06 Qz13e2 Qz1b7d Qz1b30 Qz1418.
Import Qz1c07 Qz1bf2 Qz1bf1.
Import Qz1b7e Qz1c5a Qz13e7 Qz1c68.
Import Qz1c10 Qz1c04 Qz1c02 Qz207.
Import Qz1c6f Qz1bb9 Qz1c00 Qzf20 Qz1a68 Qz1bfd.
Import Qz1c18 Qz1bc8.
Import Qz1c71 Qz1c70.
Import Qz1c19 Qz1c17 Qz1c73 Qz7cd.
Import Qz1c23 Qz1c22 Qz1c85.
Import Qz1c25 Qz1bd9.
Import Qz1c2c.
Import Qz1c2b.
Import Qz1c8c.
Import Qz1cb3 Qz1cb2 Qz1cb1.
Import Qz1c3e Qz1c3d Qz1c31 Qz1c2e Qz1029.
Import Qz1cbe.

Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qz8a.

Import Qz483.
Import Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4a5 Qz37d Qz378.
Import Qz258 Qz4a6 Qz4a7 Qz359 Qz35e Qz1d2 Qz358 Qz36a Qz2dd.


Import Qz1cba Qz1cb5 Qz1c55 Qz171 Qz377 Qze0d.
Import Qz4a8.
Import Qz11ad Qzf0e.
Import Qz278 Qz253 Qz24b Qz252 Qz251 Qz6f Qzeb Qzec Qz116 Qzfc Qz127 Qz144.
Import Qz279 Qz209.

Import Qz1cc0 Qz1c2d.
Import Qz826.

Import Qz1f42 Qz1f41 Qz11be Qz1f43 Qz1cc1.
Import Qz1cc3 Qz1cc2 Qz1cc4.
Import Qz1cc5 Qz1cc8 Qz1cc9 Qz1cc7 Qz1cc6.
Import Qz1cca.
Import Qz1f44 Qz1ccb.
Import Qz9a8 Qz525.
Import Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz1b6 Qz987 Qz9c Qz5c2 Qz5c6 Qz1c0 Qz55b.
Import Qz822 Qz3cf Qz1a1 Qz5c0.
Import Qz9a9 Qz81b Qz80b Qz989.
Import Qz353 Qz9cb Qz9cd Qz350.
Import Qz818.
Import Qz197 Qzd12 Qzafd Qz505 Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84.
Import Qze85.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qze66.

Import Qzf95 Qze32.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf12 Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e.
Import Qz116f.
Import Qz119a.
Import Qzd77.
Import Qzd80 Qzdff.
Import Qz309 Qz1ee Qz1198 Qz465 Qz1187 Qz1197 Qzd8a Qzdfb Qzd22 Qzd2e.

Import Qzd01 Qz9cc Qzd2d Qz9f8 Qz957 Qz8a5 Qzcac Qzaff.
Import Qz1885.
Import Qz84b.
Import Qzd78.
Import Qza2a.
Import Qz7ca Qzb48 Qzb49 Qzb33.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Qz9af Qz9b1 Qz7ad Qz9c8 Qz11 Qz1e.
Import Qz1e3 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzc45 Qzd7f.
Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Ast HostMemory.
Import Qz1876 Qz118c Qzc41 Qz1197.
Import Qzf80 Qz2da Qzf81 Qzf83.
Import Qze33 Qze5d Qzf88 Qze6a Qzd7d Qz4f8.
Import Qzf8c Qzf0f Qze5e Qza0f.
Import Qze35 Qzf8e.
Import Qze6d Qzf8f Qzf8d Qzf27 Qzf26 Qzf28.
Import Qzf95.




Import Qz1abb.
Import Qz9a9.
Import Qz80c Qza11.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7f Qzd8a.
Import Qzd97.
Import Qze02 Qzd7b.

Import Qze10.
Import Qzf22.

Import Qzf12.
Import Qzea5.
Import Qzdfb Qz1ee Qz9cc Qzd2d.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea6 Qzdfd Qze13 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.

Import Qzebd Qzebe Qzecb.
Import Qzecd Qzf11 Qzf1f Qz1172 Qz1173 Qzf14 Qz1163 Qzf2e Qz1174 Qzf2b.
Import Qza01 Qz1171.
Import Qzea8.

Import Qz1183.
Import Qz11a0 Qz119f Qz11a4.
Import Qz11a6 Qz11a7 Qz1177.
Import Qz11a8 Qz1175 Qz11aa.
Import Qze29.
Import Qzd8d Qz196f Qz196e Qzc45 Qzd80 Qz89e Qz1700 Qza12 Qza0c Qz1607.
Import Qz1178 Qz117a Qz1179 Qz117e Qze32.
Import Qz1186 Qz1185 Qz1169 Qz11ab Qz1180 Qz117f Qz1a68 Qz1abc Qz1abd.
Import Qzf96.

Import Qza2 Qz8e Qz3c6 Qz19b Qz3cf Qz7b2 Qzc0.
Import Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad.
Import Qz7da Qz7d9 Qz7b1.
Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz7f3 Qz51e.
Import Qz5bf Qz5be Qz55b.
Import Qz7f4.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311.
Import Qz9e2 Qz9fa Qz9af Qz4b6.
Import Qz9fb Qzc2c.
Import Qzcfd Qz9d1 Qz5d1 Qz9d5.
Import Qzcfe.
Import Qzcff Qz8a5 Qz9f8 Qzd00 Qzaff.


Import Qzd01 Qz1187.
Import Qz11b6 Qz1ac3 Qz1ac4 Qz1ac2 Qz1ac1 Qz1abe Qz1abf Qz1ac0 Qzdff Qz1184 Qz1182.

Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qz1199 Qzd81 Qz116e Qz116d Qz116b Qzf2c.
Import Qz116f Qz1170 Qz119b Qz119e.
Import Qz1ac5 Qz1aba Qz1ac6 Qzf8b.
Import Qz13d0.
Import Qz197 Qz640 Qz5cb Qz3d4.
Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1.
Import Qza03 Qzcf3 Qzcf4 Qzc81.
Import Qzb1b.
Import Qz15 Qzec9.
Import Qz1d1 Qza0.
Import Qz1ac8 Qz1ac7 Qzeca Qza27 Qzafe Qz1886 Qz95b.

Import Qz258 Qz3ba Qz2c4 Qza1 Qz6f Qzeb.
Import Qzed Qz98c Qz11b2 Qz382 Qz11b1.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qz255.
Import Qz309.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1a0 Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.
Import Qza17 Qz3b0 Qz1df.
Import Qz5d5 Qz5d4 Qz463 Qza1f.
Import Qz1ba8 Qz1b2e Qz1b30 Qz1ba9.
Import Qz17aa Qz1ba7 Qz1b1f Qz1b0d Qzf20 Qzdfe.
Import Qz9b Qz2e9 Qz186a Qz1c2d.
Import Qz102a Qz1c2c.
Import Qz1c24 Qzfaa Qz1bd3 Qz1c25 Qz1e3 Qz95.

Import Qz257 Qz13e9 Qz13d9 Qz13ea Qzf1a Qzf1d Qz274.
Import Qz1cca Qz1ccb Qz1cc8.
Import Qz1c2f Qz13eb Qz1b27 Qz1cb5.
Import Qz3bb Qz11b3 Qzc8c Qz1ccc.

Import Qzf46 Qzf48.
Import Qz130d Qz1bef Qz45f Qz26 Qz7a5 Qz7a6 Qz16b6.
Import Qz1bf7 Qz505 Qz4cb Qz22 Qz27c Qz1e5 Qz1bfa Qz1bf9.
Import Qz13e6 Qzeeb Qze14 Qz1bfe.
Import Qz1c00 Qz1c03 Qz1915 Qz486.
Import Qz489.
Import Qz1c04 Qz1bf3.
Import Qzeef Qz4d4 Qz256 ProtectedGlobal.
Import Qz1bf4 Qz1bf5 Qz4d6 Qz4a1.
Import Qzc4 Qz166 Qz6e2 Qz164 Qz206 Qz203 Qz275 Qzd9.
Import Qz1bf8 Qzb0 Qz4c5 Qzf1c Qz165.
Import Qz8a.
Import Qz754.
Import Qz438 Qz1bf6 Qz1e8.
Import Qz1bee Qzf47 Qz1c0f Qz1bf0 Qz1bff Qz785.
Import Qz1c10 Qz1c11 Qz1c12 Qz1c0e Qz1c0b Qz1c0d Qz1b2b Qz1c07 Qz13e0 Qz13fe Qz13fd Qz1412 Qz1414 Qzf0d.
Import Qz1c19 Qz1c1d Qz1c21 Qz1c22 Qz1bd7.
Import Qzf Qzd Qzb Qz16 Qzfab Qz96 Qz12c Qz136 Qz1e Qz15d Qz15e Qzfc5 Qzef0 Qz769 Qz35c Qzaf Qzf0e Qz2d0 Qz99 Qzb4 Qz1e6 Qz9c Qzd9f.
Import Qz1418 Qz13e7 Qz13e2 Qz13e1 Qz13d3 Qz13e3 Qz122f Qz2e6.
Import Qz11ad Qzd5 Qz352.
Import Qz1419 Qzfda Qz1427 Qzfd9 Qz1d0 Qz1dd Qz2ef Qzda6 Qz9d Qz36b Qz12b Qz190.
Import Qz1c1a Qz1c1b.
Import Qz1c1c Qz192f Qz12ca.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz11c Qz11d Qz139 Qz37a Qz8e2 Qz10f1 Qz1057 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Import Qz13b3 Qz1308 Qz130b Qz12f2.
Import Qz1bae.




Import Qz1bc8.

Import Qz1bd0.
Import Qz1bd2 Qz1bd5 Qzfaa Qzfb4 Qz1bd4.
Import Qz1bd6 Qz1bd9.
Import Qz1bda Qz1bdb.
Import Qz1bcb Qz1bdc.
Import Qz506 Qzeed Qzef2 Qzef4.
Import Qz1e4.
Import Qz1bdd Qz1bde Qz1bd8 Qz1bd7 Qz11c0 Qz11be.
Import Qz1bdf Qz1031 Qz160 Qz133 Qz1be0 Qz1be3 Qz1915 Qz48f Qz1416 Qzfda Qz1427 Qzfac Qzfc2.
Import Qz102a.
Import Qz1c23 Qz1c26 Qz1be7 Qz1be5.
Import Qz1bd3 Qz1c24 Qz1c1d Qz95 Qz1bea.

Import Qza07.
Import Qz192c.
Import Qz1bc6 Qz1c19 Qz1c18.
Import Qz1c25.
Import Qz1c27 Qz502 Qz1c28 Qz1c29 Qz1c2a Qz1c2b.

Import Qz1c06 Qz1928.


Import Qz1b13 Qz1af5 Qz1af3.
Import Qz383.
Import Qz1b1b Qz1b07 Qz1acd Qz1700.
Import Qz129.
Import Qz970 Qz1b1c.
Import Qz14dd.
Import Qz1af2 Qz1c6 Qz1b1e Qz1b19.

Import Qzdee Qzdf4.



Import Qz1b2c Qz1212 Qz1add Qz1b03.
Import Qz18f.
Import Qz1b0d Qz1b14.

Import Qz1a68.


Import Qzf02 Qz143a.
Import Qz1b32 Qz1b3b Qzda0.
Import Qz17aa.
Import Qz1b47 Qz1b46.
Import Qz1b25.
Import Qz15d0.
Import Qz1ae Qz175.
Import Qz19b Qz19d Qz199 Qzfe.
Import Qz19c Qz1b5 Qz1b9.

Import Qz1bb Qz1b7.
Import Qz195.
Import Qz1bc.
Import Qz1be Qz1bf.

Import Qz510.
Import Qz511 Qz1ad.

Import Qz51f Qz5c1.
Import Qz19a Qz1ac9 Qz16fe.
Import Qz1aca Qz16fd Qz579.
Import Qz1ccf Qz1acb.
Import Qz519 Qz517 Qz1ac Qz51d Qz51c Qz1ab.
Import Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza10 Qza0e.
Import Qza13 Qze03 Qz592 Qze19.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze24 Qz537.
Import Qze25 Qze2c Qze1f.
Import Qze2d.
Import Qze2e Qze2f.

Import Qze52 Qze4e Qze51.
Import Qze59 Qze34.
Import Qz9a2.
Import Qze61.
Import Qze65 Qze62.
Import Qz7f5 Qz382.
Import Qz1cca Qz1ccb.
Import Qzf41 Qzf42 Qzf44 Qz798.
Import Qzf45 Qz1411.
Import Qz13e0 Qz13e7 Qz13d3.
Import Qz1bcf Qz1bb6 Qz1bef Qz16b6 Qz98d.

Import Qz1c6f Qz1bfc.
Import Qz1c07 Qz1b2b Qz1bf3 Qz121f Qz486.
Import Qz1c00 Qz13b8 Qz1bfd.
Import Qz16b7 Qz130d Qz8a6 Qzd44.
Import Qz1412 Qz13fe Qz1410 Qzeec Qz13fd Qz192e Qzef3 Qz192f.
Import Qz1931.
Import Qz1c10 Qz1b2e Qz1b1f Qz1b26 Qz1b1d Qz1b21.
Import Qz19ce Qz1c13 Qz1a35.
Import Qz1cef.
Import Qz1c78.




Import Qz9ea Qzda4 Qz7cd.

Import Qz97d Qz97a Qz13c3 Qz13c4 Qz13c5.

Import Qz1cf1 Qz1ba6 Qz1b20 Qz1b17 Qz1c60 Qz1b29 Qz1b1a.
Import Qz1b4a Qz1b31.
Import Qz1b27 Qz1b30 Qz13e3.
Import Qz111c Qz13e8 Qz1b7d.
Import Qz1cb4 Qz1ba7 Qz1c5b.
Import Qzd08.
Import Qza2a Qzb48 Qzb49 Qzb33.





Import Qz9d8 Qz9d9.

Import Qzb2d Qzb2e Qzb4a Qzb2f.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7.
Import Qzcb8 Qzcad Qzc81.
Import Qzce8 Qzce7 Qz2be Qzceb.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72.
Import Qzd73 Qzcef Qzd74.
Import Qzd69.
Import Qzd8a Qzd97.
Import Qze79 Qze0f Qzd0f.

Import Qz1173 Qz1163.
Import Qz1174 Qz1171 Qz1177 Qz116d.
Import Qz1182 Qz1184 Qz11a0 Qz119f Qz11a4 Qz11a6 Qz11a7.
Import Qz4cf Qz4ff Qz423.
Import Qz1ba Qz972 Qz277 Qza8.
Import Qz278 Qz982 Qz27b Qz4fe Qz2ce Qze07.
Import Qze08 Qze09 Qzdac Qzdab.
Import Qze0a Qze05 Qz4f7 Qze0c Qzddc Qzdd4.
Import Qzf65 Qzf67 Qzf74.
Import Qzf73 Qzf77 Qzf78 Qzf76 Qzf75.
Import Qzf7d Qzf7f.

Import Qzfa6 Qzfa7.
Import Qz11bd Qz11c9 Qz11c6 Qz11ce Qz11d3.


Import Qz11d5 Qz11b9.


Import Qzf86 Qz985.
Import Qzf87.


Import Qzfa2.
Import Qzfa4.
Import Qzfa5 Qzfa3.
Import Qzfa8.
Import Qz11d7.
Import Qz10bb Qz11e7 Qz11d6.

Import Qz1cf6 Qz11e8.

Import Qz13d0.

Import Qzf56 Qz1cf7.
Import Qz1d5f.
Import Qz1cbb Qz1d60.
Import Qz1d61 Qz1d64.
Import Qz1d65 Qz1d66 Qz1d5d Qzf69.
Import Qz1d67 Qz1d6b.
Import Qz1d6e Qz11d4 Qz1d54.
Import Qz1d73.
Import Qz1d74 Qz357.
Import Qz1b7f Qz1d75.
Import Qz1d76 Qz11c1.

Import Qz1d77.
Import Qz1d78 Qz482 Qz2df Qz47f.
Import Qz1d84.

Import Qz1ced Qz1cee Qz1cf0.

Import Qz25f.

Import Qz116f Qz116e.
Import Qz1cce Qz1ac0 Qz1ccd.
Import Qz166 Qz4c5.

Import Qz1219 Qz1cea.

Import Qz120d.
Import Qz1cec Qz120e Qz1ceb Qz1cb5 Qz1cc8.
Import Qzf4d Qzf4b.
Import Qz1ae6 Qz121d Qz121b Qz11e9 Qz121c Qzf4f Qzf54.
Import Qz1ae7.
Import Qz13eb Qz11f0.
Import Qz1abe.
Import Qzf88.

Import Qzf89 Qzf24.
Import Qzf98 Qzf99 Qzf8a.
Import Qzf9a.
Import Qz1183 Qz1186.
Import Qz11a8 Qz11ca Qz116c Qz116b Qz1170 Qz11d0.
Import Qz11d2.
Import Qz1c4.
Import Qzf96 Qz11d1.
Import Qz1ccc Qz1418 Qz11ad Qzfc5 Qz13e2 Qz13e1.


Import Qz192 Qze01 Qze00.
Import Qze5e Qze33 Qze5d.
Import Qzf13.
Import Qz165a Qz1650 Qz15fd Qz1659.
Import Qz1639 Qz1657 Qz163d Qz160b.
Import Qz163a Qz17c6 Qz1651 Qz1635.




Import Qz951 Qz952.
Import Qz95a.
Import Qz7d9.
Import Qz1f44 Qz1d86 Qz1725 Qz1f45 Qz1cd0 Qz1a87 Qz157f.
Import Qz30d Qz467 Qz259.
Import Qz469.

Import Qz46b Qz7aa Qz7ac Qz7a9 Qz7c6 Qz7c9 Qz337 Qz7c8 Qz7c5.
Import Qzed Qzc1 Qz12 Qze.
Import Qz14 Qz45b Qz13 Qz1f1.
Import Qz468.

Import Qzec3.
Import Qz488.

Import Qzec4.
Import Qzf80.
Import ReachReturning Qzf9c.


Import Qzf30.
Import Qz208d Qz1f46 Qz1d85.
Import Qzf9b.
Import Qzee9.
Import Qzf82 Qze15 Qze14.

Import Qzdaa.
Import Qz1ff Qze06 Qzf34 Qz963.

Import Qzf84.
Import Qzd6 Qz2d9.
Import Qz2d6.
Import ReachKey Qzfa9 Qzf9e Qzf9d Qzf83 Qz2da.
Import Qz5ef Qz85d Qz30e Qz79e Qz381.
Import Qz463 Qz464.
Import Qz98a Qz1f2 Qzd2.
Import Qz98b Qz79f.
Import Qz98c Qz990 Qz994 Qz7fa.

Import Qz995.
Import Qz4d4 Qz4a4.
Import Qz960 Qz1e8.
Import Qz961 Qz250 Qz490.
Import Qz962.
Import Qz986 Qz279.


Import Qz19e Qzfc.
Import Qz2091 Qzf7e Qz1e5 Qzf85.


Import Qze29 Qz518.
Import Qzf10 Qze6c Qze73.


Import Qz2093 Qz2092 Qz2090 Qz208f Qz1930 Qz1f40 Qzf81.
Import Qzf58 Qz70 Qzf64 Qzf3a Qzeeb Qzf63.

Import Qz1bb0 Qz1bb3 Qz1bb4 Qz1bb2 Qz47d Qzf62 Qz33d.

Import Qz1bb9 Qz1719.
Import Qz1bc0 Qz1bc3 Qz171a Qz1bc4.



Import Qz209c Qz209a Qz2099 Qz2098 BBCall Qz2095 Qz2094 Qz209d Qz1bb5 Qz1bd1 Qz1bcc Qz1bca Qz1bc5 Qz1bba Qz1bc9 Qz1bb1 Qz95c.


























Import Qz2c88.




Import Qz7b3 Qz7ce Qz34b Qz7b1.
Import Qz9b0 Qz9b1 Qz9c8 Qz11.
Import Qz9d4 Qz9dd Qz4b5.
Import Qz462 Qz9e1 Qz849 Qz7f3 Qz988.
Import Qz9fb.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz50a.
Import Qzce5 Qz208.
Import Qzc44.



Import Qze77 Qze7a.


Import Qze9f.




Import Qzec Qz27c.

Import Qz1579 Qz1585 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a.
Import Qz178b.
Import Qzd9e Qz12e4.
Import Qzc46 Qz125c Qzee5.





Import Qze7c Qze76 Qze7d.
Import Qze86 Qze8a Qz7b0 Qz7b5.

Import Qzed0 Qzea3.






Import Qz112f Qzaff Qz5d1.
Import Qze98 Qzeaa Qz918 Qze9d.

Import Qzf2c Qzf2d Qzf2e.



Import Qzebc.
Import Qzeae.
Import Qz1164 Qz1162 Qzf14 Qzeb0.
Import Qz1165 Qz1166 Qz1167 Qz1168.
Import Qzed4 Qzed3.
Import Qzed6 Qzed8.
Import Qz115a.
Import Qz1150.
Import Qze12.


Import Qzdfb Qz465 Qz30a Qzd22 Qzd2e Qz9f8 Qzd2d.

Import Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz1b6 Qz5c6 Qz55b.
Import Qz3cf Qz1a1.
Import Qz989.
Import Qz9cd.
Import Qzafd.
Import Qze84.

Import Qze11.
Import Qzea5.
Import Qzeb8.

Import Qzebe Qzecb.
Import Qzecc.

Import Qze02 Qz9a9.

Import Qzea7 Qze13 Qzea8 Qze0e.
Import Qzeaf Qzeb1 Qzeb3 Qzeb5 Qze96.
Import Qz339 Qz9ec Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0.
Import Qz9f1 Qz7f1 Qz9f2.
Import Qz9e8 Qz9f3 Qz345 Qz349 Qz7f7.
Import Qzd9a Qz9f6.
Import Qzd24.
Import Qzde2 Qzde3 Qzda1 Qz206.
Import Qz9e7.
Import Qzb17 Qz9ad.
Import Qzde5.
Import Qzde6 Qz10f Qz112.

Import Qz99.
Import Qza27.
Import Qz105.
Import Qz13b Qz1b8.
Import Qze97 Qz1e6.
Import Qz525 Qz5c2 Qz5c0.
Import Qze99.
Import Qzeab.
Import Qzead.
Import Qz165 Qz164 Qz203 Qz200 Qz275 Qzfa Qz6f.
Import Qz356 Qz2dc.
Import Qz18e Qz2d3.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db.
Import Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363.
Import Qz366.
Import Qz36c Qz374.
Import Qz37b.

Import Qz782 Qz786 Qz781 Qz479.
Import Qz4af.
Import Qz78a.




Import Qz1df.




Import Qz858.

Import Qz85f Qz860.






Import Qzeb2.



Import Qz1c0.
Import Qz5d8 Qz633 Qzc8c Qz432.
Import Qz17db.
Import Qz17df.
Import Qzea4 Qze8c Qzdea Qze94.
Import Qzf2b.



Import Qz114f Qzea6 Qzea9 Qzeb6 Qzebd Qz1172 Qzecd Qz11ee Qzed9 Qzeda Qz115b Qzed5 Qzeb7 Qz115e Qz17dc Qz17e0 Qzece Qz115c Qz115f Qzedb.
Import Qz17e1.
Import Qz2c8a Qz2c89.



Import Qz13c7 Qz87e.






















Import Qz17e3 Qz17da.



Import Qz50f.

Import Qz9ca.



Import Qzcf0.

Import Qzd02.



Import Qze75 Qz9aa Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e.
Import Qzdfc Qze7b.
Import Qze7e Qze80 Qze81 Qze85.
Import Qze89.
Import Qzea2.


Import Qzd7c.




Import Qz9e9.

Import Qzd04.
Import Qz17e8.

Import Qz9ab.

Import Qzcf7.
Import Qzd76.





Import Qzd14.


Import Qzd7e Qz1459.
Import Qz17ec Qz17ed.


Import Qz9af.

Import Qz9fa.
Import Qzcf9 Qzcfb Qzcfa.
Import Qz9cb.

Import Qz17eb Qz17ea.


Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz342 Qz1d5.
Import Qz34d Qz1d4.
Import Qz34f.
Import Qz306 Qz307.
Import Qz308 Qz309.
Import Qz17f0 Qz17f1 Qz2c86.

Import Qz209f Qz209e.
Import Qzddd Qz2e4.
Import Qz17e9 Qzd9b Qzde0.
Import Qz9d6 Qz2005 Qzd8c.
Import Qz1e3a Qz18bf Qz156e.


Import Qz1ffd.

Import Qz2000.
Import Qz2003 Qz2008 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f.
Import Qz5e2 Qz2002 Qz1fff.
Import Qzea0.
Import Qzf66 Qz18d2 Qz191.

Import Qz2007 Qzf57.
Import Qz2c8e.


Import Qz2c90.
Import Qz2c8f.
Import Qz859 Qz2e6.
Import Qz13c6 Qzef8 Qz4c7.
Import Qz1b3d Qz1b3e Qz1b40 Qz11fa Qz1b41 Qze6e Qz85a Qz853 Qzef7.
Import Qz48a Qz78d Qz790 Qz78b Qz9c.
Import Qz12b Qz795.
Import Qz789 Qz796.
Import Qz79b.

Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6.
Import Qz863.
Import Qzda2 Qz999.
Import Qze95 Qzb12.
Import Qz861 Qz866 Qz867 Qz868 Qz865.
Import Qz870 Qz869 Qz875.
Import Qz4db.
Import Qz2ca Qz1ee.
Import Qzebf Qzddf.
Import Qz324 Qz9eb Qzec0 Qzd29 Qzec1 Qz2e3.
Import Qzdfd Qz5dd.
Import Qzedd Qz86f Qz340.
Import Qzf0c Qzda6 Qz4ae Qzecf.
Import Qz122f.
Import Qz197c Qz115d Qz873 Qz872 Qz788 Qz466 Qz46c.
Import Qz1b3c Qz1b34 Qz1feb Qz2018 Qz1230 Qz1b33 Qzeb.

Import Qzf11 Qz19b8 Qz1ae8 Qzf31 Qzf32 Qzf0e Qz27d Qzef0 Qz17e2 Qz1762.
Import Qzf33.
Import Qz2d2 Qz2c6.
Import Qz2d4 Qz373.
Import Qz375 Qz202 Qz378 Qz36a.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Import Qzee3 Qzb04 Qzee2 Qzee1.
Import Qzee4 Qzf79 Qzf7a Qz376.
Import Qz2c87 Qzf7b Qzf38 Qz1ae5.
Import Qz256 Qz78e.



Import Qz18d6 Qz1e3d Qz791 Qzde1 Qz85b Qz793 Qz37d Qz255 Qz1e39 Qz1e3c Qzed2 Qz4f8 Qz36b Qz45f Qz196e Qze16 Qz18bb Qz18c0 Qz1e32 Qz1e34 Qz18d5 Qz1839 Qz9f5 Qz9f4 Qze9e Qzdfe Qze92 Qzed1 Qz3bb Qze91 Qzda3 Qz312 Qz3ba Qz2c4 Qz34c Qz26 Qz7ca Qz1e33.
Import Qz18de Qz1e42.
Import Qz1e3b.
Import Qz1e41 Qz1e44 Qz18ea Qz1847 Qz1518 Qz9cc Qz1e45 Qza01 Qz18fd Qz1e46 Qzeb4 Qz1e47 Qz18e1 Qz876 Qz79d Qz79c Qz7a2 Qz7a3.
Import Qz1e48 Qz1e50 Qz1e5b Qz1dbd Qz1e51 Qz1e53 Qz1e4e Qzec5 Qz864 Qz1e4b Qz1e4a Qz1e49 Qz1e4d Qz1e54 Qz7a1 Qz18df.

Import Qzf43 Qz489 Qz785.
Import Qz18d7 Qz78f Qza2 Qz12dc.


Import Qz144a Qzd79 Qzd78 Qz89e Qz84b Qz848 Qz84d Qzd8b Qzd7f Qz9a7.
Import Qz1532 Qz1508 Qz1457.

Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Import Qz844 Qz15d2 Qz846.
Import Qz1da7 Qz15e2.
Import Qz1da9 Qz49f Qz4a1 Qze8f.
Import Qz85c.
Import Qz1dc1 Qz1da8 Qz49e.
Import Qz1dc2.
Import Qz209 Qz505.
Import Qz1dc6.
Import Qz1dc7 Qza14.
Import Qz1de3 Qz1f78 Qz95b Qz1790.

Import Qz350 Qz351.
Import Qz352 Qzb4 Qz353 Qzaf Qzd7 Qz355 Qz4b0 Qz2e2.
Import Qz4b1 Qz4b6 Qz137 Qz311.
Import Qzde4 Qz957 Qz1008.
Import Qz1019 Qzefa Qz2d0.
Import Qz30f Qzc4 Qz959 Qz487 Qz9c9.
Import Qz987 Qz18dc Qzd12 Qzd13 Qz9a8 Qz34e Qz7ad Qz9ee Qze83 ProtectedGlobal Qz258.
Import Qz459 Qz1d6 Qz348 Qz190 Qz18dd Qz79a Qzde9 Qzde8 Qz9cf Qzcfe Qz794 Qz799 Qz8e Qz509 Qz9d Qz787 Qzde7 Qzd9f.
Import Qz101c Qz2006 Qz2c8b Qz101b Qzd9c Qzd9d Qz33b Qz4b2 Qzdde.
Import Qz1e5c.
Import Qz85e.
Import Qz1e87 Qz1deb Qz1dec Qz1cae Qz1e5d Qz197e.
Import Qz1de4 Qz1de5 Qze0d.
Import Qz1974 Qz1029.
Import Qz1e60 Qz2c91 Qz1de2 Qzd5 Qz1dc4 Qz1daa Qzd77.
Import Qz2c92 Qz2c94 Qz1e5e Qz1e5f.
Import Qz1dac Qzd75 Qz1dab Qz483 Qze93 Qz87b.
Import Qza1 Qz1791 Qz1265 Qz2c1 Qzfc9 Qz17d9.
Import Qze6d.
Import Qz1e08.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qz162b Qz1629 Qz170b Qz281 Qzd6c.
Import Qzd7b.
Import Qz1607 Qzf1f Qz769 Qz136.
Import Qzc42 Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz96 Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qzc45 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66 Qz13fc.
Import Qz15dc Qz15da Qzf20 Qzd80 Qz156a Qz15d1 Qzd7d Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd81 Qzd8d Qza0c Qz1502 Qza11 Qz145a Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd71 Qzd5b.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa.
Import Qz14fe Qzd6c Qzdee Qz1566.
Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.




Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz19f9 Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e.
Import Qz849.


Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1deb Qz1de9 Qz1de3 Qz989 Qz5c2 Qz5c0 Qz1c Qz1a79 Qz7f2 Qz9a2.
Import Qz1a25.
Import Qzf0f Qz1a23.


Import Qza0f Qzd8c.
Import Qz1e61 Qz19cd.

Import Qz1e6b Qz1e7c Qz1ef5 Qze9e.
Import Qzf11.
Import Qz1e77.
Import Qz1efc.
Import Qz1efd Qz1efb Qz1f78 Qz1790.
Import Qz2c93 Qz2c96 Qz1f02 Qz174f Qz1e01 Qz2c94.

Import Qz2c99 Qz2c98 Qz2c97.


Import Qzf1f Qz769.
Import Qz18d6 Qz18d7 Qz18ce Qz1773 Qz18d5 Qz15af Qz79a Qz79c Qz799 Qz18d9 Qz12dc Qz95a Qz17d4 Qz13fc Qz3bb Qz7a2 Qz7a3.
Import Qz7a1 Qz18da.
Import Qz18db Qz18de Qz18e0.
Import Qz18d2 Qzd7d.
Import Qz137.
Import Qz1d1 Qz1cad.
Import Qz3ce ProtectedGlobal Qz348 Qz24e Qz754 Qzdaa.
Import Qz258 Qz1030.
Import Qz18e1.
Import Qz970 Qza2d Qzd5 Qz13b Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4.
Import Qz1000 Qz822.
Import Qz7da Qz19d.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz1439.
Import Qz143d Qz1436 Qz1431.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz14fd Qz1e5d Qz145a.
Import Qz1ef7 Qz1e78 Qz14ff.
Import Qzd80 Qz84d Qz84b Qzc45 Qzd81 Qzd7b Qz89e.
Import Qz1210 Qzdff Qzf20.
Import Qz1e62 Qz176f Qz192c Qz1ae9 Qz1ef6.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qza02.
Import Qza04 Qza05 Qza03 Qz80b Qz80c.
Import Qza06.
Import Qza08 Qza0a.
Import Qza0b Qz83c.
Import Qz1b6 Qz19f Qz81b Qz1c0 Qz1bd.

Import Qza11.
Import Qza07 Qz848 Qz81f.

Import Qz1efa Qz1ef9 Qz1e5f.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1700 Qz180c Qz45f.
Import Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.
Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qza0 Qze0d.
Import Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz2da Qz79b.
Import Qz1de7 Qz17de Qze32 Qz1791 Qzd75.
Import Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e29 Qz1e22 Qz1e23 Qz1e25 Qz5d8.
Import Qz1e27.
Import Qzc7 Qz1ee Qz3d4 Qz2e9 Qz11 Qz509 Qz181b.
Import Qz110d Qz351 Qz16e9.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz342 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd.
Import Qz1826 Qz1827 Qz1031.
Import Qz1828 Qz1829.
Import Qz1822 Qz1823.
Import Qz1e2a Qz1e2b Qz182a Qz16ee Qz16e7 Qz1825 Qz7a5 Qz7a6 Qz7b2 Qz16de Qz427 Qzefb Qz1265 Qz192f Qz4a1 Qz49f.
Import Qz1192 Qzf Qzd Qz1d0 Qz1dd Qz30f Qz1e3 Qz9b Qz255 Qz2ef Qz16fb Qz1c9f Qz79f Qz1029 Qz1697 Qz1e2 Qz1ca8 Qz1ca5 Qz1ca9 Qz1a0 Qz96 Qz125c Qzb Qz12c.
Import Qz1c9c Qz1c9b Qzfc9 Qz102a Qz3de Qz16c8 Qz1e Qz169d Qz136 Qz16f8 Qz16a3 Qz1cac Qz1c95 Qz8e Qz9d Qz306 Qz13ba Qz1038 Qzb0.
Import Qz7d2 Qz953 Qz5d4 Qz7b4 Qz5d5 Qz5d6 Qz432 Qz1283 Qz248 Qz459 Qz1cae.
Import Qz45c Qz5ef Qz15 Qz462 Qz45e Qz26 Qz45d Qz428 Qz5d7 Qz633.
Import Qz785 Qz1248 Qz1974 Qza1 Qz483 Qz487 Qz1e1e Qz1e1f Qz1e0b Qz1e0c Qz954 Qz256.
Import Qz1e2d Qz1e2c Qz1e20 Qz1e21.

Import Qz1e16 Qzefb Qz1e1a Qz1e1d Qz1e19 Qz3d8 Qz1e12 Qz1e14 Qz1caa Qz1c92 Qz1c91 Qz1ca7.
Import Qz1791 Qzfc9 Qze32 Qz87b.
Import Qzf12 Qz7f5 Qz17d9 Qzd8d Qza0f.
Import Qz1a0e Qzd7b Qz1bd Qz163e Qze93.
Import Qz459 Qz1248.

Import Qz2be Qz9af Qz84f Qz7d2.
Import Qz1e27 Qz1dc0 Qz1dc1 Qz1e5f Qz1e7c Qz1e7b Qz1dac Qz1e03 Qz85c Qz1e81 Qze0e Qzd6c Qzd6e Qz45f Qza01 Qzd02 Qz5d5 Qze13 Qzd77.
Import Qz1e82.
Import Qzcbc Qz7a6 Qz9fb Qz9f7 Qz34e.
Import Qz200.
Import Qz1033 Qz1283 Qz953 Qz102a Qz1029 Qz1038.
Import Qz1de3 Qz10e2 Qz1dff Qz1974.
Import Qz1e00 Qz8a Qz4a3 Qz2fc Qz16f2.
Import Qz7ad Qz1dc7 Qz1e06 Qz310 Qz342 Qz174f Qz1e05.
Import Qz1265.
Import Qz1efc Qz1e07 Qz17de Qz1a25 Qz1a23.
Import Qzd81 Qzd80 Qz89e Qz848 Qzd79 Qzd78 Qzd7d.
Import Qz1eff Qzcbd Qza02 Qz9fa Qz7a5 Qz9b0 Qz1dcb.
Import Qz1f01 Qz1efe Qz1e1e Qz1de8 Qz1b7c Qz125c Qz1ef6 Qzf1f Qz769 Qz19cd.
Import Qz1dab Qz847 Qza12 Qzd75 Qza0c Qz5bd.
Import Qzd7a.
Import Qz1efa Qzdff.
Import Qz7a1 Qz186a Qz13fc Qz180c Qz1b8 Qz1d1.
Import Qz754 Qz5cd Qz343 Qzbf.
Import Qz137.
Import Qz8e Qz16e8 Qzdaa.
Import Qz2c1 Qz2e9 Qz1d9 Qz80b.
Import Qz251b Qz1cad Qz1cae.
Import Qz1e77 Qz1e6a.
Import Qz1efd Qz2c9a.
Import Qz2c9b Qz1de9 Qz176f.
Import Qz865 Qz988 Qz989 Qz994 Qz1db Qz209 Qz990 Qz993 Qz998 Qz876 Qz991.
Import Qzd21 Qzec7 Qzec6 Qzec5 Qzec8.
Import Qz250 Qzafe Qz822 Qza27.
Import Qz18e1 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qzc42 Qzc45 Qz96 Qz255 Qz2ef Qz26 Qz864.
Import Qz79d Qz18eb Qz505 Qza0 Qz18d7 Qze0d Qz18fb Qz969 Qz17d4 Qz1e2.
Import Qz9cc Qz487 Qz987 Qz18dc.
Import Qz18fc.
Import Qz787 Qz37b Qz782 Qz786 Qz489 Qz483 Qz1d0 Qz1dd Qz30f Qz257 Qz37d Qz3c6 Qz375 Qz959.
Import Qzf Qzb Qz9a.
Import Qza1 Qza2 Qzd.
Import ProtectedGlobal.
Import Qz22 Qz18e Qz136 Qz99 Qz9d Qz12c.
Import Qz2c9c Qz18fd Qz1f00 Qz95a Qz258.
Import Qz30a Qz1857 Qz306 Qz5d7 Qz633 Qz5d8 Qz5d6 Qz432 Qz5d4.
Import Qz30c Qz15 Qz79e Qz463 Qz464 Qz1ee Qz309 Qz248 Qz12dc Qza14 Qz1e3 Qz9b Qz1a0.
Import Qz1f02 Qz1e01.
Import HostMemory.
Import Qz1bec Qz1beb Qz1be9 Qz207 Qz2df Qzf59 Qzfe5 Qz959 Qz1026.
Import Qz1bed Qz487 Qzef0 Qz10e5.
Import Qz344.
Import Qz7b Qz22 Qz8e Qz9c Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1.
Import Qz420 Qz7c Qz343 Qz10.
Import Qz421 Qz13b Qz1df Qz2c0.
Import Qz2bb Qz2bd Qz2bc Qz258 Qzd4 Qzc4 Qz9d.

Import Qz425.
Import Qz426 Qz427 Qz3da Qz3d7 Qz3d8 Qzd7 Qz1b8.


Import Qz1bee Qz4cb Qz3d4 Qz1ee Qz2e9 Qz506 Qzfd5 Qz16c3 Qz102a Qz1be8.


Import Qzfc9.

Import Qzed Qz3f6 Qz4d4.
Import Qzeec Qz11ad Qz1c24 Qz1bff Qz1bd7 Qz1c2c Qz1418 Qz13e3 Qzfaa Qzfc5 Qz1bd3 Qzeeb Qz1c25 Qz4c5 Qz1c1d Qz95.
Import Qzf2c Qz1175.
Import Qz116b.
Import Qz4a0.
Import Qz16b7.

Import Qz18e2 Qz176e.
Import Qz1e6c.
Import Qz1efb Qz19cf.

Import Qz1901 Qz1e3f Qz18d5 Qz15af Qz18cb.
Import Qz2c9e Qz2c9d Qz1e40 Qzf12 Qz1e7c Qz1569 Qz18c3 Qz1457 Qz19cd Qz1a23.
Import Qz1dac Qz1e5f Qz186a.
Import Qzf20.
Import Qz592 Qza0f Qza0d.
Import Qzdb5 Qzdb0 Qze24 Qzd81 Qze2a Qze32 Qze29 Qzd8d Qzdbe Qz76f.
Import Qze69 Qze01 Qze00 Qzdff.
Import Qz2c9f Qze6a Qzf1f Qz769 Qz1ae9 Qz1c13 Qz18d2 Qz136.

Import Qz174d Qz155b Qz1559 Qz14d4 Qz1564 Qz1508 Qze78 Qzc42 Qzc45 Qzd7b Qz84b Qzd78 Qz848 Qzd79 Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz1bd Qza0.
Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.
Import Qz183a Qz1839 Qz150a Qza0c.
Import Qz1813 Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzafb Qz1578.
Import Qz9a9 Qz80b.
Import Qz1888 Qz188a Qz1889 Qz19f.
Import Qz1899 Qz1898 Qz1897 Qzd7a Qzf8b Qz145a Qz849 Qz89e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c Qz525 Qz81f.


Import Qz9a7 Qz822.
Import Qz1e78 Qz1ef6 Qz14ff Qz1ef8 Qzf0f.
Import Qz1ef9 Qz1ef7.
Import Qz1f01.
Import Qz1efa.
Import Qz1d86.
Import Qz1169 Qz1176.
Import Qza07.
Import Qz1e62 Qz2ca0 Qz1d8e Qz116a Qze0e.
Import Qz2ca1 Qz2ca2 Qz9a8.
Import Qz1177.
Import Qz7a5 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz18fb Qz969 Qz192f Qzefb Qz30a.
Import Qz1e7a.
Import Qz46a Qzd5.
Import Qzff7 Qz10ba Qzffe ProtectedGlobal Qz7b5.
Import Qz1e28 Qz1e27 Qze93 Qz87b Qzc7 Qz7f7.
Import Qz1e0c Qz1e2d Qz1dc2 Qz1dc1 Qz1cae Qz1029 Qz85c Qz1dc7.


Import Qzd24 Qzff5 Qz428 Qz7d6.
Import Qzff6 Qz10bd Qzfff Qz45d Qz34b.
Import Qzc93 Qz10dc Qz10be Qz10bf Qz1107.


Import Qz1f00 Qz18e1.
Import Qzcff Qzcfe Qz9d3 Qz9d1 Qz5d1 Qz9d4 Qzcac.
Import Qz8a5.
Import Qzd2d Qz1f02 Qzd01.
Import Qz1f03.
Import Qz79e Qz7a0.
Import Qz5ef.
Import Qz648 Qz647 Qz422 Qz424 Qz11 Qz49e Qz49f.


Import Qz876 Qz4b2 Qzd29 Qz79a Qz96.
Import Qz852 Qz312 Qz79d Qz867 Qz4a1.

Import Qz34e Qz342 Qz310 Qz348 Qz5ec Qzb0 Qzb Qz9b0 Qz7b0.
Import Qz1dad Qz10d1 Qzd28 Qzd25 Qz377 Qz7f8 Qz10d0 Qz10c0 Qz1db Qzffb.
Import Qz98c Qzff4 Qz2e3.


Import Qz1e2e.
Import Qz468 Qz872 Qz788 Qz259 Qz3ba Qz463 Qz469 Qz46c.
Import Qz873 Qz869 Qz870 Qz9f5.
Import Qz1dbd Qz18fd.
Import Qz1dbe Qz862.
Import Qzd23 Qz349 Qz5d6 Qz5d4.

Import Qz7d2 Qz7b4 Qz7cd.
Import Qz78f Qza2 Qz505 Qz255 Qz785 Qz489 Qza1 Qz256 Qz795.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz84e.
Import Qz857 Qz79c.
Import Qz12c Qz5d5 Qz84f Qz2c4 Qzd21 Qzb12 Qz9f7 Qz9af Qzaff Qz858 Qz7a4 Qz850 Qz350.
Import Qz9d8 Qz9cd.
Import Qzeba Qz1314 Qz130e Qzc46 Qz9c3 Qzc8c Qz30c Qz432 Qz9f9 Qzd Qz459 Qz2ef Qz45e Qz8a6 Qzc76 Qzebc.
Import Qz863.
Import Qz7ad Qzb2e Qz1d1 Qzd2a Qz248.
Import Qz18e7.
Import Qz98a Qz9cc Qz257 Qz990 Qz85d Qz45f Qz26 Qz3c6 Qz1e Qz864 Qz9f8 Qz7ca Qz13ce Qz1dd Qz7d9 Qz30f Qz1d0 Qz1e3 Qzf Qz1a0 Qz483 Qz15 Qz1e2 Qzd22 Qzd2c Qz13cf Qz9b Qzd2e.
Import Qz1e2f Qz13d0 Qz991 Qz998 Qz993 Qzaf.
Import Qz1e30.

Import Qz136.
Import Qz2ca3 Qz993.
Import Qz1e31 Qz1f04.
Import Qz18fe Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz96 Qz819 Qz1bd.
Import Qz18df Qz18dc Qz7f2 Qz310 Qz850.
Import Qz202 Qz375 Qz983 Qz1ba.

Import Qz2ca1 Qz1904 Qz988 Qz987.
Import Qz18ea Qz9cc Qz785 Qz489 Qz505 Qza2 Qza0 Qz487 Qz483 Qz78f Qz1e Qz15 Qz1dd Qz2ef Qzdfe Qz1a0 Qz18bb Qzf20 Qz13fc Qzb Qzf Qzd Qzb0 Qz18fd Qz18fb Qz969 Qz18e1 Qz95a Qz258 ProtectedGlobal Qz49f Qz12dc.
Import Qz2ca5 Qz2ca4.
Import Qz2ca6 Qz18eb.
Import Qz18d7.
Import Qz1e83.
Import Qzefd Qz9b Qz327 Qzc4 Qz459 Qz98 Qz99 Qz25d Qz248 Qz98b Qz954.
Import Qz1d0 Qz1e3 Qz30f Qz957 Qz257 Qz12c Qz8e Qz256 Qz1e2 Qz2e9 Qz255.
Import Qz2ca7 Qz2ca8 Qz1e01 Qz1c2d Qzfc9.
Import Qza1 Qz8a Qz22 Qz2fc Qz186a Qza14 Qz1265.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qz2ca9 Qz2cac Qz49f Qz1efb Qz1db5 Qz2ca7 Qz1e2 Qz1265.


Import Qz988 Qz987 Qz5c6 Qz5be Qz5bd Qz55b Qz5c0 Qz1c0 Qz5c2 Qz5b4 Qz248 Qz87b Qz795 Qz202 Qza1 Qz255 Qz483.
Import Qz2cad Qz2ca1 Qzf8b Qz989 Qz1ae9 Qz2c9f.
Import Qz85c Qz12ca Qz192f Qze9a.
Import Qz1029.
Import Qz18ce Qz1773 Qz18cb.
Import Qz2c94 Qz1efa Qz176f.
Import Qz1de4 Qz1e01.
Import Qz2c93 Qz1e00.
Import Qz34e.
Import Qz2cae Qz1de5 Qz1de2 Qz18d7 Qza14.

Import Qz251b.
Import Qz1a86 Qz4a9 Qz477 Qz13db Qze0d Qz209.
Import Qz2da Qz4a6 Qz256 ProtectedGlobal Qz258 Qzc4.
Import Qz1a84 Qz822 Qzf11 Qz1163 Qz13b Qzd5 Qzf60 Qz1bd Qz9d.
Import Qz11 Qz424 Qz422 Qz648 Qz428 Qz647 Qz426 Qz3c6 Qz17c2 Qza12 Qza0c Qzdff Qze32 Qze6a Qz769.
Import Qz101.
Import Qz13fc.
Import Qz251c Qz1ea8 Qz186a.
Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qz1e Qz136 Qzf63 Qz1ea0 Qz1ea1 Qz953 Qzb1 Qzc7 Qz754 Qz7f8.
Import Qz1a88.
Import Qz1ea2 Qz1ea4 Qz1ea5 Qzdfe Qza0 Qz12c Qz314 Qzb Qz2ef Qz9b Qz1a0 Qz96 Qz1ea3.
Import Parameters.

Import Qzdfc Qzdfd.
Import Qz2caf Qz1ea6.
Import Qz7d9.
Import Qz2ca6 Qz2ca5.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qz18c4 Qz81c.
Import Qz190a Qz7f8 Qz190b Qzd85 Qzdfe.
Import Qz1e92.
Import Qz1939 Qz1659.
Import Qz1a7c Qz2c9d.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz176a Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz176f.
Import Qz18cd Qz18cc Qzd8d.
Import Qz18e3 Qz1e3e Qz18c3 Qzf12.
Import Qz2c9f Qz2cb0 Qz1e3f Qzf8b.
Import Qz2ca1.
Import Qz2ca0.
Import Qzd98.
Import Qz2cb1 Qz2cad.
Import Qz1e Qz1bd Qz19f Qz829 Qz1dd Qz163 Qzd Qzf Qz827 Qz197 Qzb Qz12c.
Import Qz1d0 Qz15 Qz1e3 Qz5f2 Qz5cd Qz489 Qza0 Qz8e Qzc7.
Import Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz351.
Import Qz820 Qzd6c Qz96 Qz9d.
Import Qz95 Qzdeb.
Import Qzdec Qz8a.
Import Qzc41 Qz19d Qz13b Qzdf1 Qz1a0 Qzfe Qz1b8 Qzded.

Import Qzdee Qzdf2 Qz1d6.
Import Qzdf3 Qz9c9.
Import Qz190f Qz18d2.
Import Qz1a7b Qze6a Qze32 Qz1605.
Import Qzdf4 Qz1e91.
Import Qz2cb2 Qz1e8d.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256.
Import Qz1904.
Import Qz785.
Import Qz78f.
Import Qz2ca4 Qz18eb Qz18d7 Qza14.
Import list rich_list.
Import Qz1264 Qz1257 Qz1d6 Qz98b Qz7a0 Qz502.
Import Qz2ca5 Qz2ca6 Qz2ca4.
Import Qz2ca8.

Import Qz1265.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1ca2 Qz1e8a Qz1e8e Qz795 Qz87b.
Import Qz1ea7 Qz1ea1 Qz1ea8.
Import Qz30f.
Import Qz79b.
Import Qz85c Qz859 Qz858 Qz3f8.
Import Qz1c95 Qz16c3.
Import Qz248 Qz45e Qz15.
Import Qz459 Qz45d Qz428 Qz45f Qza Qz5ef Qz45c.
Import Qz469 Qz7cd Qz7ca Qzaf Qz7ad Qz5d5 Qz464.
Import Qz1eaa Qz1ca0 Qz1ea9.
Import Qz2c1 Qzd Qzb Qz96 Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qz1e2 Qzc7 Qz255 Qz9b.
Import Qzf.
Import Qz1194.
Import Qz258 Qz2e9 Qz8e.
Import Qz2cb5 Qzdfe.
Import Qz1e8f Qz2cb4.

Import Qz2cb6 Qz2cb7 Qz2cb3 Qz1de4 Qz2cae Qz1038.
Import Qz2c93 Qz1e00 Qz125c.
Import Qz2cb8 Qz2cb9 Qz2caa Qz2cab Qz2cac.
Import FunctionalExtensionality PropExtensionality.
Import Qz2caa.

Import Qz2001 Qz86a Qz3ba Qz17e3 Qz18d5.
Import Qz377 Qz2e4 Qz5dd Qz9ea Qz9d6 Qz7ca Qzaf Qz25e Qz9eb Qz9f4 Qz34c Qz373 Qz4ae Qz2d0 Qz34d Qz86f Qz2c4 Qz1d6 Qz34f Qz375.
Import Qz136 Qz2d2.
Import Qzff9 Qzd1b.
Import Qzeba Qz8a6.
Import Qz2002 Qz9f5 Qzd2d.
Import Qzcfc Qzcf9 Qzcf0 Qzce7.
Import Qzcfa Qzcfb.
Import Qza0b Qzd04.
Import Qzd39.
Import Qzd6a Qzd70.
Import Qzc4.
Import Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz1d5 Qzb1.
Import Qza2d Qza2e Qza31 Qz8a Qz22.
Import Qzd61 Qzb39 Qz2c1 Qzd16 Qza08 Qzd0b.
Import Qzd62 Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qzd09 Qz2ef Qzd68.
Import Qz350 Qz9cc Qza03 Qzcf4.
Import Qzafd Qz9d8 Qzd03.
Import Qz9cb Qz9e8.
Import Qzd07 Qza07.
Import Qzd71 Qzd69 Qzd08 Qzd78 Qzd79 Qzd80.
Import Qz2cba Qz1e5f.

Import Qz1e80 Qz1dcb Qzd02 Qz9f7 Qz9fa Qz30f Qz5d6 Qz5d4 Qz1bc1 Qz1bc2 Qz45f Qz26.
Import Qz84d Qza01.
Import Qz2be Qzd Qz257 Qz342 Qz9af Qzd6c Qz9b0 Qz1e Qz1dd Qz1d0 Qz9c8 Qz432 Qz7ad Qzd6d Qz34e Qz1e3 Qzf Qz15 Qzd6b Qz84f Qz7d2 Qz9c9 Qz1e2 Qzc7 Qz9b.
Import Qz1e83 Qz190f Qz18bb Qz1ea7 Qz1e8e Qzd7d Qz190a Qz19cd Qz19cf Qz176e Qz1a7b Qz81c Qzd81 Qz3c6.
Import Qz1e81 Qz1518 Qzd6e Qz1f02.

Import Qz2007.
Import Qz2c8f.

Import Qz2c92.
Import Qz188a Qzd85 Qz19f Qzd7f Qz89e Qz848 Qz849 Qzd7b Qz1bd Qza12 Qzc42 Qzdfe Qz1a0 Qz96 Qz84b Qz12c Qzb Qza0.
Import Qz2c97 Qz101c Qzddd Qz2c8b.
Import Qz2c99 Qz2c98.
Import Qz2cbb Qz18c4.

Import Qz2cc0 Qz2d00 Qz2cc9 Qz2cbe Qz2cbf.
Open Scope N_scope.


(* Ready rows survive a step with the same memory, globals, domain and byte order. *)
Lemma tx_rows_ready_same {F}(s t:state 64 F)tx:
tx_rows_ready s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->tx_rows_ready t tx.
Proof.
intros(h & H & Rd0)Me Ge Dm Bm.
exists h;split;[unfold heap_ptr_at;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r & Sl & Ry).
exists r;split;[unfold gas_cell;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.

(* SetDelegationSite13 with the ready transaction rows carried in J; the Links residual is gone. *)
End Qz2d01.

Module Qz2d02.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz86f Qz1f78 Qz18dd Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qzdde Qz12c Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb.
Import Qz17e9 Qz45f Qz4b1 Qz96 Qz351 Qz1db Qzd9b Qzde0 Qz4b2 Qzd9c Qzde4 Qz353 Qzaf Qz4b6 Qz350.
Import Qz1e3 Qz348 Qz30c Qz9d6 Qz5e2 Qz2005 Qz1869 Qzd8c Qz186a.
Import Qzd7d Qz13fc Qz1e3a Qz18bf Qz101c Qz156e Qz1773 Qz18cb Qzf20 Qzd80 Qz1839 Qzd77 Qzdfe Qze0d Qz209 Qz848 Qz30f.
Import Qz2c8b.
Import Qz18ce Qz1daa.
Import panSem.
Import Qz188a Qzd85 Qz19f Qzd7f Qz89e Qz848 Qz849 Qzd7b Qz1bd Qza12 Qzc42 Qzdfe Qz1a0 Qz96 Qz84b Qz12c Qzb Qza0.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Import asm.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qz4b2 Qz137 Qz311.
Import Qzd9c.
Import Qzde4 Qz957 Qz257 Qz101b Qz1008.
Import Qz1019 Qzefa Qz2d0 Qz2ef.
Import Qz18c4 Qz101c Qzddd.
Import Qz2cbb Qz2cbe Qz2cbf Qzc42.
Import Qze6a Qze32 Qz1607 Qza0f Qza12 Qzdfe Qzc45 Qz12c Qz186a Qze2a.
Import Qz1ffd Qz9f5 Qz3ba Qz30c Qzd9f Qz37d Qz85b.

Import Qz2000.
Import Qz1e3 Qz2003 Qz2008 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f Qz4f8 Qz36b Qzec0 Qz209 Qze0d Qz18ce Qz18cb Qz1e5f Qz1dc7 Qz85c Qz1029 Qz30f Qz1f78.
Import Qz45f Qz5e2 Qz350 Qz2002 Qz5dd Qz1fff Qz4b6 Qz353 Qz1db Qz351 Qz9eb.
Import Qz769 Qz1e34 Qzea0 Qze9e Qz136.
Import Qzf66 Qz18d2 Qzd81 Qzf1f Qz2c8b Qz1773 Qz191.
Import Qz1ae9.
Import Qzdde Qzf57 Qzd77.
Import Qz2c97 Qz2007.
Import Qz2cc0 Qz2c8f Qz2c98 Qzd6c.
Open Scope N_scope.


(* One shared package per reached invoke_message site: catalog, bs bound, journal bound (same arr) and warm links. *)
Definition invocation_warming_package {F}(start:state 64 F)lower:=forall sc,
reached Qz15.entry_call start invoke_message sc ->lower<=clock sc ->
(exists bo arr pl rows n bs c protected,warmed_catalog_range start sc bo arr pl rows n bs c protected /\w2n bs<=w2n arr+128 /\
forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n arr+128) /\
(forall msg,has_word sc(strlit "m")msg ->warm_link_at sc msg 152 /\warm_link_at sc msg 160).
Lemma package_catalogs {F}(start:state 64 F)lower:invocation_warming_package start lower ->invocation_warming_catalogs_floors start lower.
Proof.
intros Pk sc R T;destruct(proj1(Pk sc R T))as(bo & arr & pl & rows & n & bs & c & pr & Cat & BsA & _).
exists bo,arr,pl,rows,n,bs,c,pr;exact(conj Cat BsA).
Qed.
Lemma package_links {F}(start:state 64 F)lower:invocation_warming_package start lower ->invocation_warming_links start lower.
Proof. intros Pk sc msg R T M;exact(proj2(Pk sc R T)msg M). Qed.

(* authorization_scan_at_floors3 with the journal end bound for the same arr. *)
Definition authorization_scan_at_floors4 {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor (packet stop fence first:word 64) owns,
registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
index_message_separation s msg /\88<=w2n bs /\w2n msg+176<=w2n packet /\
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\
owns packet(w2n stop-w2n packet) /\w2n bs<=w2n arr+128 /\w2n arr+128<=floor /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\storage_before s tx fence /\tx_rows_ready s tx /\w2n log+journal_bytes<=w2n arr+128.



Theorem invocation_scan_at_open_floors4 {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start invoke_message sc ->lower<=clock sc ->has_word sc(strlit "m")msg ->
warmed_catalog_range start sc bo arr pl rows n bs c protected ->
reached invoke_message sc route_body e ->memory_globals e=memory_globals sc ->
follows_route to_ordinary route_body e(plain_route(strlit "process_message"))w ->memory_globals o=memory_globals w ->
reached Qz15.entry_call start root_open o ->w2n bs<=w2n arr+128 ->
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n arr+128) ->authorization_scan_at_floors4 o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro BsA JB.
destruct Cat as(tx & log & buf & dir & floor & fence & anchor & _ & _ & _ & Jsc & _ & _ & ArrF & _ & Prior & Seed & Install &
mv & first & Named & Warm & _).
unfold has_word in Named,Mc;rewrite Mc in Named;injection Named as <-.
destruct(Install msg first Warm)as(Tables & Cold & StB);pose proof Tables as(top & old & fresh & warm & H & A & Cap & Bs & Tx & Fence & Msg & Top & _).
assert(Reg:allocated_region sc msg).
{ apply(local_transaction_region_at_call start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply (paired_earlier_constructors start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(region_globals sc e msg (f_equal snd G0) Reg)as(hp & fp & sp & Ptr & Ord & Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold heap_ptr_at in H;rewrite Ge,H in He;injection He as <-.
assert(C:code e=guest_table)by exact(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(out_path++[seq_first;conditional_no])route_body e(plain_route(strlit "process_message"))w)in Route.
destruct(follows_app _ _ _ _ _ _ Route)as(r & mid & Pre & Tail).
destruct(output_prefix_slot e mid r C Pre)as(_ & ->).
pose proof(route_tail_state _ _ _ Tail)as ->.
destruct(output_prefix_heap e mid route_site top fp sp C Ptr Ord Pre)as(New & OrdNew & Grow & Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=heap_next top(n2w 96))in *.
assert(Keys:forall k,In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(prefix_keeps_key k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid route_site top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold heap_ptr_at;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(reached_domain _ _ _ _ Ro),(reached_domain _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
pose proof(wrapper_prefix_registered sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg
_ (path_mapped _ _ _ _ M Rc) Tables Prior Frame Grow Keys)as(Runtime & _).
assert(Own: add_interval (with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame (fun k I=>Keys k(or_intror(or_intror I))) Runtime Own)as(Scan & Index & _).
pose proof Runtime as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
assert(Jo:FLOOKUP(globals o)(strlit "journal")=Some(ValWord log)).
{ rewrite Go,(prefix_keeps_key _ journal_alloc_key e mid route_site top fp sp C Ptr Ord Pre),Ge;exact Jsc. }
assert(So:storage_before o tx fence).
{ apply(carried_storage_before sc o tx fence StB).
- rewrite(reached_domain _ _ _ _ Ro),(reached_domain _ _ _ _ Rc);reflexivity.
- apply Keys;cbn;auto.
- intros a Lo Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
assert(Rsc:tx_rows_ready sc tx)by exact(tx_rows_of_cold sc bs tx fence top Cold H ltac:(lia)).
assert(Ro2:tx_rows_ready o tx).
{ apply(tx_rows_ready_low sc o tx top stop Rsc H).
- unfold heap_ptr_at;rewrite Go;exact(proj1 New).
- pose proof(proj1(proj2 OrdNew));lia.
- rewrite(reached_domain _ _ _ _ Ro),(reached_domain _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- lia.
- intros a Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first; eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|split;[exact Own|split;[exact BsA|exact(conj ArrF(conj Jo(conj So(conj Ro2(JB log Jsc)))))]]]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.

Theorem opening_keeps_scan_floors4 input ctxt s0 k o ls rt t child lower msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start root_open o ->
Qz1d0.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->has_word o(strlit "msg")msg ->authorization_scan_at_floors4 o msg ->
authorization_scan_at_floors4 (set_var(strlit "child")(ValWord child)(set_locals(locals o)t)) msg.
Proof.
intros D start U P Ro Enter Run Time Name (bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & fence & first & owns & Scan & Sep & Low & Room & Regions & Packet & BsA & ArrF & Jo & So & Ro2 & JBo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ro)as Mo.
pose proof(proj1 Scan)as(h & os & fs & warm & Ptr & A & Cap & BsTx0 & TxF0 & FM0 & Msg & Bound & _).
assert(Fit:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
destruct(opened_root_heap_words input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Name Fit)as(_ & Keep).
pose proof(run_keeps_key _ _ opening_heap_table (frame_open_body,set_locals ls(dec_clock o))(proj1 Mo) opening_heap_check _ t Run)as Heap.
assert(Ht:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Heap;exact Ptr).
assert(Names:authorization_catalog_names o t).
{ intros key I;pose proof(proj1(forallb_forall _ _)opening_catalog_names key I)as Q;apply andb_true_iff in Q as[C B].
exact(run_keeps_key key _ C (frame_open_body,set_locals ls(dec_clock o))(proj1 Mo) B _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
set(prep:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)).
destruct(registered_scan_handler_field o prep bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns h h
Mo Scan Sep ltac:(apply Regions;right;auto) Ptr Ht A ltac:(lia) Names Dom Byte
ltac:(intros a Old _;apply Keep;change(w2n h<=scratchStart)in Cap;lia))as(S & I).
pose proof(run_keeps_key _ _ opening_journal_table(frame_open_body,set_locals ls(dec_clock o))(proj1 Mo)opening_journal_check _ t Run)as Jt.
assert(Jp:FLOOKUP(globals prep)(strlit "journal")=Some(ValWord log))by(change(FLOOKUP(globals t)(strlit "journal")=Some(ValWord log));rewrite Jt;exact Jo).
assert(Sp:storage_before prep tx fence).
{ apply(carried_storage_before o prep tx fence So).
- exact Dom.
- change(FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals o)(strlit "ts"));apply Names;cbn;auto.
- intros a Lo Hi;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
assert(Rp:tx_rows_ready prep tx).
{ apply(tx_rows_ready_low o prep tx h h Ro2 Ptr Ht(N.le_refl _)Dom Byte);[lia|].
intros a Ha;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,fence,first,owns.
exact(conj S(conj I(conj Low(conj Room(conj Regions(conj Packet(conj BsA(conj ArrF(conj Jp(conj Sp(conj Rp JBo))))))))))).
Qed.
End Qz2d02.

Module Qz2d03.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz86f Qz18dd Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb.
Import Qz17e9 Qz4b1 Qz96 Qzd9b Qzde0 Qz4b2 Qzd9c Qzde4 Qzaf.
Import Qz348 Qz9d6 Qz2005 Qz1869 Qzd8c.
Import Qzd7d Qz13fc Qz1e3a Qz18bf Qz101c Qz156e Qzf20 Qzd80 Qz1839 Qz848.
Import Qz1daa.
Import Qze6a Qze32 Qz1607 Qza0f Qza12 Qzdfe Qzc45 Qz186a Qze2a.
Import Qz1ffd Qz9f5 Qz3ba Qz30c Qzd9f Qz37d Qz85b.

Import Qz2000.
Import Qz1e3 Qz2003 Qz2008 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f Qz4f8 Qz36b Qzec0 Qz209 Qze0d Qz18ce Qz18cb Qz1e5f Qz1dc7 Qz85c Qz1029 Qz30f Qz1f78.
Import Qz45f Qz5e2 Qz350 Qz2002 Qz5dd Qz1fff Qz4b6 Qz353 Qz1db Qz351 Qz9eb.
Import Qz769 Qz1e34 Qzea0 Qze9e Qz136.
Import Qzf66 Qz18d2 Qzd81 Qzf1f Qz1773 Qz191.
Import Qz1ae9.
Import Qzdde Qzf57 Qzd77.
Import Qz2c8b.
Import Qz2007.
Import Qz2c8f Qz2c98 Qz2c97.
Import Qz12c.
Import ffi.
Import Qzede Qz95c Qz2df Qz377 Qz45f Qz33e Qz2c4 Qz207 Qz206.
Import Qz13d3 Qz111c Qz70 Qzf58 Qz6de.
Import Qz13e8 Qz1230 Qz197c Qz1b33 Qz122f Qzf0e Qz7cd Qzaf Qz13c8 Qz869 Qz13d6 Qz5dd Qz3bb Qz340 Qzef0 Qz36b Qzec0 Qz34e Qz9d.
Import Qz1b34 Qz6f Qzeb Qzda1 Qzee5 Qz378 Qza1 Qzda3 Qzc7 Qz4af.
Import Qz786 Qz785 Qz487 Qz505 Qza2 Qz30c Qz489 Qz1930.
Import Qz1f77.
Import Qzb.
Import Qz1c64 Qz2d4 Qzf02 Qz9c Qz96 Qz483 Qz2d0 Qzd9f Qz1029 Qz95b Qz1e3 Qz97d Qz955 Qz18e.
Import Qz1c65 Qz1b97 Qz16d1 Qz78f Qz257 Qz37d Qz255 Qz125c.
Import Qz1b3b Qz341 Qz1e2 Qz1c63 Qz1ee3.
Import Qz362.
Import Qzf68.
Import Qz12c Qzd Qz2e6 Qz136 Qzc4 Qz1ba0 Qz7ca Qz375 Qz1c62 Qz1ee8 Qz1dd Qz1d0 Qza0 Qz312 Qz37b Qzf Qz15 Qz13c7 Qz95e Qz787 Qz1ee9.
Import Qz1eea Qz1b40 Qz1b3f Qz782 Qz791 Qz3ba Qz4f8 Qz13c3 Qz13c4 Qz876 Qz1b41 Qze6e Qz79a Qz1e Qz26 Qz2ef Qz30f Qz13cc.
Import Qzda0 Qzee1 Qz1cb9.
Import Qz1b4a Qz788.
Import Base.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.
Import Qz1abb Qz1ee2 Qz12c Qz136 Qz36b Qzd9f Qz375 Qz1ee3 Qz1b4a Qz202 Qz12dc Qz788 Qz1ee4 Qz9cc Qza1.
Import Parameters.
Import extra.
Import Qz12ca Qz118d Qze0d.
Import Qz1ee8 Qz1b41 Qz13cc.
Import Qz1ca6 Qz1eeb Qz861 Qz860 Qz85f Qz12dc Qz255 Qz85c Qz85b Qz85e Qz85a Qzb4 Qz45f.

Import Qz1eec.
Import Qz2008 Qz95e Qz95d.
Import Qz95a Qz1c61 Qz1b4d Qz1b49 Qz16db Qz2e6 Qz787 Qz16ca Qz959 Qzfe8 Qz957 Qz248 Qz13c7 Qz1b4c Qz7ca Qz87a Qz312 Qz37b Qz788 Qz782.
Import Qza0 Qz95b.
Import Qz13c3 Qz1029.
Import Qz1b83 Qz1c63 Qz1c5e Qz786 Qz13c4 Qz96 Qz1b4a Qzd9f Qz1e.
Import Qz1b3b Qz362 Qz2d0 Qz953 Qz9c Qza14 Qz6f.
Import Qz785 Qz489 Qza1 Qz375 Qz4bc Qz15 Qz1d0 Qz1dd Qzf Qzd Qz30f Qz1e3 Qz483 Qz487 Qz78f Qz1b97 Qz1ba0 Qz136 Qz257 Qz37d.
Import Qzc4 Qzee1 Qz12c Qz1cb8.
Import Qz200a Qz2011.
Import Qz16d1.
Import list.
Import Qz1b85 Qz78f Qz13ba Qz13c0 Qz16c5 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz16db Qz16ca Qz16af Qz1257 Qz125c Qzfe8 SiteEm.
Import Qz1b97 Qz200a Qz200b Qz200c Qz200d Qz200e Qz200f.
Import Qz1ba0.
Import Qz1c62 Qz1c64 Qz2012 Qz2010 Qz1b4a Qz1eec Qz13c7 Qz13c4.
Import Qz1b34.
Import Qz37c Qz1b83 Qz11ad Qzede Qz11bf.

Import Qz9f5 Qz9f6 Qz312 Qz9e8 Qz964 Qz2c1 Qzc7.

Import Qz482 Qz47f Qz8a Qzf16.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf54 Qzf40 Qzd81.
Import Qzf57.
Import Qz11c0 Qz11be Qzef1.
Import Qz11c1 Qz11c3.
Import Qz11c5.
Import Qz11c6.

Import Qz1b3d Qz95b Qz111c.
Import Qz1c81 Qz1c82.
Import Qz1c85.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qzd9f Qzda2 Qz2c4 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf.
Import Qz13ff Qz1400.
Import Qz981 Qz983 Qz1b7e Qz476 Qz6de Qz207 Qz782 Qz1b7f Qz13cc Qz1239 Qz7cd Qz36a Qz275 Qz6f7 Qz6e7 Qz6df Qz777 Qz774 Qz369 Qz202 Qz35c Qz2dc Qz87e Qz87a Qz6e8.
Import Qz1c74 Qz357 Qz4c6 Qz1b7d Qz363.
Import Qz1c75 Qz1c76 Qz1c01 Qz377 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e.
Import Qz1c72 Qz1bf2 Qz1414 Qz1418.
Import Qz1c80 Qz1c0f Qzfc5.
Import Qzf59 Qz30c.
Import Qz1fe8 Qz1923 Qz2013 Qz1ff0 Qz1c84.
Import Qz191c.
Import Qz2014.
Import Qz2015 Qz1ffb Qz1ffc Qz1f62 Qz2016.
Import Qz1b41 Qz7ca Qz1b3c Qz1c83 Qz1c73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fe7 Qz1fe0 Qz13d4 Qz13d3 Qz87a Qz111c Qz777 Qz1eec Qz1ee8 Qz1eeb Qz1ff1 Qz1ff2 Qz782 Qz1ff3 Qz783 Qz13e8 Qz1b7f Qz1fef Qz139 Qz11c Qz11d Qz0 Qz1308 Qz130b Qz12f2 Qzcf0 Qz87e.
Import Qz2017.
Import Qz2008 Qz2018 Qz2007.

Import Qz1ca6 Qz9f5 Qz1b40 Qz1b3d Qz861 Qz12dc Qz1b41 Qz15 Qz1e Qzd Qzf Qz1d0 Qz96 Qz45f Qz26 Qzb Qz12c Qz1e3 Qza0 Qz375 Qz791 Qz79a Qz85a Qz85e Qz85d Qz85c Qz858 Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz30f Qz7a4 Qz789 Qz1b3c Qz1c84 Qz13cc Qz1c85 Qz7ca Qz3ba Qz255 Qz1dd Qz85b Qz85f Qz860 Qz257 Qz37d Qz1c83 Qz1c73.
Import Qzd9f Qza1 Qz1fe9 Qz1923 Qz1925 Qzc4 Qz206 Qz203 Qz275 Qz200 Qz274 Qz1418 Qz13e7 Qz13e3 Qz2c4 Qz6f Qzeb Qz136 Qz2e6 Qzaf Qzfa.
Import Qz1feb Qz1fea Qz1f62.

Import Relations.
Import Qzfce Qz1c1a Qzf58 Qz1fea Qz7ca Qz87a Qz30c Qz13d6 Qzf59 Qz207 Qz206 Qzb Qzd9f Qz96 Qz769 Qz2dc Qz275 Qz352 Qz1e3 Qz2ef Qz1ff0 Qz12c Qz70 Qz2df Qz377 Qz1feb Qz368 Qz2e5 Qz2c4.
Import Qz2015.
Import Qz1b7d Qz1b7e Qz782 Qz111c Qz13d4 Qz980 Qz981 Qz36a.
Import panSem.
Import Qz760 Qz769 Qz981 Qz980 Qz13b8 Qzaf Qz869 Qz788 Qzef0 Qz122f Qz136 Qz96 Qz12c Qz352 Qz9c Qza0.
Import Qz13e4 Qzf0e.
Import lemmas.
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.
Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Import Qz12a.

Import Qz12b.
Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.


Import Qz18f Qz37d.
Import Qz472 Qz477 Qz313 Qz255 Qz1de.
Import Qz33d.

Import Qz497 Qz121d Qzef0 Qz120c Qz11e9 Qzd9f Qze74.
Import Qz121e Qz1219 Qzf0d Qz1218 Qz121f Qzf4f Qz47c Qz2dc Qz206 Qz274.
Import Qz2d9 Qz47d Qzeeb Qz171 Qze14 Qzeec Qz487 Qz8a Qz197 Qz120e Qz488.
Import Qz1207.
Import Qz973 Qz4a2 Qz4a4 Qz49c Qz1221 Qz314.
Import Qz4a6 Qz256 Qz2d7 Qz1222.
Import Qz1ae2 Qz122c Qz1ade Qz1adf Qz1227 Qz1223 Qz1ae1 Qz1ae0 Qz1720 Qz499 Qz49e.
Import Qz11ad Qz1ae4.
Import Qz1ae7 Qz1aeb Qz1aec Qzee9 Qz171d.

Import Qz49a.
Import Qz11be Qz7ca.
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qza8 Qz278.
Import Qz982 Qz27b Qz2e3 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qzfb4.
Import Qz1b7e Qzfc5.
Import Qz1f71 Qz1c84 Qzf58.
Import Qz1418.
Import Qz1b7f Qz1b7d Qz13e2.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Import Qz305.
Import Qz8e.
Import Qz306.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz206 Qz37a.
Import Qz479 Qz2ef.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz0 Qz15 Qzaf Qz233 Qz246 Qz268 Qz26c Qz26a.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import Qz207 Qz206 Qz2d3 Qz2d6 Qz12c Qzfc Qz70 Qzbf.
Import Qz2db.
Import Qz2dc Qz352.
Import Qz2e4 Qz35b Qz368 Qz364.
Import Qz36a Qz119 Qz145 Qz18d Qz104.
Import Qz781 Qz479 Qz379.
Import Qz782 Qz13e7.
Import Qz1c83.
Import Qz1f72.
Import Qz30f Qz1dd Qz30a Qz468 Qz466 Qz871 Qz795 Qz3ba Qz259 ProtectedGlobal Qz30d Qz788 Qz46c Qz46f Qz37c Qz248.
Import Qz256 Qz1e3 Qz30c Qz872 Qz463 Qz469 Qz957 Qzefd.
Import Qz9b Qzb0 Qzf Qzb.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Qz128 Qz137 Qz3de.
Import alist.
Import panProps.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qzf2 Qz76 Qz3d6 Qz32d.

Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz45c Qz45a.
Import Qz307 Qz308.

Import Qz336 Qz317 Qz313 Qz25e.
Import Qz46b Qz46f Qz464.
Import Qz207.
Import Qz7cc Qz7aa.
Import Qz773 Qz747 Qz470.



Import Qz129 Qz13a Qza8 Qz1d9.
Import Qz1da Qz162.
Import MessageFields Qz9a.
Import Qz25b Qz1c6.
Import Qz25c.


Import Qz25f.


Import Qz10f9.
Import Qz1149.
Import Qz10fa.
Import Qz3ba.
Import Qz1159 Qz33f.
Import Qzd4 Qz8a Qz9c Qz9d.
Import Qz1e5 Qz1e9 Qz1fe Qz1e7.
Import Qz1ae Qz1c4 Qzec.
Import Qzfc3 Qz1237.
Import Qz201.
Import Qz202.
Import Qz203 Qz205.
Import Qz479.



Import Qz1f72 Qz2019 Qz47f.
Import Qz11c1.
Import Qz1b7f Qz1bf1.
Import Qz1c70 Qz1c04 Qz1bfd Qz1c00 Qz1c02.
Import Qz1c17 Qz1c0f Qzfc5.
Import Qz1c1d.
Import Qz1c1a Qzfc2.
Import Qz1401 Qz140f Qz4a1 Qz49e Qz1416.
Import Qz201a Qz1bf2 Qz1c72 Qz1c84 Qz1c83.

Import Qz201b Qz482 Qz1c01.
Import Qz1910 Qz1911.
Import Qz1412 Qz1914.
Import Qzef1 Qz1410 Qz1915 Qz1918 Qz1919.

Import Qz1928 Qz1ba7 Qz17aa.
Import Qz1c05 Qz1ba8 Qz1b30 Qz13e7 Qz1b20 Qz1b1f Qz13b8 Qz1b27 Qz13eb Qz13e3 Qz1b21.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qzf18 Qz506.
Import Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c.
Import Qz1c06 Qzf1d Qzf40 Qz1418.
Import Qz1c82 Qz1c73 Qz7cd Qz13d6.
Import Qz201d Qz201e Qz1414.
Import BBJump Qz2020 Qz1417.
Import BBSwap Qz2022.
Import Qz2023 Qz2024 Qz1fea Qz1925.
Import Qz2025 Qz2026.
Import Qz2027 BBPc.
Import Qz2028 Qz2029 Qz1bd9.
Import Qz202a Qz202b Qz202c Qz202d Qz1cb1 Qz1429 Qz1c85 Qz1c22 Qz1c2b.
Import BBCopy Qz2084.
Import Qz12f2 Qz7f8 Qz13c1.

Import Qze15 Qz17cf Qz785.
Import Qz1974.
Import Qz174a Qz17ce Qz17d1 Qz17d2 Qz1936 Qz13fd Qz281.
Import Qz1973 Qz1983 Qz1982 Qz1793 Qz191 Qzd93 Qzdd1 Qz1976 Qz1984 Qz1985.
Import Qz1c41 Qz125c.
Import Qz1c44 Qz1c42 Qz1c43 Qz16f3.



Import Qz47e Qz47d Qzf54 Qzf4f Qz47c Qz280 Qz22 Qz474 Qz47b Qz2de Qzf55.
Import Qz178c Qzf56.
Import Qz311 Qz33d Qz480 Qz143.
Import Qz18bb Qz18c0 Qzf20.
Import Qz1980 Qz203b Qz1972 Qz12dc Qz1929 Qz1971 Qz196f Qz196e Qz197c.
Import Qz197b Qz1b51 Qz2045 Qz2046 Qz1977 Qz1720 Qz95a.
Import Qz1b52 Qz1b56.
Import Qz1975 Qz13e2 Qz17d0 Qz1248.
Import Qz16c9 Qz13e1.

Import Qz2048 Qz1ebb Qz2047 Qz1970 Qz337 Qz1c45.


Import Qz1eb9 Qz1ebc Qz1c9c Qz1c9b Qz18f Qz477 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12a Qzf0e Qz314 Qz2c0 Qz11ad.
Import Qz101 Qza2 Qzed.
Import Qz1eba Qz2038 Qz1c6b.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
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
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qzdeb Qz169d.

Import Qz428 Qz429.
Import Qz170b.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qzf1f Qz348 Qz1709 Qze13 Qz84f Qzd6c.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzf95 Qzf26 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz1607 Qz1636 Qz162b.
Import Qz1707.
Import Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz15cf Qz161b Qz15da Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz1629 Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec.
Import Qz1737 Qze03 Qze2a.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1729 Qz281.
Import Qz174a Qz17ce Qz17cd Qz174c Qz17d1.
Import Qze14 Qze15.
Import Qzdfe.
Import Qzee9 Qz4d0.
Import Qz1025.
Import Qzee8 Qz17d2.



Import Qz1c6.
Import Qzec Qz1205 Qz972 Qzf9.
Import Qz1208 Qz1e7 Qz1225 Qz1c4.
Import Qz71e.

Import Qz1c98.
Import Qz1226 Qz1c9d Qz204b Qz192f.
Import SiteEm Qzfed Qzfea Qz469 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz956 Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz1037 Qzfd8 Qz1031 Qz1e4 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz1258 Qz1259 Qz13ba.
Import Qz16c5 Qz16c6 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz3d4 Qzcc5 Qz16c7.
Import Qz204a Qz16c8.
Import Qz1973 Qz2034.


Import Qz204e Qz204f Qz2050 Qz2051.
Import Qz2039 Qz2052 Qz2053 Qz1c45.
Import Qz2054 Qz2055 Qz49b.
Import Qz2e9 Qz2056 Qz2058 Qz1afd.
Import Qz2059 Qz2049.
Import Qz310 Qz342.
Import Qzf59.
Import Qzf5a.
Import Qzf5d Qze73.

Import Qz7f8 Qz7f7 Qz7b2.

Import Qz46a.



Import Qz205a Qz13db Qze0d Qz1a84.
Import Qz1ea1 Qz1ea2 Qz1ea4 Qz1ee6 Qz1e56 Qz205b.
Import Qz205e.
Import Qz205f Qz2061 Qz2038.
Import Qz13b6 Qzf5b Qz13b7.
Import Qz364 Qz775.


Import Qzf4e.
Import Qzb1 Qz47f Qz274 Qz482 Qz499.

Import Qz481 Qz280 Qz47e.
Import Qz49d Qz95.
Import Qz49e.
Import Qz49f Qz4a1 Qz4a9.
Import Qz975.
Import Qz2062 Qz1a86 Qz976 Qz20.
Import Qz125c Qz1708 Qz2063 Qz960 Qz16f2 Qz11.
Import Qz2065.
Import Qza14.

Import Qz468 Qz46c Qzefe Qz957 Qz45e Qz6de.
Import Qz785 Qz10b3 Qz487 Qz12dc.
Import Qz13b4 Qz955 Qz47c.
Import Qz13b9 Qzf5f Qzf5e Qz13c1.
Import Qz47b Qz47a.
Import Qzf63.


Import Qz4fb Qz4f9 Qz4c7.
Import Qz4d4 Qz4ce Qz4c9 Qzeee Qzeef Qz4cf Qz4cd Qz4cc.
Import Qz78 Qz79.

Import Qz1eb9 Qz1c6b Qz1eba Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12a Qzeec Qz314 Qz2c0 Qz11ad.
Import Qzf11 Qz1720 Qz197a Qzf60 Qz1ae1 Qz496 Qze32 Qza12 Qze00.
Import Qz143a Qzf46.
Import Qz122d Qzfc5.
Import Qz1192 Qz309 Qz463 Qz248 Qz45c Qz464 Qz462 Qz459.
Import Qz1ebd Qz1ebc Qz2035 Qz2085.
Import Qz2069 Qz2086.
Import Qz87e.
Import Qz7ca Qz95f Qz777 Qz111c Qz87a Qz1e3 Qzf58 Qzf5c Qzf61 Qz47d Qzf62 Qzf54 Qzf4f Qz350 Qz50f Qz7ad Qz339 Qz351 Qz30c Qz473 Qzd9f Qz380.
Import Qz878 Qz25e Qz13c2 Qz13d2 Qz7d9 Qz13c8 Qzede Qz95c Qz33b Qz950 Qz13c7 Qzda1.
Import Qz1c6d Qz1b7f.
Import Qzef0.
Import Qz2d1 Qz2ce Qz2bb Qz25c.
Import Qz2d2.

Import Qz97c Qz869.

Import Qz1b08.
Import Qz2cb Qz978 Qz979.
Import Qz2cc Qz1b09 Qzda5 Qzed Qz97b Qz977.


Import Qz2dd Qz2da Qz2d6.
Import Qz165 Qz164 Qz203 Qzfa.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz2d3 Qz190.
Import Qz358.
Import Qz359.
Import Qz2e7 Qz35a Qz35b Qz2db Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362.
Import Qz36a Qz366.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1.
Import Qz378 Qz37a.
Import Qz2c4 Qz312 Qz33e Qz209 Qz1dd Qz15.
Import Qz26.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz33f Qz781 Qz479.
Import Qz787 Qz951 Qz78a.
Import Qz12b Qz4f8 Qz2d0 Qz377 Qz967.
Import Qz1ad4 Qz2cd Qz2c6.
Import Qz1b0b Qzaf.
Import Qz1b0a Qz1b0c Qz1b0d Qz1add Qz1b01 Qz769.
Import Qz1b0e Qz1b16 Qz1af5 Qz97d Qz97a Qz1b14 Qz1af3 Qz1af1 Qz3c6 Qz10c4.
Import Qz1b17 Qz1b19 Qz1b1a.

Import Qzf33 Qzf34 Qzf37.
Import Qzf76 Qzf38.
Import Qz122e Qz13d7 Qz13d8.
Import Qz13de Qz13df Qz13dd Qz13d4 Qz13dc.
Import Qz13e0 Qz363 Qz357 Qz4c6 Qz2e6.
Import Qz965 Qz207.
Import Qz1b1f Qz13e7 Qz13e1.
Import Qz204c Qz788 Qz981 Qz980.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d.
Import Qz474.
Import Qz2068 Qz204d Qz2064 Qz475 Qz13d6 Qz2df Qzda6.
Import Qz13d3 Qz36b.
Import Qz1f71 Qz1b80 Qz1c6e Qz1b7e Qz13e2 Qz352 Qz476 Qz13b8 Qz122f Qzf0e Qz13e3.
Import Qz2087 Qz2028 Qz45f Qz2047.
Import Qz2088.
Import Qz128 Qzd9 Qzb0 Qz25 Qz191 Qz8e.
Import Qz1f Qz171.
Import Qz193 Qz13a Qz129.
Import Qz194 Qz8b.


Import Qz1a7.
Import Qz196 Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.

Import Qz18e.
Import Qz572 Qz571 Qz52e.
Import Qz1a0 Qz5c8 Qz9b Qz1ae Qz1b9 Qz19d Qzd5 Qz9c Qz9d Qzc4 Qzb Qzc7 Qz136 Qz1b8 Qzfe Qz1bd Qz819 Qz12c Qzb4 Qz96 Qz199 Qz99 Qz8a Qzf Qzd Qz318 Qz1700 Qz1ad8 Qz198 Qz195.
Import Qz1b5 Qz19c Qz7e2 Qz1bb Qz22 Qz99e.
Import Qz7e3 Qz512 Qz5a4 Qz514 Qz16fe Qz16fd Qz1ac9 Qz16ff Qz1b7 Qz1bc Qz1ad0 Qz515 Qz197 Qz564 Qz1b6 Qz1e Qz19a Qz59c Qz594 Qz1c3 Qz1b0 Qz1b3 Qz54d Qza0 Qz1ad9 Qz534 Qz192 Qz1ad Qz1ad7.
Import Qz1adc Qz1adb Qz5ca Qz432 Qz1aca Qz19f Qz1acd Qz1ada Qz53d Qz7fc Qz7fe Qz2ef Qz1ad3 Qz1acb Qz1ad2.
Import SourceAllocation.
Import Qz1b02.
Import Qz1b06.
Import Qz1b07 Qz1adc Qz1b25.
Import Qz7f5.



Import Qz4cd.
Import Qz13fd Qzeed.

Import Qzf76.
Import Qzfcb Qz13dd Qz13d4.
Import Qz13de Qzee8 Qzeef Qzf35 Qzeee Qz4d4 Qz4d0 Qzf36.
Import Qz1e8 Qz4d6.


Import Qz19ce.
Import Qz1210.
Import Qz1ba8.

Import Qz1c30.
Import Qzc1.
Import Qz1c3c Qz1c33 Qz13fe Qz2e9 Qz186a Qz1c3b Qz1c32 Qz1b42 Qzfc9 Qz1265 Qz1c1d Qz95.
Import Qz4c5 Qz1c24.
Import Qz1c40 Qz17aa.
Import Qz1c4b Qz1c50.

Import Qze14 Qz1c4f Qz277 Qz1ba9.


Import Qz1c2f Qzfe5 Qz1ff Qz157f Qz1bd3 Qzeeb Qz1e4 Qz192f Qzfaa.
Import Qz1c53.
Import Qz1c56.


Import Qz1c57 Qze8f Qz1c58.

Import Qz1bff.
Import Qz1d7f.
Import Qz1bf0 Qz1414 Qzf45.

Import Qzf39.
Import Qz11bf Qzef1.
Import Qz11c0.
Import Qz480 Qz9f4.
Import Qz2089.
Import Qz208a Qz208b Qz202a Qz2088.
Import Qz1bd7.
Import Qz959.
Import Qz102a Qz8e0 Qz1cbf Qz3bd.

Import Qz4cc Qz129 Qz135 Qz4c9 Qz9d.
Import Qzf33 Qzf19.
Import Qz120e Qz120c.
Import Qz1c4c Qz49b Qz35f Qz4f8 Qz876.
Import Qz1c5c Qz1156.
Import Qzf73 Qzf38.
Import Qz11e9 Qz191f Qze74.
Import Qz1c47 Qz1c5f Qzddd.
Import Qzf6b.
Import Qzf69 Qzf6e.
Import Qzf6f.
Import Qz1b14 Qz1b0d Qz196e.

Import Qz1b33 Qz1b80 Qz473.

Import Qz1b34 Qz1b3c Qz788 Qzefe Qz468 Qz46c Qz1192 Qz312.
Import Qz1b82.
Import Qz1b81 Qz471 Qz2d4.

Import Qz1b3b.
Import Qzf0c Qz4ae Qz2d2 Qzecf Qz4c6 Qz3c6 Qzb4 Qz2d0 Qz965 Qzef3 Qzda6.

Import Qzda3 Qzf70 Qzef5 Qzd9 Qz1d8 Qz99.

Import Qzf68.
Import Qz9c5.

Import Qz27b Qz27c Qz37f Qz380 Qz37e MessageFields.


Import Qz1c60 Qz1c65 Qz13c4 Qzf02 Qz1b17 Qz1ba5 Qz13c3.
Import Qz1c66 Qz1b4a Qz375 Qz1ba6 Qz143a.
Import Qzf7d Qz982 Qz2ce.
Import Qzd9f.

Import Qz1acd Qz1b03 Qz1acb Qz1add Qz1adb Qz16fe.
Import Qz1b2b Qz1b2d Qz1401 Qz13ff Qz1b2a Qz1b1d Qzef0 Qz4c7.
Import Qz1b2e Qz1b2f Qz1403 Qz1417 Qz2e8 Qz361 Qzee5 Qz362.
Import Qz13e9 Qz13d9 Qz122e Qz122f.
Import Qz13e0 Qz13d3 Qz769.

Import Qz1b26.
Import Qz1b31 Qz13eb.
Import Qz1c59 Qz1b20 Qz1b27 Qz1b1a Qz1b21 Qz1b29.
Import Qz13b8.
Import Qz1c67 Qz1cb7.
Import Qz1cb9 Qz16d1 Qzee1 Qz197c.




Import Qz1c54 Qz4a1 Qz49e Qz49f Qz4a0 Qz27a Qz1252 Qzdaa.
Import Qz1c52 Qz1f40 Qz1c51 Qz972 Qz22.
Import Qz13e1 Qzf58.
Import Qz1ba7 Qz1c4a.
Import Qz1cb6 Qz1cb4 Qz95b Qz1c5b.

Import Qz1cbc Qz1cbb Qz1930.
Import Qz986 Qz489 Qz980.
Import Qz2df.
Import Qz1c6c Qz18e Qz274 Qz1ae7 Qzf1f Qz122d Qz1b0f.
Import Qz1b7f Qz1c6e Qz121e Qz13e3 Qz1b1f.
Import Qz1c06 Qz13e2 Qz1b7d Qz1b30 Qz1418.
Import Qz1c07 Qz1bf2 Qz1bf1.
Import Qz1b7e Qz1c5a Qz13e7 Qz1c68.
Import Qz1c10 Qz1c04 Qz1c02 Qz207.
Import Qz1c6f Qz1bb9 Qz1c00 Qzf20 Qz1a68 Qz1bfd.
Import Qz1c18 Qz1bc8.
Import Qz1c71 Qz1c70.
Import Qz1c19 Qz1c17 Qz1c73 Qz7cd.
Import Qz1c23 Qz1c22 Qz1c85.
Import Qz1c25 Qz1bd9.
Import Qz1c2c.
Import Qz1c2b.
Import Qz1c8c.
Import Qz1cb3 Qz1cb2 Qz1cb1.
Import Qz1c3e Qz1c3d Qz1c31 Qz1c2e Qz1029.
Import Qz1cbe.

Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qz8a.

Import Qz483.
Import Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4a5 Qz37d Qz378.
Import Qz258 Qz4a6 Qz4a7 Qz359 Qz35e Qz1d2 Qz358 Qz36a Qz2dd.


Import Qz1cba Qz1cb5 Qz1c55 Qz171 Qz377 Qze0d.
Import Qz4a8.
Import Qz11ad Qzf0e.
Import Qz278 Qz253 Qz24b Qz252 Qz251 Qz6f Qzeb Qzec Qz116 Qzfc Qz127 Qz144.
Import Qz279 Qz209.

Import Qz1cc0 Qz1c2d.
Import Qz826.

Import Qz1f42 Qz1f41 Qz11be Qz1f43 Qz1cc1.
Import Qz1cc3 Qz1cc2 Qz1cc4.
Import Qz1cc5 Qz1cc8 Qz1cc9 Qz1cc7 Qz1cc6.
Import Qz1cca.
Import Qz1f44 Qz1ccb.
Import Qz9a8 Qz525.
Import Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz1b6 Qz987 Qz9c Qz5c2 Qz5c6 Qz1c0 Qz55b.
Import Qz822 Qz3cf Qz1a1 Qz5c0.
Import Qz9a9 Qz81b Qz80b Qz989.
Import Qz353 Qz9cb Qz9cd Qz350.
Import Qz818.
Import Qz197 Qzd12 Qzafd Qz505 Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84.
Import Qze85.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qze66.

Import Qzf95 Qze32.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf12 Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e.
Import Qz116f.
Import Qz119a.
Import Qzd77.
Import Qzd80 Qzdff.
Import Qz309 Qz1ee Qz1198 Qz465 Qz1187 Qz1197 Qzd8a Qzdfb Qzd22 Qzd2e.

Import Qzd01 Qz9cc Qzd2d Qz9f8 Qz957 Qz8a5 Qzcac Qzaff.
Import Qz1885.
Import Qz84b.
Import Qzd78.
Import Qza2a.
Import Qz7ca Qzb48 Qzb49 Qzb33.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Qz9af Qz9b1 Qz7ad Qz9c8 Qz11 Qz1e.
Import Qz1e3 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzc45 Qzd7f.
Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Ast HostMemory.
Import Qz1876 Qz118c Qzc41 Qz1197.
Import Qzf80 Qz2da Qzf81 Qzf83.
Import Qze33 Qze5d Qzf88 Qze6a Qzd7d Qz4f8.
Import Qzf8c Qzf0f Qze5e Qza0f.
Import Qze35 Qzf8e.
Import Qze6d Qzf8f Qzf8d Qzf27 Qzf26 Qzf28.
Import Qzf95.




Import Qz1abb.
Import Qz9a9.
Import Qz80c Qza11.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7f Qzd8a.
Import Qzd97.
Import Qze02 Qzd7b.

Import Qze10.
Import Qzf22.

Import Qzf12.
Import Qzea5.
Import Qzdfb Qz1ee Qz9cc Qzd2d.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea6 Qzdfd Qze13 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.

Import Qzebd Qzebe Qzecb.
Import Qzecd Qzf11 Qzf1f Qz1172 Qz1173 Qzf14 Qz1163 Qzf2e Qz1174 Qzf2b.
Import Qza01 Qz1171.
Import Qzea8.

Import Qz1183.
Import Qz11a0 Qz119f Qz11a4.
Import Qz11a6 Qz11a7 Qz1177.
Import Qz11a8 Qz1175 Qz11aa.
Import Qze29.
Import Qzd8d Qz196f Qz196e Qzc45 Qzd80 Qz89e Qz1700 Qza12 Qza0c Qz1607.
Import Qz1178 Qz117a Qz1179 Qz117e Qze32.
Import Qz1186 Qz1185 Qz1169 Qz11ab Qz1180 Qz117f Qz1a68 Qz1abc Qz1abd.
Import Qzf96.

Import Qza2 Qz8e Qz3c6 Qz19b Qz3cf Qz7b2 Qzc0.
Import Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad.
Import Qz7da Qz7d9 Qz7b1.
Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz7f3 Qz51e.
Import Qz5bf Qz5be Qz55b.
Import Qz7f4.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311.
Import Qz9e2 Qz9fa Qz9af Qz4b6.
Import Qz9fb Qzc2c.
Import Qzcfd Qz9d1 Qz5d1 Qz9d5.
Import Qzcfe.
Import Qzcff Qz8a5 Qz9f8 Qzd00 Qzaff.


Import Qzd01 Qz1187.
Import Qz11b6 Qz1ac3 Qz1ac4 Qz1ac2 Qz1ac1 Qz1abe Qz1abf Qz1ac0 Qzdff Qz1184 Qz1182.

Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qz1199 Qzd81 Qz116e Qz116d Qz116b Qzf2c.
Import Qz116f Qz1170 Qz119b Qz119e.
Import Qz1ac5 Qz1aba Qz1ac6 Qzf8b.
Import Qz13d0.
Import Qz197 Qz640 Qz5cb Qz3d4.
Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1.
Import Qza03 Qzcf3 Qzcf4 Qzc81.
Import Qzb1b.
Import Qz15 Qzec9.
Import Qz1d1 Qza0.
Import Qz1ac8 Qz1ac7 Qzeca Qza27 Qzafe Qz1886 Qz95b.

Import Qz258 Qz3ba Qz2c4 Qza1 Qz6f Qzeb.
Import Qzed Qz98c Qz11b2 Qz382 Qz11b1.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qz255.
Import Qz309.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1a0 Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.
Import Qza17 Qz3b0 Qz1df.
Import Qz5d5 Qz5d4 Qz463 Qza1f.
Import Qz1ba8 Qz1b2e Qz1b30 Qz1ba9.
Import Qz17aa Qz1ba7 Qz1b1f Qz1b0d Qzf20 Qzdfe.
Import Qz9b Qz2e9 Qz186a Qz1c2d.
Import Qz102a Qz1c2c.
Import Qz1c24 Qzfaa Qz1bd3 Qz1c25 Qz1e3 Qz95.

Import Qz257 Qz13e9 Qz13d9 Qz13ea Qzf1a Qzf1d Qz274.
Import Qz1cca Qz1ccb Qz1cc8.
Import Qz1c2f Qz13eb Qz1b27 Qz1cb5.
Import Qz3bb Qz11b3 Qzc8c Qz1ccc.

Import Qzf46 Qzf48.
Import Qz130d Qz1bef Qz45f Qz26 Qz7a5 Qz7a6 Qz16b6.
Import Qz1bf7 Qz505 Qz4cb Qz22 Qz27c Qz1e5 Qz1bfa Qz1bf9.
Import Qz13e6 Qzeeb Qze14 Qz1bfe.
Import Qz1c00 Qz1c03 Qz1915 Qz486.
Import Qz489.
Import Qz1c04 Qz1bf3.
Import Qzeef Qz4d4 Qz256 ProtectedGlobal.
Import Qz1bf4 Qz1bf5 Qz4d6 Qz4a1.
Import Qzc4 Qz166 Qz6e2 Qz164 Qz206 Qz203 Qz275 Qzd9.
Import Qz1bf8 Qzb0 Qz4c5 Qzf1c Qz165.
Import Qz8a.
Import Qz754.
Import Qz438 Qz1bf6 Qz1e8.
Import Qz1bee Qzf47 Qz1c0f Qz1bf0 Qz1bff Qz785.
Import Qz1c10 Qz1c11 Qz1c12 Qz1c0e Qz1c0b Qz1c0d Qz1b2b Qz1c07 Qz13e0 Qz13fe Qz13fd Qz1412 Qz1414 Qzf0d.
Import Qz1c19 Qz1c1d Qz1c21 Qz1c22 Qz1bd7.
Import Qzf Qzd Qzb Qz16 Qzfab Qz96 Qz12c Qz136 Qz1e Qz15d Qz15e Qzfc5 Qzef0 Qz769 Qz35c Qzaf Qzf0e Qz2d0 Qz99 Qzb4 Qz1e6 Qz9c Qzd9f.
Import Qz1418 Qz13e7 Qz13e2 Qz13e1 Qz13d3 Qz13e3 Qz122f Qz2e6.
Import Qz11ad Qzd5 Qz352.
Import Qz1419 Qzfda Qz1427 Qzfd9 Qz1d0 Qz1dd Qz2ef Qzda6 Qz9d Qz36b Qz12b Qz190.
Import Qz1c1a Qz1c1b.
Import Qz1c1c Qz192f Qz12ca.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz11c Qz11d Qz139 Qz37a Qz8e2 Qz10f1 Qz1057 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Import Qz13b3 Qz1308 Qz130b Qz12f2.
Import Qz1bae.




Import Qz1bc8.

Import Qz1bd0.
Import Qz1bd2 Qz1bd5 Qzfaa Qzfb4 Qz1bd4.
Import Qz1bd6 Qz1bd9.
Import Qz1bda Qz1bdb.
Import Qz1bcb Qz1bdc.
Import Qz506 Qzeed Qzef2 Qzef4.
Import Qz1e4.
Import Qz1bdd Qz1bde Qz1bd8 Qz1bd7 Qz11c0 Qz11be.
Import Qz1bdf Qz1031 Qz160 Qz133 Qz1be0 Qz1be3 Qzfc9 Qz1915 Qz48f Qz1416 Qzfda Qz1427 Qzfac Qzfc2.
Import Qz102a.
Import Qz1c23 Qz1c26 Qz1be7 Qz1be5.
Import Qz1bd3 Qz1c24 Qz1c1d Qz95 Qz1bea.

Import Qza07.
Import Qz192c.
Import Qz1bc6 Qz1c19 Qz1c18.
Import Qz1c25.
Import Qz1c27 Qz502 Qz1c28 Qz1c29 Qz1c2a Qz1c2b.

Import Qz1c06 Qz1928.


Import Qz1b13 Qz1af5 Qz1af3.
Import Qz383.
Import Qz1b1b Qz1b07 Qz1acd Qz1700.
Import Qz129.
Import Qz970 Qz1b1c.
Import Qz14dd.
Import Qz1af2 Qz1c6 Qz1b1e Qz1b19.

Import Qzdee Qzdf4.


Import Qz1210.
Import Qz1b2c Qz1212 Qz1add Qz1b03.
Import Qz18f.
Import Qz1b0d Qz1b14.

Import Qz1a68.


Import Qzf02 Qz143a.
Import Qz1b32 Qz1b3b Qzda0.
Import Qz17aa.
Import Qz1b47 Qz1b46.
Import Qz1b25.
Import Qz15d0.
Import Qz1ae Qz175.
Import Qz19b Qz19d Qz199 Qzfe.
Import Qz19c Qz1b5 Qz1b9.

Import Qz1bb Qz1b7.
Import Qz195.
Import Qz1bc.
Import Qz1be Qz1bf.

Import Qz510.
Import Qz511 Qz1ad.

Import Qz51f Qz5c1.
Import Qz19a Qz1ac9 Qz16fe.
Import Qz1aca Qz16fd Qz579.
Import Qz1ccf Qz1acb.
Import Qz519 Qz517 Qz1ac Qz51d Qz51c Qz1ab.
Import Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza10 Qza0e.
Import Qza13 Qze03 Qz592 Qze19.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze24 Qz537.
Import Qze25 Qze2c Qze1f.
Import Qze2d.
Import Qze2e Qze2f.

Import Qze35 Qze52 Qze4e Qze51 Qz817.
Import Qze59 Qze34.
Import Qz9a2.
Import Qze61.
Import Qze65 Qze62.
Import Qz7f5 Qz382.
Import Qz1cca Qz1ccb.
Import Qzf41 Qzf42 Qzf44 Qz798.
Import Qzf45 Qz1411.
Import Qz13e0 Qz13e7 Qz13d3.
Import Qz1bcf Qz1bb6 Qz1bef Qz16b6 Qz98d.

Import Qz1c6f Qz1bfc.
Import Qz1c07 Qz1b2b Qz1bf3 Qz121f Qz486.
Import Qz1c00 Qz13b8 Qz1bfd.
Import Qz16b7 Qz130d Qz8a6 Qzd44.
Import Qz1412 Qz13fe Qz1410 Qzeec Qz13fd Qz192e Qzef3 Qz192f.
Import Qz1931.
Import Qz1c10 Qz1b2e Qz1b1f Qz1b26 Qz1b1d Qz1b21.
Import Qz19ce Qz18d2 Qz1c13 Qz1a35.
Import Qz1cef.
Import Qz1c78.




Import Qz9ea Qz9d6 Qzda4 Qz7cd.

Import Qz97d Qz97a Qz13c3 Qz13c4 Qz13c5.

Import Qz1cf1 Qz1ba6 Qz1b20 Qz1b17 Qz1c60 Qz1b29 Qz1b1a.
Import Qz1b4a Qz1b31.
Import Qz1b27 Qz1b30 Qz13e3.
Import Qz111c Qz13e8 Qz1b7d.
Import Qz1cb4 Qz1ba7 Qz1c5b.
Import Qzd08.
Import Qza2a Qzb48 Qzb49 Qzb33.





Import Qz9d8 Qz81f Qz9d9.

Import Qzb2d Qzb2e Qzb4a Qzb2f.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7.
Import Qzcb8 Qzcad Qzc81.
Import Qzce8 Qzce7 Qz2be Qzceb.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72.
Import Qzd73 Qzcef Qzd74.
Import Qzd69 Qzd75.
Import Qzd8a Qzd97.
Import Qze79 Qze0f Qzd0f.

Import Qz1173 Qz1163.
Import Qz1174 Qz1171 Qz1177 Qz116d.
Import Qz1182 Qz1184 Qz11a0 Qz119f Qz11a4 Qz11a6 Qz11a7.
Import Qz4cf Qz4ff Qz423.
Import Qz1ba Qz972 Qz277 Qza8.
Import Qz278 Qz982 Qz27b Qz4fe Qz2ce Qze07.
Import Qze08 Qze09 Qzdac Qzdab Qz191.
Import Qze0a Qze05 Qz4f7 Qze0c Qzddc Qzdd4.
Import Qzf65 Qzf67 Qzf74.
Import Qzf73 Qzf77 Qzf78 Qzf76 Qzf75.
Import Qzf7d Qzf7f.

Import Qzfa6 Qzfa7.
Import Qz11bd Qz11c9 Qz11c6 Qz11ce Qz11d3.


Import Qz11d5 Qz11b9.


Import Qzf86 Qz985.
Import Qzf87.


Import Qzfa2.
Import Qzfa4.
Import Qzfa5 Qzfa3.
Import Qzfa8.
Import Qz11d7.
Import Qz10bb Qz11e7 Qz11d6.

Import Qz1cf6 Qz11e8.

Import Qz13d0.

Import Qzf56 Qz1cf7.
Import Qz1d5f.
Import Qz1cbb Qz1d60.
Import Qz1d61 Qz1d64.
Import Qz1d65 Qz1d66 Qz1d5d Qzf69.
Import Qz1d67 Qz1d6b.
Import Qz1d6e Qz11d4 Qz1d54.
Import Qz1d73.
Import Qz1d74 Qz357.
Import Qz1b7f Qz1d75.
Import Qz1d76 Qz11c1.

Import Qz1d77.
Import Qz1d78 Qz482 Qz2df Qz47f.
Import Qz1d84.

Import Qz1ced Qz1cee Qz1cf0.

Import Qz25f.

Import Qz116f Qz116e.
Import Qz1cce Qz1ac0 Qz1ccd.
Import Qz166 Qz4c5.

Import Qz1219 Qz1cea.

Import Qz120d.
Import Qz1cec Qz120e Qz1ceb Qz1cb5 Qz1cc8.
Import Qzf4d Qzf4b.
Import Qz1ae6 Qz121d Qz121b Qz11e9 Qz121c Qzf4f Qzf54.
Import Qz1ae7.
Import Qz13eb Qz11f0.
Import Qze66 Qzf8b Qz1abe.
Import Qzf88.

Import Qzf89 Qzf24.
Import Qzf98 Qzf99 Qzf8a.
Import Qzf9a.
Import Qz1183 Qz1186.
Import Qz11a8 Qz11ca Qz116c Qz116b Qz1170 Qz11d0.
Import Qz11d2.
Import Qz1c4.
Import Qzf96 Qz11d1.
Import Qz1ccc Qz1418 Qz11ad Qzfc5 Qz13e2 Qz13e1.


Import Qz192 Qzd8d Qze01 Qze00 Qz5cc.
Import Qze5e Qze33 Qze5d.
Import Qzf13.
Import Qz165a Qz162b Qz1650 Qz15fd Qz1659.
Import Qz1639 Qz1657 Qz163d Qz160b.
Import Qz163a Qz17c6 Qz281 Qzd6c Qz1651 Qz1635 Qz1629.

Import Qz87b.


Import Qz951 Qz952.
Import Qz95a.
Import Qz7d9.
Import Qz1f44 Qz1d86 Qz1725 Qz1f45 Qz1cd0 Qz1a87 Qz157f.
Import Qz30d Qz467 Qz2e9 Qz259.
Import Qz469.

Import Qz46b Qz7aa Qz7ac Qz7a9 Qz7c6 Qz7c9 Qz337 Qz7c8 Qz7c5.
Import Qzed Qzc1 Qz12 Qze.
Import Qz14 Qz45b Qz13 Qz1f1.
Import Qz468.

Import Qz5cd Qzec3.
Import Qz488.

Import Qzec4.
Import Qzf80.
Import ReachReturning Qzf9c.


Import Qzf30.
Import Qz208d Qz1f46 Qz1d85.
Import Qzf9b.
Import Qzee9.
Import Qzf82 Qze15 Qze14.

Import Qzdaa.
Import Qz1ff Qze06 Qzf34 Qz963.

Import Qzf84.
Import Qzd6 Qz2d9.
Import Qz2d6.
Import ReachKey Qzfa9 Qzf9e Qzf9d Qzf83 Qz2da.
Import Qz5ef Qz85d Qz30e Qz79e Qz381.
Import Qz463 Qz464.
Import Qz98a Qz1f2 Qzd2 Qzd9.
Import Qz98b Qz79f.
Import Qz98c Qz990 Qz994 Qz7fa.

Import Qz995.
Import Qz4d4 Qz4a4.
Import Qz960 Qz1e8 Qz2c0.
Import Qz961 Qz250 Qz490.
Import Qz962.
Import Qz986 Qz279.


Import Qz19e Qzfc.
Import Qz2091 Qzf7e Qz1e5 Qzf85.


Import Qze2a Qze29 Qz518.
Import Qzf10 Qze6c Qze73.


Import Qz2093 Qz2092 Qz2090 Qz208f Qz1930 Qz1f40 Qzf81 Qzf57.
Import Qzf58 Qz70 Qzf64 Qzf3a Qzeeb Qzf63.

Import Qz1bb0 Qz1bb3 Qz1bb4 Qz1bb2 Qz47d Qzf62 Qz33d.

Import Qz1bb9 Qz1719.
Import Qz1bc0 Qz1bc3 Qz171a Qz1bc4.



Import Qz209c Qz209a Qz2099 Qz2098 BBCall Qz2095 Qz2094 Qz209d Qz1bb5 Qz1bd1 Qz1bcc Qz1bca Qz1bc5 Qz1bba Qz1bc9 Qz1bb1 Qz95c.


























Import Qz2008 Qz2c88.




Import Qz7b4 Qz5d5 Qz7b3 Qz7d2 Qz7ce Qz34b Qz5d4 Qz5d6 Qz7b1.
Import Qz9b0 Qz9b1 Qz9c8 Qz11.
Import Qz9c9 Qz9d4 Qz9dd Qz4b5.
Import Qz462 Qz9e1 Qz7f3 Qz988.
Import Qz9fb.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz50a.
Import Qzce5 Qz208.
Import Qzc44.



Import Qze77 Qze7a.


Import Qze9f.




Import Qzec Qz27c.

Import Qz1579 Qz1585 Qz156e Qz1564 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a.
Import Qz178b.
Import Qzd9e Qz12e4.
Import Qzc46 Qz125c Qzee5.

Import Qz17d9.



Import Qze7c Qze76 Qze7d.
Import Qze86 Qze8a Qz7b0 Qz7b5.

Import Qzed0 Qzea3.






Import Qz112f Qzaff Qz5d1.
Import Qze98 Qzeaa Qz918 Qze9d.

Import Qzf2c Qzf2d Qzf2e.



Import Qzebc.
Import Qzeae.
Import Qz1164 Qz1162 Qzf14 Qzeb0.
Import Qz1165 Qz1166 Qz1167 Qz1168.
Import Qzed4 Qzed3.
Import Qzed6 Qzed8.
Import Qz115a.
Import Qz1150.
Import Qze12.
Import Qz80c Qza11 Qz80b.

Import Qzdfb Qz465 Qz30a Qzd22 Qzd2e Qz9f8 Qzd2d.

Import Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz1b6 Qz5c6 Qz55b.
Import Qz3cf Qz1a1.
Import Qz989.
Import Qz9cd.
Import Qz197 Qzd12 Qzafd.
Import Qze84.

Import Qze11.
Import Qzea5.
Import Qzeb8.

Import Qzebe Qzecb.
Import Qzecc.

Import Qzd8c Qze02 Qz9a8 Qz9a9.

Import Qzea7 Qze13 Qzea8 Qze0e.
Import Qzeaf Qzeb1 Qzeb3 Qzeb5 Qze96.
Import Qz339 Qz9ec Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0.
Import Qz9f1 Qz7f1 Qz9f2.
Import Qz9e8 Qz9f3 Qz345 Qz349 Qz7f7.
Import Qzd9a Qzd9d Qz9f6.
Import Qzd24.
Import Qzde2 Qzde3 Qzda1 Qz206.
Import Qz9e7.
Import Qzb17 Qz9ad.
Import Qzde5.
Import Qzde6 Qz10f Qz112.
Import Qzde8.
Import Qz99.
Import Qza27.
Import Qz105.
Import Qz22 Qz13b Qz1b8.
Import Qze97 Qz1e6.
Import Qz525 Qz5c2 Qz5c0.
Import Qze99.
Import Qzeab.
Import Qzead.
Import Qz165 Qz164 Qz203 Qz200 Qz275 Qzfa Qz6f Qz8a.
Import Qz356 Qz2dc.
Import Qz18e Qz2d3.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db.
Import Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363.
Import Qz366.
Import Qz36c Qz374.
Import Qz37b.

Import Qz782 Qz786 Qz781 Qz479.
Import Qz787 Qz4af.
Import Qz78a.




Import Qz1df.




Import Qz858.

Import Qz85e Qz85f Qz860.





Import Qzb1.
Import Qzeb2.



Import Qze32 Qze6a Qze6d Qz1607 Qz1c0.
Import Qz5d8 Qz633 Qzc8c Qz432 Qz17de.
Import Qz17db.
Import Qz17df.
Import Qzea4 Qzde9 Qze8c Qzdea Qze94 Qze93.
Import Qzf2b.



Import Qz114f Qzea6 Qzea9 Qzeb6 Qzebd Qz1172 Qzecd Qz11ee Qzed9 Qzeda Qz115b Qzed5 Qzeb7 Qz115e Qz17dc Qz17e0 Qzece Qz115c Qz115f Qzedb.
Import Qz17e1.
Import Qz2c8a Qz2c89.



Import Qz13c7 Qz87e.




















Import Qzf66.

Import Qz17e3 Qz17da.



Import Qz50f.

Import Qz9ca.



Import Qzcf0.

Import Qzd02.



Import Qze75 Qz9aa Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e.
Import Qzdfc Qze7b.
Import Qze7e Qze80 Qze81 Qze85.
Import Qzdde Qzde0 Qze89 Qzd9b.
Import Qzea2.


Import Qzd7c.


Import Qzd9c.

Import Qz9e9.

Import Qzd04.
Import Qz17e8.
Import Qz17e9.
Import Qz9ab.

Import Qzcf7.
Import Qzd76.





Import Qzd14.


Import Qzd7e Qz1459.
Import Qz17ec Qz17ed.


Import Qz9af.

Import Qz9fa.
Import Qzcf9 Qzcfb Qzcfa.
Import Qz9cb.
Import Qz150d.
Import Qz17eb Qz17ea.


Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz342 Qz2e4 Qz1d5.
Import Qz34d Qz1d4.
Import Qz34f.
Import Qz306 Qz307.
Import Qz308 Qz309.
Import Qz17f0 Qz17f1 Qz2c86.

Import Qz209f Qz209e.
Import Qz2c8e.


Import Qz2c90 Qz1ae9.
Import Qz2c8f.

Import Qz859 Qz2e6.
Import Qz13c6 Qzef8 Qz4c7.
Import Qz1b3d Qz1b3e Qz1b40 Qz11fa Qz1b41 Qze6e Qz85a Qz853 Qzef7.
Import Qz48a Qzc0 Qz78d Qz790 Qz78b Qz9c.
Import Qz12b Qz794 Qz795 Qz459 Qz509.
Import Qz789 Qz796.
Import Qz79b Qz799.

Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6.
Import Qz863.
Import Qzda2 Qz999.
Import Qze95 Qzb12.
Import Qz861 Qz866 Qz867 Qz868 Qz865.
Import Qz870 Qz869 Qz875.
Import Qz4db.
Import Qz7ad Qz2ca Qz1ee.
Import Qzebf Qzddf.
Import Qz30c Qz324 Qz9eb Qzec0 Qzd29 Qzec1 Qz2e3.
Import Qzdfd Qz5dd Qz34e.
Import Qz9d Qzedd Qz86f Qz340.
Import Qzf0c Qzda6 Qz4ae Qzecf.
Import Qz122f.
Import Qz197c Qz115d Qz873 Qz872 Qz788 Qz466 Qz46c.
Import Qz1b3c Qz1b34 Qz1feb Qz2018 Qz1230 Qz1b33 Qzeb.

Import Qzf11 Qzf1f Qz19b8 Qz1ae8 Qzf31 Qz769 Qzf32 Qzf0e Qz27d Qzef0 Qz17e2 Qz1762.
Import Qzf33.
Import Qz2d2 Qz2c6.
Import Qz2d4 Qz373.
Import Qz375 Qz202 Qz378 Qz36a.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Import Qzee3 Qzb04 Qzee2 Qzee1.
Import Qzee4 Qzf79 Qzf7a Qz376.
Import Qz2c87 Qzf7b Qzf38 Qz1ae5 Qzc7.
Import Qz248 Qz256 Qz78e.



Import Qz18d6 Qz1e3d Qz791 Qzde1 Qz85b Qz793 Qz37d Qz255 Qz1e39 Qz1e3c Qzed2 Qz4f8 Qz36b Qz45f Qz196e Qze16 Qz176e Qz18bb Qz18c0 Qz1e32 Qz1e34 Qz18d5 Qzd77 Qz1839 Qz9f5 Qz9f4 Qze9e Qze92 Qzed1 Qz3bb Qze91 Qzda3 Qz312 Qz1d1 Qz3ba Qz2c4 Qz34c Qz26 Qz7ca Qz1e33 ProtectedGlobal Qz258.
Import Qz18de Qz1e42 Qzde7.
Import Qz1e3b.
Import Qz1e41 Qz1e44 Qz987 Qz18dc Qz18ea Qz1847 Qz45e Qz1518 Qz9cc Qz1e45 Qza01 Qz18fd Qzd9f Qz1e46 Qzeb4 Qz1e47 Qz18e1 Qz876 Qz79a Qz79d Qz79c Qz7a2 Qz7a3.
Import Qz1e48 Qz1e50 Qz1e5b Qz1dbd Qz1e51 Qz1e53 Qz1e4e Qzec5 Qz864 Qz1e4b Qz1e4a Qz1e49 Qz1e4d Qz1e54 Qz7a1 Qz18df.

Import Qzf43 Qz489 Qz785.
Import Qz18d7 Qz78f Qza2 Qz483 Qz12dc Qz1e2.

Import Qz1974 Qz1029.
Import Qz144a Qzd7a Qza0c Qz819 Qzd79 Qzd78 Qzc45 Qz84d Qzd8b Qz15 Qz1d0 Qz1dd Qz1e3 Qzd Qzf Qz9a7.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz15d5.
Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d.
Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Import Qzdff Qz844 Qz847 Qz15d2 Qz1569 Qz846 Qza0f.
Import Qz3c6 Qz1da7 Qz15e2 Qz1773 Qz18cb.
Import Qz1da9 Qz49f Qz4a1 Qze8f.
Import Qz1daa Qz85c Qz33b.
Import Qz1db Qz1dc1 Qz1da8 Qz49e Qz136 Qz818 Qz81b Qz2c1.
Import Qz1dab Qz1dc2 Qz186a Qz5bd.
Import Qz209 Qze0d Qz505.
Import Qz1dc6.
Import Qz1dc7 Qz487 Qza14.
Import Qz1de4 Qz1de3 Qz1dc4 Qz1f78 Qz18ce Qz190 Qz95b Qz1e62 Qz1790 Qz18dd.
Import Qz2c91.
Import Qz2c92.
Import Qz188a Qzd85 Qz19f Qzd7f Qz89e Qz848 Qz849 Qzd7b Qz1bd Qza12 Qzc42 Qzdfe Qz1a0 Qz84b Qzb Qza0.
Import Qz350 Qz351.
Import Qz8e Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Qz4b1 Qz4b2 Qz4b6 Qz137 Qz311.
Import Qzde4 Qz957 Qz257 Qz101b Qz1008 Qz30f.
Import Qz1019 Qzefa Qz2d0 Qz12c Qz2ef.
Import Qz2c97 Qz18c4 Qz101c Qzddd Qz2c8b.
Import Qz2c99 Qz2c98 Qz2cbb.
Import Qz2cc0.
Import Qz2d02.
Open Scope N_scope.


(* InvokeChainS5 with the floors4 scan (journal bound for the same arr), consuming the shared warming package. *)
Theorem invoke_route_scan_floors4 input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
invocation_warming_package start(lower+1) ->
reached Qz15.entry_call start root_open o ->has_word o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->
Qz1d0.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
reached Qz15.entry_call start invoke_message sc ->has_word sc(strlit "m")msg ->
memory_globals e=memory_globals sc ->follows_route to_ordinary route_body e(plain_route(strlit "process_message"))w ->memory_globals w=memory_globals o ->
reached invoke_message sc route_body e ->reached(plain_route(strlit "process_message"))w process_child_tail p ->
lower+1<=clock p ->
authorization_scan_at_floors4 p msg.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(path_clock_bound _ _ _ _ WP);pose proof(lexical_clock _ _ _ _ _ Route);pose proof(path_clock_bound _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(proj1(Warm sc Rc Early))as(bo & arr & pl & rows & n & bs & c & prot & Cat & BsA & JB).
pose proof(invocation_scan_at_open_floors4 start sc e w o msg (lower+1) bo arr pl rows n bs c prot M (declaration_base _ _ _ D)
U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro BsA JB)as Scan.
pose proof(opening_keeps_scan_floors4 input ctxt s0 k o ls rt t child lower msg D U P Ro Enter Run T Name Scan)as ScanP.
rewrite <-Ep in ScanP.
exact ScanP.
Qed.

Definition invoke_helper_named_s6(fname:mlstring)(start:state 64 HostMemory.HostMemory) lower:=forall p s child msg bs pl rows n bo arr tx log buf fence first,
reached Qz15.entry_call start process_child_tail p ->evaluate(preparation,p)=(None,s) ->lower<=clock s ->
active_child p child ->frame_record child ->gas_cell p child 112=Word msg ->
prep_links p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child ->authorization_scan_at_floors4 p msg ->authorization_recipient_at p msg ->
forall en,reached preparation p depth_prepare en ->memory_globals en=memory_globals p ->
forall site args,calls_here site fname args ->
preserves_invocation depth_prepare en(fun u=>prep_links u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child)site fname args.
End Qz2d03.

Module Qz2d04.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz248 Qz157f Qz1862 Qz150d Qz1db.
Local Definition price_site(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "check_transaction")|_=>false end.
Local Example admission_after_output:
forallb(cut_entry alloc_output_mark price_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark price_site before_block_output Qz15.entry_call=true /\
before_cut alloc_output_mark price_site before_block_output admission_binding=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2d04.

Module Qz2d05.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10b7 Qz4c7 Qz822 Qz171 Qz96.
Import Qz2211 Qz1701.
Theorem sender_edit_commit_arguments {F} root(start b t:state 64 F) balance hp rv:
mapped start ->reached root start(sender_edit_tail balance)b ->heap_ptr_at b hp ->w2n hp<=w2n heap_limit ->
sender_amount_width b balance ->evaluate(sender_edit_tail balance,b)=(Some(panSem.Return rv),t) ->
exists mid,reached root start commit_balance mid /\evaluate(commit_balance,mid)=(Some(panSem.Return rv),t) /\
fresh_allocation_frame b mid hp(heap_next hp(n2w 56)) /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\
has_word mid(strlit "a")hp /\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(returning_sequence _ _ b t rv (eq_refl:falls_through account_copy_call=true) Run)as(u & Copy & Rest).
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(A & Room & G & Old).
destruct(returning_sequence _ _ u t rv (eq_refl:falls_through(sender_edit_store balance)=true) Rest)as(mid & Put & Commit).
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
End Qz2d05.

Module Qz2d06.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz2211 Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz188a Qz18a3 Qz2d05.
Theorem ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists mid fin,reached(sender_edit_body balance)s commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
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
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_edit_commit_arguments _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qze0d.reached_byte_order _ _ _ _ At);symmetry;exact(Qze0d.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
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
End Qz2d06.

Module Qz2d07.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Theorem ordinary_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log hp next buf cell directory floor extra:
let builder:=BuilderKeyBuffer buf in
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
(forall nm,List.In nm [strlit "bs";strlit "ts";builder_index_name false;strlit "bal_accounts"] ->
FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M (G & Ext & Xapart) (h0 & parts & records & zones & Dir & Snap & Live & Floor & Bound & Regions)
H Ht Align Span Before Past Aft Fl D B W Names.
destruct G as(h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1 Dir)as Ph0;unfold heap_ptr_at in Ph0;rewrite H in Ph0;injection Ph0 as <-.
pose proof(Names _ (or_intror(or_intror(or_introl eq_refl))))as Name.
pose proof(Names _ (or_intror(or_intror(or_intror(or_introl eq_refl)))))as Accounts.
assert(Limit:w2n log+journal_bytes<=floor)by lia.
destruct(Live hp old fresh H Block Tx Gr)as(r & Index & Width & Order & Ready & Apart & Scratch & Protected).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log journal_bytes).
{ left;unfold withdrawal_block_regions;right;right;right;left;right;auto. }
assert(Bo:table_bindings_frame s t bs 80).
{ split;[exact D|intros x [Lo E];apply W;[lia|lia]]. }
assert(Tf:table_bindings_frame s t tx 72).
{ split;[exact D|intros x [Lo E];apply W;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q & Frame).
pose proof(instance_span s hp q base len Q Seg)as(_ & LimitQ).
pose proof(Frame log journal_bytes base len Journal Seg)as Out.
unfold contained_word in Cell;unfold segment_apart in Out;apply W;lia. }
destruct(table_groups_data_frame s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D B Bo Tf Keep)
as(Bt' & Tt' & After).
split.
{ split.
- exists next,old,fresh;split;[exact Ht|split;[exact Align|split;[lia|split;[lia|split;[lia|]]]]].
rewrite(Names _ (or_introl eq_refl)),(Names _ (or_intror(or_introl eq_refl))).
split;[exact Bs|split;[exact Ts|split;[exact Bt'|split;[exact Tt'|split;[exact Unique|split;[exact After|]]]]]].
intros base len Reg;specialize(Bounds base len Reg);lia.
- split.
+ intros top P base len Reg;unfold heap_ptr_at in P;rewrite Ht in P;injection P as <-;pose proof(Ext hp H base len Reg);lia.
+ intros top xs ys P Bl Tr All;destruct(record_groups_agree t next top bs tx _ _ old fresh xs ys _ _ Bt' Tt' After Bl Tr All)as(<- & <-).
exact(Xapart hp old fresh H Block Tx Gr). }
exists next,parts,records,zones;split.
- exact(catalog_directory_journal_frame s t hp next directory parts records zones floor log M Dir Floor Limit Ht (proj1 Span) D B Accounts W).
- split.
+ exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs & ys & X & Y & Old & Separated).
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+ split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold heap_ptr_at in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as <-.
destruct(record_groups_agree t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L & Width' & Wide & Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(table_contents_frame s t hp next _ _ _ (table_lanes r) _ Content (proj1 Span) Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(instance_span s hp r base len Ready Seg).
unfold contained_word in Cell;apply W;lia.
Qed.
End Qz2d07.

Module Qz2d08.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Import Ast.
Import Qz2d07 Qzdf4 Qz1578 Qzd Qz1564 Qza0 Qzf Qz1d0 Qz1dd Qzb Qz9cc Qza01 Qz848 Qz2ef.
Theorem ordinary_sender_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V (Fit & Cover) Run.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(ordinary_catalog_set bs pl rows n bo arr tx log buf cell dir floor extra Cell Buf Code
en fin false row tab key value rv Le Ce Member Se (path_mapped _ _ _ _ M At) Te Ke Ve Fit Cover Body)
as(Lf & Cf & Keep).
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame t));rewrite Frame;exact Lf|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Frame Cf)|].
intros b len a R W Away;change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
rewrite(Keep b len a R W);apply Write;[destruct(Bounds hp H b len R)as(_ & _ & Hi);destruct W;lia|exact Away].
Qed.
End Qz2d08.

Module Qz2d09.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Import Ast.
Import Qz2d07 Qzdf4 Qz1578 Qzd Qz1564 Qza0 Qzf Qz1d0 Qz1dd Qzb Qz9cc Qza01 Qz848 Qz2ef.
Import Qz1889.
Theorem ordinary_sender_jset_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
forall storage,gas_cell s tx 32=Word storage ->
gas_cell t tx 32=Word storage /\gas_cell t storage 56=gas_cell s storage 56.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V (Fit & Cover) Run.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(set_frames_withdrawal_globals en fin rv (proj1(path_mapped _ _ _ _ M At)) Body)as Names.
assert(Gf:globals t=globals fin)by(exact(f_equal (@globals _ _) Frame)).
rewrite Gf,(Names (strlit "journal") ltac:(cbv[withdrawal_globals List.map List.In];tauto)),
(Names (strlit "journal_cap") ltac:(cbv[withdrawal_globals List.map List.In];tauto)),Gl,!FLOOKUP_UPDATE.
split;[exact J|split;[exact Cap|]].
intros storage Slot32.
assert(S32:gas_cell en tx 32=Word storage).
{ unfold gas_cell;rewrite Write;[exact Slot32| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(ordinary_storage_root_set bs pl rows n bo arr tx log buf extra en fin false row tab key value rv
Le Member Se (path_mapped _ _ _ _ M At) Te Ke Ve Fit Cover Body storage S32 ltac:(discriminate))
as(Stable & Root).
change(gas_cell(state_frame t) tx 32=Word storage /\gas_cell(state_frame t) storage 56=gas_cell s storage 56).
rewrite Frame;split;[exact Stable|];change(gas_cell fin storage 56=gas_cell s storage 56);rewrite Root.
pose proof Layout as((h & os & fs & Hp & _ & _ & _ & _ & _ & _ & _ & Trs & _ & Group & _) & _).
unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Trs InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell s tx 32=Word(table_address q))in Field;rewrite Slot32 in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q I)as(Ready & Apart).
assert(Seg:instance_segments q (table_address q) 88)by(left;auto).
pose proof(instance_span s hp q _ _ Ready Seg)as(_ & LimitQ).
assert(Jr:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx log journal_bytes).
{ left;unfold withdrawal_block_regions;right;right;right;left;right;auto. }
pose proof(Apart _ _ _ _ Jr Seg)as Away;unfold segment_apart in Away.
unfold gas_cell;apply Write;rewrite Addr,frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2d09.

Module Qz2d0a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Import Ast.
Import Qz2d07 Qzdf4 Qz1578 Qzd Qz1564 Qza0 Qzf Qz1d0 Qzb Qz9cc Qza01 Qz848 Qz2ef.
Import Qz2d08 Qz2d09 Qzdf8 Qz822 Qz2c1 Qz9a8 Qz89e Qz1dd Qzc7.
Import extra.
Theorem ordinary_sender_write_call {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(forall storage,gas_cell s tx 32=Word storage ->gas_cell t tx 32=Word storage /\ gas_cell t storage 56=gas_cell s storage 56) /\
forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=table_address item)in *.
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord tab))
by(exact(withdrawal_field_value s "ts" tx 16 tab Ts Slot)).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
destruct(ordinary_sender_jset en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Q Body)as(Lz & Cz & Keep).
pose proof(ordinary_sender_jset_storage en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Q Body)as(Jz & Capz & Storage).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_locals (locals s) z) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|exact(conj Jz(conj Capz(conj Storage Keep)))]].
Qed.
End Qz2d0a.

Module Qz2d0b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Import Ast.
Import Qz2d07 Qzdf4 Qz1578 Qzd Qz1564 Qza0 Qzf Qz1d0 Qzb Qz9cc Qza01 Qz848 Qz2ef.
Import Qz2d08 Qz2d09 Qzdf8 Qz822 Qz2c1 Qz9a8 Qz89e Qz1dd Qzc7.
Import extra.
Import Qz2d0a Qz1883 Qz1fd5 Qzd85 Qz19f Qzdf7 Qza1.
Import Qzdf2 Qzdf9 Qzb0 Qz2c1 Qz171 Qza27.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition sender_commit_invariant (s:state 64 F):=
layout s /\scan s /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell s tx 32=Word storage /\ root_known_empty s storage.
Theorem ordinary_sender_commit (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
sender_commit_invariant t /\ forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
set(kept:=fun u:state 64 F=>forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory u a=memory s a).
set(P:=fun u:state 64 F=>exists v,mapped v /\memory_globals u=memory_globals v /\memaddrs u=memaddrs v /\be u=be v /\sender_commit_invariant v /\kept v).
assert(Get:forall u,P u ->sender_commit_invariant u /\kept u).
{ intros u (v & Mv & Data & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
unfold sender_commit_invariant,root_known_empty,gas_cell,kept in *;rewrite Mem,Gl;auto 9. }
assert(Build:forall u,mapped u ->sender_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:data_stable P).
{ intros u v Mem Gl Dom Be (x & Mx & D & B & E & Invx & W);exists x;unfold memory_globals in *;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(commit_from_journal_and_clear P key Data _ _ s t val ret M (Build s M Inv ltac:(intros b len a X Y Z;reflexivity)) Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
apply Build;[exact(mapped_preserved _ _ _ _ Write Mu)|unfold sender_commit_invariant,root_known_empty;rewrite Root;auto 8|].
intros b len a X Y Z;exact(eq_trans(Words b len a X Y Z)(W b len a X Y Z)).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:empty_transaction_storage u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl) Rt))).
pose proof(destroy_storage_empty_frame u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);apply(Data u v (f_equal fst E)(f_equal snd E) D B Pu).
Qed.
Lemma sender_commit_frame (u v:state 64 F):
state_frame v=state_frame u ->sender_commit_invariant u ->sender_commit_invariant v.
Proof.
intros Frame (Lu & Cu & J & Cap & Sl & Rt);split.
- change(layout(state_frame v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(state_frame v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(state_frame v))(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell(state_frame v) tx 32=Word storage /\root_known_empty(state_frame v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem ordinary_sender_commit_tail (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(commit_balance,s)=(Some(panSem.Return ret),t) ->
sender_commit_invariant t /\ forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
destruct(returning_sequence _ _ s t ret (eq_refl:falls_through(withdraw_call(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(withdraw_binary s u (strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (function_body guestFn_modify_state_commit) key val
(proj1 M) ltac:(vm_compute;reflexivity) Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(ordinary_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(sender_commit_frame s en Entry Inv) A V Body)as(I & W).
pose proof(eq_trans(direct_return_frame _ _ _ _ End)Exit)as Last.
split;[exact(sender_commit_frame fin t Last I)|].
intros b len a X Y Z;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Last,<-Entry;exact(W b len a X Y Z).
Qed.
End SenderCommit.
End Qz2d0b.

Module Qz2d0c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz2211 Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz188a Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Theorem ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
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
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n bo /\
forall b len a,regions b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Run Cut)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & Words & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(ordinary_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Q (conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero))))) A V Commit)
as(Ifin & W).
split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage fin t Exit Ifin)|].
split;[lia|split;[lia|]]. intros base len a R InWord Away;change(memory(state_frame t)a=memory s a);rewrite Exit;exact(eq_trans(W base len a R InWord Away)(Words base len a R InWord)).
Qed.

Theorem ordinary_returning_sender_edit input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t /\
forall b len a,regions b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros regions D start U P Out Price Site Bo Journal SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Bo Journal ltac:(intros en nib At Nib Low base len [[_ Hi]|[-> ->]];lia)
SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut)as(Inv & _ & _ & W).
exact(conj Inv W).
Qed.
End Qz2d0c.

Module Qz2d0d.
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
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz2d0c Qz18a4 Qz185a Qz10c0 Qz1038 Qz953 Qz188a Qz189f Qz2211.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Local Definition edit_name (balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args (balance:bool):list(exp 64):=if balance then [Var Local(strlit "sender");Var Local(strlit "bal")] else [Var Local(strlit "sender")].
Local Definition edit_params (balance:bool):=if balance then [(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])] else [(strlit "addr",One)].
Local Definition allowed f := bool_decide(f=edit_name false) || bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control fee_primitive allowed cut=true /\
(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\
FLOOKUP guest_table(edit_name balance)=Some(edit_params balance,(sender_edit_body balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance (caller:state 64 F) args body ls rt key:
code caller=guest_table ->args=edit_args balance ->has_word caller(strlit "sender")key ->
Qz1d0.entry_call caller(edit_name balance)args body ls rt ->
body=sender_edit_body balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S (vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold has_word in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem ordinary_edits_regions (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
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
pose proof(before_mark_call_origins environment_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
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
Theorem ordinary_edits_preserve_region input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
inv s ->inv e /\
forall b len a,regions b len ->contained_word b len a ->w2n bo<=w2n a ->memory e a=memory s a.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High Init.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->contained_word b len a ->
w2n bo<=w2n a ->memory v a=memory s a).
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High).
- intros u v Eq W b len a Own A Lo;rewrite Eq;exact(W b len a Own A Lo).
- intros balance u v r R Jv Name I Run Time End Words W b len a Own A Lo.
rewrite(Words b len a Own A ltac:(lia));exact(W b len a Own A Lo).
- intros u v r R Run Words W b len a Own A Lo.
rewrite(Words a ltac:(lia));exact(W b len a Own A Lo).
- exact Init.
- intros b len a Own A Lo;reflexivity.
Qed.

Theorem ordinary_edits_observed (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v) ->
(forall u v r,reached admission_binding price blob_price_body u ->evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->
watch u ->watch v) ->inv s ->watch s ->inv e /\watch e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Wdata Wedit Wprice Init StartW.
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Wdata).
- intros balance u v r R Jv Name I Run Time _ _;exact(Wedit balance u v r R Jv Name I Run Time).
- intros u v r R Run _;exact(Wprice u v r R Run).
- exact Init.
- exact StartW.
Qed.

Theorem ordinary_edits_to_environment input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->inv e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
exact(proj1(ordinary_edits_observed (fun _=>True) input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(auto) ltac:(auto) ltac:(auto) Init Logic.I)).
Qed.
End Qz2d0d.

Module Qz2d0e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz1813 Qz156d Qzafe Qzc41 Qzdfe Qz1487 Qz45f Qzd Qza27 Qz2c1 Qz2be Qzb1.
Local Abbreviation account := (function_body guestFn_get_account).
Import Qz1884.
Definition header_regions (extra:word 64->N->Prop) (pl bo b:word 64) (len:N):=
extra b len \/ (b=pl /\ len=64) \/ (b=bo /\ len=72).

Lemma ordinary_header_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (header_regions extra pl bo) s.
Proof.
intros(G & Ext & Apart);split;[exact G|split].
pose proof G as(h & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
- intros hp Ptr b len [I|[[-> ->]|[-> ->]]];[exact(Ext hp Ptr b len I)| |];
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;apply Bound.
+ left;right;left;auto.
+ left;right;right;right;left;left;right;left;auto.
- intros h os fs H Bl Tr Gr item I b len c k [O|[[-> ->]|[-> ->]]] Seg.
+ exact(Apart h os fs H Bl Tr Gr item I b len c k O Seg).
+ exact(proj2(proj1 Gr item I)pl 64 c k (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) Seg).
+ apply(proj2(proj1 Gr item I)bo 72 c k);[left;right;right;right;left;left;right;left;auto|exact Seg].
Qed.

Theorem ordinary_account_header_cells input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall off,List.In off [48;56] ->gas_cell t pl off=gas_cell s pl off) /\
(forall off,List.In off [56;64] ->gas_cell t bo off=gas_cell s bo off).
Proof.
intros D start At Nib NB SB PB BO Floor EF Cell Buf Key U P L C (Fit & Cover) Name Run Cut.
pose proof(ordinary_header_layout s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=header_regions extra pl bo)in *.
assert(Q:query_owned reg addr).
{ split;[exact Fit|intros a A;destruct(Cover a A)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
assert(EFh:forall b len,reg b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len [R|[[-> ->]|[-> ->]]];[exact(EF b len R)|lia|lia]. }
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor reg nib addr rv
D At Nib ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) EFh Cell Buf Key U P Lh C Q Name Run Cut)as(_ & _ & Words).
destruct Lh as((hp & os & fs & Hp & _) & Bound & _).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold gas_cell;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2d0e.

Module Qz2d0f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz1813 Qz156d Qzafe Qzc41 Qzdfe Qz1487 Qzd Qza27 Qz2c1 Qz2be Qzb1.
Import Qz2d0e Qz1888 Qz2216 Qzd44 Qz7a6 Qz157b Qz257 Qz7a5 Qz45f Qz16b7.
Theorem admission_get_code_header_cells {F}(s t:state 64 F)rv bs pl rows n bo arr tx log buf extra:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
extra(block_key_address bs)64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+64<=w2n bo ->w2n(block_key_address bs)+64<=w2n tx ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
(forall off,List.In off [48;56] ->gas_cell t pl off=gas_cell s pl off) /\
(forall off,List.In off [56;64] ->gas_cell t bo off=gas_cell s bo off).
Proof.
intros M L Own Key PlFit KeyLow BoFit TxFit Run.
pose proof(ordinary_header_layout s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=header_regions extra pl bo)in *.
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf reg s t rv M Lh (or_introl Own) Key KeyLow TxFit Run)as(_ & Words).
destruct Lh as((hp & os & fs & Hp & _) & Bound & _).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold gas_cell;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem ordinary_blob_price_payload_words input ctxt s0 k m s t rv pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(transaction_after_fresh false)m ->
reached(transaction_after_fresh false)m blob_price_body s ->
digit_workspace_before start pl ->evaluate(blob_price_body,s)=(Some(panSem.Return rv),t) ->
forall a,w2n pl<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Path Digit Run a A.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_prefix_workspace_origin start m M (declaration_base _ _ _ D)(declared_workspace_zero _ _ D)At)
as(_ & ws & Hp & W).
assert(Name:FLOOKUP(globals s)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key workspace_key post_workspace_function(transaction_after_fresh false)=true)Path));exact W. }
apply(blob_price_high_words start s t ws rv M (reached_trans _ _ _ _ _ _ At Path)Name Run a).
specialize(Digit ws Hp);lia.
Qed.
End Qz2d0f.

Module Qz2d10.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz2d0f Qzd44 Qzd02 Qz1493 Qz1580 Qze0e.
Definition admission_header_words {F}(s t:state 64 F) pl bo:=
(forall off,List.In off [48;56] ->gas_cell t pl off=gas_cell s pl off) /\
(forall off,List.In off [56;64] ->gas_cell t bo off=gas_cell s bo off).
Lemma admission_header_words_trans {F}(s u v:state 64 F) pl bo:
admission_header_words s u pl bo ->admission_header_words u v pl bo ->admission_header_words s v pl bo.
Proof.
intros(P & B)(P' & B');split;intros off I;[exact(eq_trans(P' off I)(P off I))|exact(eq_trans(B' off I)(B off I))].
Qed.
Theorem ordinary_admission_suffix_cells input ctxt s0 k out m s t rv bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out checked_account_tail s ->
reached Qz15.entry_call start(transaction_after_fresh false)m ->reached(transaction_after_fresh false)m checked_account_tail s ->
digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->
admission_header_words s t pl bo.
Proof.
intros regions D start Out Site At Path Digit Pl BoOrder Floor Low Buf Key Order Tx L C Run.
set(watch:=fun v=>admission_header_words s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H (A & B);split;intros off I;unfold gas_cell;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Code:forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v).
{ intros u v r Visit Mu Lu Wu Cr.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Out Visit)as(owner & Bs & Sk).
pose proof Lu as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _);rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ u _ _ D Out Visit B Sk)as Bound.
assert(Own:regions(block_key_address bs)64)by(left;split;[apply active_key_region|lia]).
apply(admission_header_words_trans s u v pl bo Wu).
exact(admission_get_code_header_cells u v r bs pl rows n bo arr tx log buf regions Mu Lu Own Sk Pl ltac:(lia) Key ltac:(lia) Cr). }
assert(Price:forall (u v:state 64 HostMemory.HostMemory) r,reached checked_account_tail s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Visit Exec Lu High Wu;apply(admission_header_words_trans s u v pl bo Wu).
pose proof(ordinary_blob_price_payload_words input ctxt s0 k m u v r pl D At (reached_trans _ _ _ _ _ _ Path Visit) Digit Exec)as Keep.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia. }
destruct(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf c dir floor key
D Out Site Floor Low Buf ltac:(lia) Tx Data Code Price Run (conj L(conj C (conj (fun _ _=>eq_refl)(fun _ _=>eq_refl)))) )as(_ & _ & W).
exact W.
Qed.
End Qz2d10.

Module Qz2d11.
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
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd2d Qzd6b Qzd3c Qz2be.
Import Qzeba Qz1847.
Theorem output_nibble_before_payload input ctxt s0 k out p u pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out p u ->
input_nibble_order start pl ->exists nib,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start At Later Order;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Reach)as(bs & nib & B & Nib & Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists nib;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (path_code _ _ C _ _ Reach) Stable Full));exact Nib.
- apply Order;exact(eq_trans(eq_sym(initialized_attempt_nibble_origin input ctxt s0 k st D Reach))Nib).
Qed.
End Qz2d11.

Module Qz2d12.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz18a4 Qz18a3 Qz188a Qz19f.
Import Qz2d0e Qz2d10 Qz2d11 Qz1847.
Theorem ordinary_second_account_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage bound /\
(input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->
admission_header_words p bound pl bo).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Above Empty.
destruct ProofBatch0076.Qz18a4.shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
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
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze0d.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & _).
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee)as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros Ord Sp Pl Bo.
destruct(output_nibble_before_payload input ctxt s0 k out _ en pl D Out Here Ord)as(nib2 & N2 & Nb).
rewrite Nib in N2;injection N2 as <-.
pose proof(ordinary_account_header_cells input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D
(reached_trans _ _ _ _ _ _ Out Here) Nib Nb Sp ltac:(lia) Bo ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia))as Cells.
change(admission_header_words p z pl bo);apply(admission_header_words_trans p en z pl bo);[|exact Cells].
change(admission_header_words p s pl bo);split;intros off I;unfold gas_cell;rewrite(f_equal fst Data:memory s=memory p);reflexivity.
Qed.
End Qz2d12.

Module Qz2d13.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.

Import Qz183a Qz1839 Qz150a Qza0c.

Import Qz1813 Qze0e Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzd5 Qzafb Qz1578.
Import panLang.
Import Qzd Qz9a8 Qz9a9 Qz80b.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1888 Qz188a Qz1889 Qz19f.
Section CodeStorage.
Variable storage:word 64.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma code_mark_storage (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
storage_root_cells tx storage s ->storage_root_cells tx storage t.
Proof.
intros M Layout Own Bound Addr Run (Sl & Rt).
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
assert(SlE:gas_cell en tx 32=Word storage)by(change(gas_cell(state_frame en)tx 32=Word storage);rewrite Entry;exact Sl).
destruct(ordinary_storage_root_set bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le Member Se Me T K V Fit Query Body storage SlE ltac:(discriminate))as(Sf & Root).
change(storage_root_cells tx storage(state_frame t));rewrite Exit;split;[exact Sf|].
change(gas_cell fin storage 56=Word(n2w 0));rewrite Root;change(gas_cell(state_frame en)storage 56=Word(n2w 0));rewrite Entry;exact Rt.
Qed.
Theorem code_lookup_storage (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
w2n tx+72<=w2n storage -> storage_root_cells tx storage s ->storage_root_cells tx storage t.
Proof.
intros M Layout Own Key Low Bound Run Above E.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory t=memory s);exact E.
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof Layout as((hp & _ & _ & H & _) & _).
pose proof(storage_root_above bs pl rows n bo arr tx log buf storage extra s u hp (w2n tx) Layout H (N.le_refl _) Above E
(fun x Lo _=>Around x (or_intror (ltac:(lia):w2n addr+52<=w2n x))))as Eu.
pose proof(code_mark_storage u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark Eu)as Em.
unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Final:memory t=memory mid);exact Em.
Qed.
End CodeStorage.
End Qz2d13.

Module Qz2d14.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Import Qz1895 Qz18a0 Qz188a Qz18a3 Qz2d13 Qze0e Qz1580 Qz1888 Qz189f Qz19f Qz1493 Qz2be Qz9af Qzd02.
Local Example first_check_lookup:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_check_storage input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key storage rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage t.
Proof.
intros regions D start U P Out Site Run Cut SB Order KeyFit Fl Tx Buf Low Fit Q Sender Layout Scan Above Empty.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qze0d.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qze0d.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage seen);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory seen=memory s);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Get ltac:(cbn in Time;lia)
ltac:(lia) Above Ee)as Em.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm & Cm & _).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
assert(DataWatch:forall u v:state 64 HostMemory.HostMemory,memory v=memory u ->storage_root_cells tx storage u ->storage_root_cells tx storage v).
{ intros u v Mem E;unfold storage_root_cells,root_known_empty,gas_cell;rewrite Mem;exact E. }
assert(CodeWatch:forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->storage_root_cells tx storage u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->storage_root_cells tx storage v).
{ intros u v r Visit Mu Lu Eu CodeRun.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Out Visit)as(block & Global & Key).
pose proof Lu as((_ & _ & _ & _ & _ & _ & _ & _ & BlockName & _) & _);rewrite BlockName in Global;injection Global as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ u _ _ D Out Visit BlockName Key)as Ord.
assert(Own:regions(block_key_address bs)64)by(left;split;[apply active_key_region|lia]).
exact(code_lookup_storage storage bs pl rows n bo arr tx log buf regions u v r Mu Lu Own
Key ltac:(lia) ltac:(lia) CodeRun Above Eu). }
assert(PriceWatch:forall u v:state 64 HostMemory.HostMemory,ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->storage_root_cells tx storage u ->storage_root_cells tx storage v).
{ intros u v Lu High Eu;pose proof Lu as((h & _ & _ & H & _) & _).
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions u v h Lu H ltac:(lia) Above Eu (fun a L _=>High a L)). }
destruct(ordinary_admission_suffix_observed (storage_root_cells tx storage) input ctxt s0 k out q last rv bs pl rows n bo arr tx log buf c dir floor key
D Out (reached_trans _ _ _ _ _ _ Site Next) ltac:(lia) Low Buf KeyFit Tx DataWatch CodeWatch PriceWatch Rest (conj Lm(conj Cq Em)))as(Lt & Ct & Et).
pose proof(eq_trans Fm Exit)as Frame.
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame t));rewrite Frame;exact Lt|].
split;[exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Frame Ct)|].
change(storage_root_cells tx storage(state_frame t));rewrite Frame;exact Et.
Qed.
End Qz2d14.

Module Qz2d15.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Import Qz1895 Qz18a0 Qz188a Qz18a3 Qz2d13 Qze0e Qz1580 Qz1888 Qz189f Qz19f Qz1493 Qz2be Qz9af Qzd02.
Local Example first_check_lookup:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz2d0e Qz2d10 Qz2d11 Qz1847 Qzd44.
Theorem ordinary_check_header_cells input ctxt s0 k out m s t lower bs pl rows n bo arr tx log buf c dir floor key rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
reached Qz15.entry_call start(transaction_after_fresh false)m ->reached(transaction_after_fresh false)m check s ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n(block_key_address bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
admission_header_words s t pl bo.
Proof.
intros regions D start U P Out Site Run Cut AtM FromM Digit NOrder Sponge Pl Bo KeyFit Order Fl Tx Buf Low Fit Q Sender Layout Scan.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(output_nibble_before_payload input ctxt s0 k out _ seen pl D Out (reached_trans _ _ _ _ _ _ Site Seen) NOrder)as(nib & Nib & Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qze0d.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qze0d.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).

assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(ordinary_account_header_cells input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo Sponge ltac:(lia) Bo ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as Head.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm & Cm & _).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
pose proof(ordinary_admission_suffix_cells input ctxt s0 k out m q last rv bs pl rows n bo arr tx log buf c dir floor key
D Out (reached_trans _ _ _ _ _ _ Site Next) AtM (reached_trans _ _ _ _ _ _ FromM Next) Digit Pl Bo ltac:(lia) Low Buf KeyFit Order Tx Lm Cq Rest)as Tail.
pose proof(eq_trans Fm Exit)as Frame.
change(admission_header_words s (state_frame t) pl bo);rewrite Frame.
apply(admission_header_words_trans s q last pl bo);[|exact Tail].
change(admission_header_words s mid pl bo).
apply(admission_header_words_trans s en mid pl bo);[|exact Head].
change(admission_header_words s seen pl bo);split;intros off I;unfold gas_cell;rewrite(f_equal fst Data:memory seen=memory s);reflexivity.
Qed.
End Qz2d15.

Module Qz2d16.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz2211 Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz188a Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz2d0c Qz2d0e Qz2d10 Qz2d11 Qz1847.
Theorem ordinary_sender_edit_header_cells input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
admission_header_words s t pl bo.
Proof.
intros regions D start U P Out Price Site Bo Journal NOrder Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(ordinary_header_layout s bs pl rows n bo arr tx log buf regions Layout)as Lh.
set(reg:=header_regions regions pl bo)in *.
assert(Qh:query_owned reg key).
{ destruct Q as(F & Cover);split;[exact F|intros a W;destruct(Cover a W)as(b & len & R & In);exists b,len;exact(conj(or_introl R)In)]. }
assert(EF:forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,reg b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros en nib At Nib NB b len R;destruct(output_nibble_before_payload input ctxt s0 k out _ en pl D Out At NOrder)as(other & Name & Bound).
rewrite Nib in Name;injection Name as <-. destruct R as[[[_ Hi]|[-> ->]]|[[-> ->]|[-> ->]]];lia. }
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage reg
D U P Out Price Site Bo Journal EF ltac:(lia) Bs Arr Floor Tx Cell Buf Code Fit Qh Addr Lh Scan Above Empty Run Cut)
as(_ & LogStart & LogEnd & W).
destruct Lh as((hp & os & fs & Hp & _) & Bound & _).
assert(Preg:reg pl 64)by(right;left;auto).
assert(Breg:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Preg)as Pfit;pose proof(Bound hp Hp bo 72 Breg)as Bfit.
split;intros off I;unfold gas_cell;[apply(W pl 64 _ Preg)|apply(W bo 72 _ Breg)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2d16.

Module Qz2d17.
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
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz2d0c Qz18a4 Qz185a Qz10c0 Qz1038 Qz953 Qz188a Qz189f Qz2211.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Import Qz2d0d Qz2d16 Qz2d10 Qz2d0f Qzd44 Qz1847.
Theorem ordinary_edits_header_cells input ctxt s0 k out m price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached Qz15.entry_call start(transaction_after_fresh false)m ->reached(transaction_after_fresh false)m admission_binding price ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->admission_header_words s e pl bo.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J AtM FromM Digit Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
set(watch:=fun v=>admission_header_words s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H (A & B);split;intros off I;unfold gas_cell;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Edit:forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v).
{ intros balance u v r R Journal Name (L & Scan & Empty) Exec Time W.
apply(admission_header_words_trans s u v pl bo W).
exact(ordinary_sender_edit_header_cells input ctxt s0 k out price u v lower balance r bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price R Bo Journal Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec Time). }
assert(Blob:forall u v r,reached admission_binding price blob_price_body u ->evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->
watch u ->watch v).
{ intros u v r R Exec W;apply(admission_header_words_trans s u v pl bo W).
pose proof(ordinary_blob_price_payload_words input ctxt s0 k m u v r pl D AtM (reached_trans _ _ _ _ _ _ FromM R) Digit Exec)as Keep.
destruct Init as(((hp & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
pose proof(Bnd bo 72 ltac:(left;right;right;right;left;left;right;left;auto))as Bound.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exact(proj2(ordinary_edits_observed watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Path Cut Bo J ltac:(lia) Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Data Edit Blob Init
(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
Qed.
End Qz2d17.

Module Qz2d18.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz18a1 Qz2d0d Qz2d12 Qz2d14 Qz188a Qz2226.
Import Qz2d10 Qz2d15 Qz2d17 Qz1847 Qzd44.
Theorem ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->inv e /\
(forall m,reached Qz15.entry_call start(transaction_after_fresh false)m ->reached(transaction_after_fresh false)m admission_binding p ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->admission_header_words p e pl bo).
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above (Lp & Cp & Ep).
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Qz18a1.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qz18a1.check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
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
destruct(ordinary_second_account_observed input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out (reached_trans _ _ _ _ _ _ Site Re) Tail Cut SB ltac:(lia) ltac:(lia) Floor Tx Low Buf Fit Q Sb Lz Cb Above Ez)
as(q & Seen & Way & Send & Lq & Cq & Eq & QWords).
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(Jp & _);rewrite J in Jp;injection Jp as <-.
split.
- exact(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out Site Second Way Cut Bo (proj1(Names _ _ Second)) SB Bs Arr Floor Tx Low Buf ltac:(lia) Fit Q Send Above (conj Lq(conj Cq Eq))).
- intros m Rm From Digit Nb Sp Pl Kfit Gap.
assert(AtEn:reached admission_binding p check en)
by(eapply reached_child;[apply reached_root|eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick))]).
pose proof(ordinary_check_header_cells input ctxt s0 k out m en z lower bs pl rows n bo arr tx log buf c dir floor key value
D U P Out Here Run ltac:(lia) Rm (reached_trans _ _ _ _ _ _ From AtEn) Digit Nb Sp Pl Bs Kfit Gap Floor Tx Buf Low Fit Q Se Lp Ce)as Checked.
apply(admission_header_words_trans p q e pl bo).
+ apply(admission_header_words_trans p bound q pl bo);[exact Checked|exact(QWords Nb Sp Pl Bs)].
+ exact(ordinary_edits_header_cells input ctxt s0 k out m p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out Site Second Way Cut Bo (proj1(Names _ _ Second)) Rm From Digit Nb Sp Pl Bs Arr Floor Tx Low Buf ltac:(lia) Fit Q Send Above
(conj Lq(conj Cq Eq))).
Qed.
End Qz2d18.

Module Qz2d19.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188c Qzd86 Qz9ca Qz19f Qz9ab.
Theorem ordinary_sender_allocation_storage {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
exists storage,gas_cell alloc tx 32=Word storage /\ root_known_empty alloc storage /\
w2n tx+72<=w2n storage /\ forall hp,heap_ptr_at m hp ->w2n storage+88<=w2n hp.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap Site Fresh.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words).
split;[exact G|split;[exact C|]].
destruct(fresh_record_geometry start pre m M B Site Fresh)as(base & h & Low & Step & Ts & Hp & Al & Size & Tables).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);rewrite T in Ts;injection Ts as <-.
set(row:=Build_record_table 32 20 24 8).
assert(I:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(ordered_row_member _ _ _ _ _ row I Tables)as(storage & stop & After & ((_ & Sl) & Room & ks & ns & ord & half & Layout & Head & Root & Rest) & End).
rewrite Step in After. exists storage;unfold root_known_empty,gas_cell.
split;[rewrite(Words h _ Hp);[exact Sl|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]|].
split;[rewrite(Words h _ Hp);[exact Root|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]|].
split;[exact After|intros hp H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-;lia].
Qed.
End Qz2d19.

Module Qz2d1a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Import Qz1890 Qz2d19 Qzd86 Qz19f Qz9ab.
Theorem ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
exists key storage,let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
gas_cell p tx 32=Word storage /\root_known_empty p storage /\w2n tx+72<=w2n storage.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Hp & Sender & Transfer).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(ordinary_sender_allocation_storage start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M (declaration_base _ _ _ D) U P At Head ltac:(lia) Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap Site Fresh)
as(G & C & storage & Sl & Rt & Order & _).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((h & sk & hdr & tab & _ & _ & _ & Ord & _) & _);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia) G C)as(Fit & Q & L & Sc & Words).
destruct G as(h & os & fs & H & Al & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & Uq & Gr & B).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell alloc tx 32=Word(table_address q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span alloc key q (table_address q) 88 (proj1(proj1 Gr q I)) ltac:(left;auto))as(_ & Bound).
rewrite <-Addr in Bound.
exists key,storage;cbv zeta;refine(conj Sender(conj Fit(conj Q(conj L(conj Sc(conj _ (conj _ Order))))))).
- unfold gas_cell;rewrite Words;[exact Sl|rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia].
- unfold root_known_empty,gas_cell;rewrite Words;[exact Rt|rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia].
Qed.
End Qz2d1a.

Module Qz2d1b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz248 Qz157f Qz1862 Qz150d Qz1db.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz9ab Qz157b Qz1837 Qz188f Qz1756 Qz1755.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Lemma ordinary_request_same_headers {F}(s t:state 64 F)bs pl rows n bo arr cells c:
transaction_request_invariant bo arr pl rows n bs cells s ->transaction_request_invariant bo arr pl rows n bs cells t ->
cells c ->admission_header_words s t pl bo.
Proof.
intros ((h & sk & block & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _) & Cats)
((h' & sk' & block' & tab' & _ & _ & _ & _ & (_ & _ & _ & Fields') & _) & Cats') I.
destruct(Cats c I)as((_ & _ & _ & _ & _ & H48 & H56) & _).
destruct(Cats' c I)as((_ & _ & _ & _ & _ & H48' & H56') & _).
split;intros off E;cbn[List.In]in E;destruct E as[<-|[<-|[]]].
- exact(eq_trans H48'(eq_sym H48)).
- exact(eq_trans H56'(eq_sym H56)).
- exact(eq_trans(proj2(proj2(Fields' 56 arr(or_introl eq_refl))))(eq_sym(proj2(proj2(Fields 56 arr(or_introl eq_refl)))))).
- exact(eq_trans(proj2(proj2(Fields' 64 (n2w 0)(or_intror(or_introl eq_refl)))))(eq_sym(proj2(proj2(Fields 64 (n2w 0)(or_intror(or_introl eq_refl))))))).
Qed.

Import Qzb4d.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2d1b.

Module Qz2d1c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz248 Qz157f Qz1862 Qz150d Qz1db.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz9ab Qz157b Qz1837 Qz188f Qz1756 Qz1755.
Import Qz15ae Qz15ad Qzd39 Qz432 Qzd71 Qzd02 Qz84f Qzd6c Qz13fa Qzd69 Qz1bd Qz1583.
Theorem ordinary_catalog_from_environment_cells {F}(pre e:state 64 F) p bs pl rows n bo arr tx log buf c dir floor:
mapped pre ->reached tx_body pre p e ->installed_key_address e ->
request_output_state pre bo arr(n2w 0) ->prior_withdrawal_catalog pre bo arr pl rows n bs c ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor ->
(forall off,List.In off [48;56] ->gas_cell e pl off=gas_cell pre pl off) ->
(forall off,List.In off [56;64] ->gas_cell e bo off=gas_cell pre bo off) ->
request_output_state e bo arr(n2w 0) /\prior_withdrawal_catalog e bo arr pl rows n bs c.
Proof.
intros M Path (owner & Owner & Key) Out (Payload & (idx & Journal) & Ix & h0 & d0 & parts & records & zones & buf0 & floor0 &
_ & _ & _ & _ & _ & KeyEnd & _) J Buf Al Lo Hi Floor Group Scan PlCells BoCells.
destruct Payload as(B0 & PlLow & PlHigh & RowsLow & RowsHigh & P48 & P56).
pose proof Group as(h & os & fs & Hp & _ & Limit & _ & TxFit & Bs & _);rewrite Bs in Owner;injection Owner as <-.
destruct Journal as(hp & sk & actual & block & old & _ & K0 & J0 & Cap0 & Low & Before & End & Gap & _ & Bl).
rewrite J in J0;injection J0 as <-.
destruct Bl as(Bb & _ & Sponge & _ & _ & Sep & _);rewrite B0 in Bb;injection Bb as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & SkClosed & _).
assert(Ksame:FLOOKUP(globals e)sk_key=FLOOKUP(globals pre)sk_key)
by(exact(proj2(reached_keeps_key _ _ SkClosed _ _ _ _ (proj1 M)(eq_refl:keeps_key sk_key after_init_name tx_body=true)Path))).
rewrite Key,K0 in Ksame;injection Ksame as <-.
destruct journal_globals_fixed as((_ & Jclosed) & (_ & Cclosed)).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))
by(rewrite(proj2(reached_keeps_key _ _ Jclosed _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true)Path));exact J).
assert(Ce:FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite(proj2(reached_keeps_key _ _ Cclosed _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "journal_cap")after_init_name tx_body=true)Path));exact Cap0).
assert(Be:FLOOKUP(globals e)(strlit "bal_key_buf")=Some(ValWord buf))
by(change(FLOOKUP(globals e)builder_key=Some(ValWord buf));rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ (proj1 M)(eq_refl:keeps_key builder_key after_builder_name tx_body=true)Path));exact Buf).
destruct Out as(_hp & _sk & _block & _tab & _ & _ & _ & _ & (Bo & BoFit & _ & Fields) & _).
assert(Fe:output_fields e bo(w2n arr+128)[(56,arr);(64,n2w 0)]).
{ split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true)Path));exact Bo|].
split;[exact BoFit|split;[exists h;exact(conj Hp(conj (ltac:(lia):w2n arr+128<=w2n h) Limit))|]].
intros off v I;destruct(Fields off v I)as(Small & Dom & Sl);split;[exact Small|split].
- rewrite(proj2(path_mapped _ _ _ _ M Path)),<-(proj2 M);exact Dom.
- rewrite BoCells;[exact Sl|destruct I as[E|[E|[]]];injection E as <- <-;cbn[List.In];tauto]. }
destruct(active_group_journal_read_layout e bs pl rows n bo arr tx log buf h Group Hp Sponge Sep)as(tab & R).
assert(JournalE:journal_output_state e bo arr(n2w 0)).
{ exists h,(block_key_address bs),log,bs,tab;exact(conj Hp(conj Key(conj Je(conj Ce(conj Low(conj Before(conj End(conj Gap(conj Fe R))))))))). }
split;[exact(journal_output_forget _ _ _ _ JournalE)|].
unshelve refine(scan_recovers_prior_withdrawal_catalog e bs pl rows n bo arr tx log buf c dir floor Group Scan _ (ex_intro _ _ JournalE)
Je Be Al Lo Hi Floor KeyEnd).
exact(conj Bs(conj PlLow(conj PlHigh(conj RowsLow(conj RowsHigh(conj (eq_trans(PlCells 48 (or_introl eq_refl)) P48)
(eq_trans(PlCells 56 (or_intror(or_introl eq_refl))) P56))))))).
Qed.
End Qz2d1c.

Module Qz2d1d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qzdaa Qz2e3 Qz24e Qz7ce.
Import Qz1757 Qz1837 Qz5f6 Qz17f3.
Section EnvironmentStage.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).


End EnvironmentStage.
End Qz2d1d.

Module Qz2d1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz13fc Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzd71 Qzc9d Qzca8 Qz3ce Qz1d0 Qz1a0 Qz96 Qz45f Qz30c Qz7ca Qza0 Qz9d9 Qz9d Qz45e Qz1e Qz15 Qzf Qzd Qz1dd Qz2ef Qz7cd Qz9b Qzaf Qz957 Qz257 Qz84f Qzd39 Qz432 Qzd16 Qza07 Qzd0b.
Open Scope N_scope.

Import Qz819 Qzc4 Qz12c Qz150d Qz17f6 Qz17f7.

Import Qz17f8 Qz1d4 Qz1006 Qz1755 Qz17fa Qzfff Qz78e.

Import Qz17fc Qzd16 Qza07 Qzd6a.
Import Qz17fb Qzc42 Qza0c Qza12 Qz1457 Qz1448 Qzd78 Qzd7e Qz848 Qzc45 Qz84d Qz1509 Qz13fc.
Import Qz17fd Qzd7b Qz145a Qzf0f Qz14ff.
Import Qz17fe Qz180e.
Import Qz1861 Qz1459 Qz150a Qz849.
Import Qz1874 Qz15ad.
Theorem catalog_table_header_floor {F}(s:state 64 F)bs pl rows n bo arr c:
prior_withdrawal_catalog s bo arr pl rows n bs c ->block_header_floor s bs (w2n bs+80).
Proof.
intros(_ & _ & (hp & log & buf & items & idx & _ & _ & _ & _ & _ & _ & Repr & Gr & _) & _) row tab I Slot.
destruct(find_represented_catalog_row s bs _ _ row Repr I)as(item & Member & (_ & Eq) & _).
rewrite Slot in Eq;injection Eq as ->.
destruct(proj1 Gr item Member)as((Base & _) & Apart).
assert(Sep:segment_apart(n2w 88)(w2n bs+80-88)(table_address item)88).
{ apply Apart;[unfold buffer_block_regions,withdrawal_block_regions;do 5 right;auto|left;auto]. }
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
End Qz2d1e.

Module Qz2d1f.
Import Base Classical.
Import List.
Import ListNotations.
Import words.
Import panSem.
Import Qz150d Qz84d Qz18b2 Qz19c0 Qz2d1e Qz1874 Qz1866 Qz17f7 Qz145a Qza12 Qzc42 Qzc45 Qzd75 Qz1448 Qz9d9 Qz1755 Qz1839 Qz819 Qz1a0 Qz1d0 Qz9b Qz45e.
Open Scope N_scope.

Theorem warming_block_rows {F}(e site:state 64 F)bs pl rows n bo arr ws prop:
prior_withdrawal_catalog e bo arr pl rows n bs ws ->w2n sponge_frontier<=w2n bs ->
warming_state_frame e site ->
(forall h a,heap_ptr_at e h ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->
represented_rows e bs prop ->represented_rows site bs prop.
Proof.
intros Cat Low ((hp & top & He & Ht & Cap) & Reach & Dom & Byte & Globals) Words Sep.
pose proof(catalog_table_header_floor e bs pl rows n bo arr ws Cat)as Floor.
destruct Cat as(_ & _ & (h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _) & _).
unfold heap_ptr_at in Ptr,He;rewrite He in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(Bt:List.Forall2(represents_block_row site bs)(block_rows++[account_index_table])items).
{ refine(ProofBatch0074.Qz17f7.append_block_slots e site bs hp items ltac:(lia) Dom _ Bind).
intros a [Lo Hi];apply(Words hp a He);lia. }
assert(G:instance_group site hp(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame e site hp hp _ items Group (N.le_refl _) Dom Byte).
intros item b len a I Seg [Left Right].
pose proof(instance_span e hp item b len (proj1(proj1 Group item I)) Seg)as Span.
pose proof(bound_row_header e bs _ _ _ Bind Floor item I)as TableFloor.
apply(Words hp a He);lia. }
intros last xs Slots Ready.
assert(E:xs=items)by(exact(bound_instance_list_unique site last hp bs _ xs items Slots Bt Ready (fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind (fun q I=>proj1(proj1 Group q I))).
Qed.
End Qz2d1f.

Module Qz2d20.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1868 Qzd7f Qz1839 Qz183a Qzd8c Qzd80 Qz819 Qza12 Qzd78 Qz89e Qzc45 Qzd77 Qzd7d Qzd79 Qz1a0 Qzc42 Qz1506 Qzdfc Qzd75 Qz96 Qz84d Qz9b Qz848.
Open Scope N_scope.

Import Qz174d Qz145a Qza01 Qz19bb Qza0c Qz81e Qz1869.
Import List.
Import ListNotations.

Definition environment_table_interval {F}(s:state 64 F)bs arr:=
forall tx hp old fresh owns,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
receipt_separated_items(block_key_address bs)arr(old++fresh).

Theorem layout_environment_interval {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:
ordinary_mark_layout bs pl rows n bo arr ts log buf reg s ->
reg(block_key_address bs)(w2n bo-w2n(block_key_address bs)) ->
reg bo(receipt_region_size bo arr) ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
environment_table_interval s bs arr.
Proof.
intros ((h & old & fresh & Ptr & A & Cap & Bs & Ts & B & T & Bl & Tr & ND & Gr & Bounds) & Fit & Apart) Gap Rec Lo Hi
tx top xs ys owns Named Bslots Tslots Group.
rewrite T in Named;injection Named as <-.
destruct(record_groups_agree s h top bs ts _ _ old fresh xs ys _ _ Bl Tr Gr Bslots Tslots Group)as(<- & <-).
intros item I b len Seg.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Gap Seg)as G.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Rec Seg)as R.
assert(Pos:0<len).
{ destruct(proj1(proj1 Gr item I))as(_ & _ & St & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];lia. }
unfold segment_apart,receipt_region_size in *;lia.
Qed.

Theorem warmed_interval_from_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf fence base:
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
(forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh)) ->heap_ptr_at e fence ->
88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
forall msg first,warmed_message_tables site msg fence first ->
message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)base arr) /\cold_message_rows site bs tx fence.
Proof.
intros Group Gap Fence Lo A B Dom Byte Bs Ts Older msg first
(top & warm & Top & Al & Lim & Room & Before & End & Rows & Pair & Distinct & Low).
exact(own_warmed_interval_with_rows e site bs pl rows n bo arr tx log buf msg fence first top warm base Group Gap
Fence Top Al Lim Lo A B Room Before End Dom Byte Bs Ts Older Rows Pair Distinct Low).
Qed.

Definition environment_protects_interval {F}(e:state 64 F)bs pl rows n bo arr base:=
forall tx log buf,active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh).

Lemma lowered_interval_protected {F}(e:state 64 F)bs pl rows n bo arr:
environment_table_interval e bs arr ->environment_protects_interval e bs pl rows n bo arr(block_key_address bs).
Proof.
intros Gap tx log buf (h & old & fresh & H & _ & _ & _ & _ & _ & Name & _) hp xs ys Bl Tr G.
exact(Gap tx hp xs ys _ Name Bl Tr G).
Qed.
End Qz2d20.

Module Qz2d21.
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
Import Qz157b Qz16e6 Qz45e Qz428 Qz45d.
Import Qz5f6 Qz1875 Qz187e Qz187d Qz186a Qz1873 Qz1a0 Qz819 Qz1880 Qz174e Qz17ff Qz17f3 Qz1755 Qze0d Qz1db Qz1810 Qz1758 Qz1837 Qz1d1 Qz24e Qz197 Qz1874 Qzaf Qz7ca.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab).

Definition warming_key_count {F}(a:state 64 F):=exists k,has_word a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a /\warming_listed_rows a.

Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)).

Example ordinary_message_cuts:
first_before mark_msg process_message_binding(transaction_after_fresh false)=Some msg_node /\
first_before environment_mark mark_msg(transaction_after_fresh false)=Some environment_allocation.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1881 Qz1865 Qz17fe Qz5f7 Qz1882.
Import Qz18a5 Qzb1b Qz257 Qz150d.
Import Qz1869 Qz18b1.
Import Qz18b2 Qz18b0 Qzdde Qz12c Qz96.
Import Parameters.

Definition creation_count_source {F}(e:state 64 F) lower:=
forall a,caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
(forall tx,has_word e(strlit "tx")tx ->gas_cell e tx 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\
(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0).

Theorem warmed_creation_environment {F}(e site:state 64 F) msg first fence:
heap_ptr_at e fence ->warmed_message_tables site msg fence first ->
warmed_recipient site msg(environment_recipient_value e) ->gas_cell site msg 24=Word(n2w 0) ->
warming_origin e site msg ->
(forall a,caller_path mark_msg msg_node a environment_allocation e ->clock site<=clock a ->
(forall tx,has_word e(strlit "tx")tx ->gas_cell e tx 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\
(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0)) ->
(forall a u,caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a msg ->
(forall h,heap_ptr_at e h ->w2n h<=w2n msg) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n msg ->memory u y=memory a y) ->
creation_lookup_word u (clock site)(fence+n2w 152)%w) ->
empty_message site msg fence.
Proof.
intros Hp (top & warm & _ & _ & High & _ & Fit & End & _)
(key & K & _ & _ & Value) Zero
(a & Path & Visit & M & Ha & Limit & Order & Header & Older & _) Count Read.
rewrite Zero in K;injection K as <-.
destruct(Count a Path (path_clock_bound _ _ _ _ Visit) Value)
as(te & Hte & Floor & Named & Below & Z).
unfold heap_ptr_at in Hte,Hp;rewrite Hp in Hte;injection Hte as <-.
specialize(Below msg Ha).
assert(Cap:w2n msg+176<=scratchStart).
{ change(w2n top<=2952790016)in High;change(w2n msg+176<=2952790016);lia. }
split;[exact Cap|split;[exact Below|split]].
- apply(Header 8 (Word fence) ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(warm_binding_message_fields a sn s1 msg tab M Ha Limit At Edge Htab) fence Named).
- unfold gas_cell in *;apply eq_trans with (memory a (fence+n2w 152)%w);[|exact Z].
apply Older;[rewrite frame_slot_offset|rewrite frame_slot_offset|intros u R Send Mem;exact(Read a u Path Ha Order R Send Mem)];
change(dimword 64)with 18446744073709551616 in *;change scratchStart with 2952790016 in *;lia.
Qed.
End Qz2d21.

Module Qz2d22.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1868 Qzd7f Qz1839 Qz183a Qzd8c Qzd80 Qz819 Qza12 Qzd78 Qz89e Qzc45 Qzd77 Qzd7d Qzd79 Qz1a0 Qzc42 Qz1506 Qzdfc Qzd75 Qz96 Qz84d Qz9b Qz848.
Open Scope N_scope.

Import Qz1869.

Theorem own_warmed_regions_with_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm (extra:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,heap_ptr_at e hp ->
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall r,List.In r(old++fresh) ->apart_from extra r) ->heap_ptr_at e fence ->
heap_ptr_at site top ->aligned 3 top ->w2n top<=w2n heap_limit ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n fence) ->
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
List.Forall2(represents_block_row site msg)message_access_rows warm ->
instance_group site top(fun _ _=>False)warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
message_tables_owning site bs tx msg fence first
(fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/extra b len) /\ cold_message_rows site bs tx fence.
Proof.
intros builder (h & old & fresh & H & A & L & Before & End & B & T & Bl & Tr & ND & G & Bounds)
Gap Fence Top Al Hi Extra Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap h old fresh H Bl Tr G)as Separated.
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
set(extended:=fun b len=>reg b len \/extra b len).
assert(Range:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len [I|I];[exact(Bounds b len I)|exact(Extra b len I)]. }
assert(Protected:instance_group site h extended(old++fresh)).
{ split;[|exact(proj2 Old)];intros item I;split;[exact(proj1(proj1 Old item I))|].
intros b len d size [Reg|Ex] Seg;[exact(proj2(proj1 Old item I) b len d size Reg Seg)|exact(Separated item I b len d size Ex Seg)]. }
destruct(join_warmed_groups site h first top extended(old++fresh) warm
Protected ND (fun b len O=>proj2(proj2(Range b len O)))
ltac:(lia) ltac:(lia) Warm Unique Low)as(Full & Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R & Apart);split;[exact R|].
intros b len d size [[O|New]|Rec] Sg;apply(Apart b len d size);try exact Sg;unfold add_interval,extended;tauto.
- intros b len [[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len (or_intror Rec))];try lia.
Qed.
End Qz2d22.

Module Qz2d23.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1868 Qzd7f Qz1839 Qz183a Qzd8c Qzd80 Qz819 Qza12 Qzd78 Qz89e Qzc45 Qzd77 Qzd7d Qzd79 Qz1a0 Qzc42 Qz1506 Qzdfc Qzd75 Qz96 Qz84d Qz9b Qz848.
Open Scope N_scope.

Import Qz174d Qz1869 Qz2d22.

Theorem warmed_admission_regions {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra e ->heap_ptr_at e fence ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
warmed_message_tables site msg fence first ->
message_tables_owning site bs tx msg fence first
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len)
/\cold_message_rows site bs tx fence.
Proof.
intros (Group & Bounds & Sep) Fence D B Bs Ts Keep
(top & warm & Top & Al & Max & Start & Msg & Fit & Bind & Warm & Unique & Low).
exact(own_warmed_regions_with_rows e site bs pl rows n bo arr tx log buf msg fence first top warm extra Group Sep
Fence Top Al Max (Bounds fence Fence) Start Msg Fit D B Bs Ts Keep Bind Warm Unique Low).
Qed.

Import Qz18b2 Qz18b0 Qz186a Qz18a5 Qzb Qzb4d Qz12c Qz96 Qz81c.

Theorem warmed_admission_sender {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra sender:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra e ->heap_ptr_at e fence ->
has_word e(strlit "sender")sender ->owned_query 20 extra sender ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
warmed_message_tables site msg fence first ->warming_origin e site msg ->
let regions:=fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len in
gas_cell site msg 16=Word sender /\owned_query 20 regions sender /\message_tables_owning site bs tx msg fence first regions.
Proof.
intros Layout Fence Sender (Fit & Cover) D B Bs Ts Keep Tables
(a & Path & _ & M & Ha & Limit & _ & Header & _) regions.
split.
- refine(warmed_sender_word a site msg sender M Ha Limit _ Header).
unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path(proj1(proj2 environment_sender_slots)));exact Sender.
- split;[split;[exact Fit|intros w W;destruct(Cover w W)as(b & len & R & C);exists b,len;exact(conj(or_intror R)C)]|].
exact(proj1(warmed_admission_regions e site bs pl rows n bo arr tx log buf msg fence first extra Layout Fence D B Bs Ts Keep Tables)).
Qed.
End Qz2d23.

Module Qz2d24.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz150d Qz157a Qz1564 Qz9ab Qzd7f Qzd77 Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qza14 Qzb1 Qz1a0 Qz2c1.
Import Qz157b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* returning_transaction_catalog_after_fresh_with_journal without the current transaction's return:
   only the fresh call and a clock floor after it are needed. *)
Theorem fresh_transaction_catalog_with_journal {F}(start s mid:state 64 F)system lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(transaction_with_catalog system)s ->
evaluate(Qz9ab.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P At Fresh Clock C CellOrder.
rewrite checked_transaction_fresh_prefix in At|-*.
assert(Site:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf))))))).
Qed.
End Qz2d24.

Module Qz2d25.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz150d Qz157a Qz1564 Qz9ab Qzd7f Qzd77 Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qza14 Qzb1 Qz1a0 Qz2c1.
Import Qz157b.
Import Qz2d1b Qz1756 Qz2d24.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.

(* ordinary_fresh_invariant without the current transaction's return. *)
Theorem ordinary_fresh_invariant_reach {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(s mid:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body s ->evaluate(Qz9ab.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->transaction_request_invariant bo arr pl rows n bs cells s ->
transaction_request_invariant bo arr pl rows n bs cells mid /\ordinary_fresh_tables bo arr pl rows n bs cells mid.
Proof.
intros M B U P At Fresh Time(c0 & H0)Low(Out & Cat).
assert(At2:reached Qz15.entry_call start(Seq Qz9ab.fresh_tx_call(transaction_after_fresh false))s)by exact At.
assert(Site:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)by(eapply reached_child;[exact At2|apply seq_left_run]).
pose proof(Cat c0 H0)as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & Klo & Before & End & _) & _).
assert(Bo:88<=w2n bo)by lia.
pose proof(fresh_transaction_request_output start s mid lower bo arr (n2w 0) M B Site U P
ltac:(pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fresh Bo Out)as OutM.
split.
- split;[exact OutM|intros c H;exact(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs c M B U P Time Site Fresh(Cat c H))].
- intros c H.
destruct(fresh_transaction_catalog_with_journal start s mid false lower bo arr pl rows n bs c M B U P At Fresh Time(Cat c H)(Low c H))
as(tx & log0 & buf & dir & floor & _ & _ & _ & Fl & Buf & Al & Tx & Group & Scan & _).
exists tx,log0,buf,dir,floor;auto 8.
Qed.

(* ordinary_transaction_environment_named without the current transaction's return. *)
Theorem ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e /\
has_word e(strlit "sender")key /\
(digit_workspace_before start pl ->input_nibble_order start pl ->admission_header_words pre e pl bo).
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz15.entry_call start Qz9ab.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct Qz2d04.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site
Tail Cut BoP Jp ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Code Fit Q Sender Order (conj L(conj Cs(conj Sl Rt))))
as((Le & Ce & Ee) & Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
do 12 (split;[assumption|]).
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail admission_sender_local);exact Sender|].
intros Digit Nb.
apply(admission_header_words_trans pre m e pl bo (ordinary_request_same_headers pre m bs pl rows n bo arr cells c Initial Im InC)).
apply(admission_header_words_trans m p e pl bo).
- exact(ordinary_admission_cells input ctxt s0 k first m p lower bs pl rows n bo arr cells D U P At ltac:(lia) Head Digit Sp Mf Seed Im FreshTables Cells Margin Ptr Gap).
- destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & entryLog & Before & EndLog & Names).
destruct(Names _ _ (reached_root _ _))as(_ & _ & Named).
destruct(output_storage_key_binding input ctxt s0 k out _ p D Ro Site)as(owner & Owner & Key).
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & BsP & _) & _).
rewrite BsP in Owner;injection Owner as <-;rewrite Key in Named;injection Named as <-.
exact(Words m At A Digit Nb Sp Pl ltac:(lia) Arr).
Qed.
End Qz2d25.

Module Qz2d26.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.

Import Qz183a Qz1839 Qz150a Qza0c.

Import Qz1813 Qze0e Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzd5 Qzafb Qz1578.
Import panLang.
Import Qzd Qz9a8 Qz9a9 Qz80b.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1888 Qz188a Qz1889 Qz19f.
Import Qz1899 Qz1898 Qz1897 Qzd7a Qzf8b Qz145a Qz9a7 Qz849 Qz89e.
Import Qz1830 Qz2ca2.
Section AccountCode.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation layout:=(ordinary_mark_layout bs pl rows count bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma sender_scratch_frame (s t:state 64 F) key:
layout s ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->w2n addr+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n addr)52 ->
sender_read_before_edit s tx key ->sender_read_before_edit t tx key.
Proof.
intros ((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above Bound Gl Dom Byte Around S.
pose proof(Ext hp Ptr key 24 Own)as Span.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(w2n_lt hp);lia]).
refine(sender_read_carry s t tx key ltac:(rewrite Gl;reflexivity) Dom Byte _ S).
intros tab ks ns overlay R O View x Cell.
destruct(sender_cells_peer bs pl rows count bo arr tx log buf solo s key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)
Q R O View x Cell hp old fresh Ptr Bl Tr Gr)as(b & len & Owner & Lo & End).
apply Around;destruct Owner as[(-> & ->)|[[Void|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;try(right;lia).
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(_ & Away).
specialize(Away addr 64 b len (active_key_region bs pl rows count bo arr tx log builder) Seg).
unfold segment_apart in Away;lia.
Qed.
Theorem code_lookup_sender (s t:state 64 F) key rv:
mapped s ->layout s ->extra addr 64 ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->query_owned extra key ->sender_read_before_edit s tx key ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->sender_read_before_edit t tx key.
Proof.
intros M Layout Own KeyRegion Al Above Key Low Bound Q S Run.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- refine(sender_read_carry s t tx key _ Dom Byte _ S);[rewrite(f_equal snd Data:globals t=globals s);reflexivity|].
intros;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- pose proof(ordinary_key_scratch_layout s u bs pl rows count bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof(sender_scratch_frame s u key Layout KeyRegion Al Above Bound Gl Dom Byte Around S)as Su.
pose proof(code_mark_sender bs pl rows count bo arr tx log buf extra u mid key (path_mapped _ _ _ _ M At)
Lu Own Bound K Mark Q Su)as Sm.
refine(sender_read_carry mid t tx key _ Df Bf _ Sm);[rewrite(f_equal snd Final:globals t=globals mid);reflexivity|].
intros;rewrite(f_equal fst Final:memory t=memory mid);reflexivity.
Qed.
End AccountCode.
End Qz2d26.

Module Qz2d27.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz1899 Qz1898 Qz1897 Qz2d26 Qz1580 Qze0e Qz1493 Qzd02.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem marked_admission_suffix input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\sender_read_before_edit u tx key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 key ->w2n tx<=w2n key ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr (L & C & W);split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|change(sender_read_before_edit(state_frame v)tx key);rewrite Fr;exact W]. }
assert(Calls:lexical_frame_calls checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as(L & Scan & W).
apply(Frame z (state_frame z) eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec)as(Lz & Cz & _);refine(conj Lz(conj Cz _)).
destruct(output_storage_key_binding input ctxt s0 k out (function_body guestFn_get_code) en D Out Inner)as(block & Name & Key).
pose proof L as((hp & old & fresh & Ptr & A & Lim & BsEnd & TxEnd & Bs & _) & Ext & _).
rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out (function_body guestFn_get_code) en _ _ D Out Inner Bs Key)as Ord.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
refine(code_lookup_sender bs pl rows n bo arr tx log buf regions en z key val Me L _ Own Al Above Key
ltac:(lia) ltac:(lia) Q W Exec).
left;split;[apply active_key_region|lia].
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);refine(conj Lz(conj Cz _)).
pose proof L as((hp & old & fresh & Ptr & A & Lim & BsEnd & TxEnd & Bs & Ts & Blk & Tr & Unique & Gr & Range) & Ext & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(sender_read_carry en z tx key ltac:(rewrite Ts,Tz;reflexivity) Dom Byte _ W).
intros tab ks ns overlay ReadSlot O V x CellX;apply Keep.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
destruct(sender_cells_peer bs pl rows n bo arr tx log buf regions en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)
Q ReadSlot O V x CellX hp old fresh Ptr Blk Tr Gr)as(b & len & Owner & Lo & Top).
destruct Owner as[(-> & ->)|[[[_ High]|(-> & ->)]|(q & I & Bytes & Seg)]];try lia.
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span en hp q b len Ready Seg)as(B & EndB).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia.
- rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);refine(conj Lz(conj Cz _)).
refine(sender_read_carry en z tx key _ Dom Byte _ W);[rewrite(f_equal snd Data:globals z=globals en);reflexivity|].
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
apply(Frame (state_frame t) t eq_refl).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I (Frame s (state_frame s) eq_refl Initial)).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control checked_account_tail s pair p Sp).
Qed.
End Qz2d27.

Module Qz2d28.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz1899 Qz1898 Qz1897 Qz257 Qz209 Qzdfa Qzd0f Qz158d Qz9a9 Qz9a8 Qza14 Qzd Qz1813 Qz1893.
Theorem sender_after_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf
(extra:word 64->N->Prop) nib key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->query_owned extra key ->sender_read_before_edit en tx key ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->sender_read_before_edit last tx key.
Proof.
intros D start At Nib NB SB Extra U P ((hp & old & fresh & Ptr & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) & Ext & Apart) Q S Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(sender_read_carry en last tx key _ Dom Byte _ S).
- exact(run_keeps_key (strlit "ts") ws_member (proj1 witness_ts_check) (after_block_read,en) Code (proj2 witness_ts_check) _ _ Run).
- intros tab ks ns overlay R O View x Cell.
destruct(sender_cells_peer bs pl rows n bo arr tx log buf extra en key tab ks ns overlay
ltac:(pose proof(w2n_lt hp);lia) Q R O View x Cell hp old fresh Ptr Block Tx Gr)
as(b & len & Owner & Lo & End).
apply(witness_word_kept en last x rv Code);[|exact Run].
assert(Range:w2n nib+64<=w2n x /\w2n sponge_frontier<=w2n x /\w2n x+8<=w2n hp).
{ destruct Owner as[(-> & ->)|[E|(q & I & _ & Seg)]];[lia|destruct(Extra _ _ E);specialize(Ext hp Ptr b len E);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span en hp q b len Ready Seg)as(B & Top).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
exact(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Limit
(proj2(proj2 Range)) Nib (proj1 Range)(proj1(proj2 Range)) U P Run Cut).
Qed.
Import Qz1894 Qz2c1 Qz11 Qzaff Qz8a5 Qz9af Qz1e2 Qz81f.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem optional_sender_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor
(extra:word 64->N->Prop) nib key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
query_owned extra key ->has_word s(strlit "addr")key ->(sender_read_before_edit s tx key \/exists h,aligned 3 key /\w2n h<=w2n key /\sender_empty_rows s tx h) ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx key.
Proof.
intros D start At Nib NB SB Extra FitC FitB FitK U P L C Q A Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof L as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _) & _).
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
assert(Su:sender_read_before_edit u tx key).
{ destruct Initial as[Marked|(h & Al & Low & Rows)].
- exact(sender_read_repeat s u tx key Ms A Marked Mark).
- exact(first_mark_before_edit s u tx key h Ms A Al (proj1 Q) Low Ts Rows Mark). }
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK s u key Ms L C A Q Mark)as(Lu & Cu & _).
assert(Au:has_word u(strlit "addr")key)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached optional s (after_account_mark optional)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark Ms)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ key rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- change(sender_read_before_edit(state_frame t)tx key);rewrite Frame;exact Su.
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
assert(Sm:sender_read_before_edit m tx key)by(change(sender_read_before_edit(state_frame m)tx key);rewrite Frame;exact Su).
assert(Lm:ordinary_mark_layout bs pl rows n bo arr tx log buf extra m)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame m));rewrite Frame;exact Lu).
pose proof(withdrawal_scan_catalog_frame u m _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)as Cm.
pose proof(sender_read_repeat m z tx key Mm Key Sm Again)as Sz.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK m z key Mm Lm Cm Key Q Again)as(Lz & Cz & _).
assert(Az:has_word z(strlit "addr")key)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ key v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ change(sender_read_before_edit(state_frame t)tx key);rewrite Final,Same;exact Sz.
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
assert(Le:ordinary_mark_layout bs pl rows n bo arr tx log buf extra en)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame en));rewrite Entry;exact Lz).
pose proof(withdrawal_scan_catalog_frame z en _ _ _ _ _ _ _ _ _ _ _ _ Entry Cz)as Ce.
assert(Se:sender_read_before_edit en tx key)by(change(sender_read_before_edit(state_frame en)tx key);rewrite Entry;exact Sz).
pose proof(sender_after_block_mark bs pl rows n bo arr tx log buf extra en f key r Le Me Ae Q Se Record)as Sf.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK en f key r Me Le Ce Ae Q Record)as(Lf & _).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr tx log buf extra before)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame before));rewrite Exit;exact Lf).
assert(Sb:sender_read_before_edit before tx key)by(change(sender_read_before_edit(state_frame before)tx key);rewrite Exit;exact Sf).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time;change(clock t<=clock last)in Time.
change(sender_read_before_edit(state_frame t)tx key);rewrite Final,Last.
refine(sender_after_account_witness input ctxt s0 k before last lower bs pl rows n bo arr tx log buf extra nib key v
D (reached_trans _ _ _ _ _ _ At Visit) _ NB SB Extra U P Lb Q Sb End ltac:(lia)).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Visit));exact Nib.
Qed.
End Qz2d28.

Module Qz2d29.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz1813 Qz156d Qzafe Qzc41 Qzdfe Qz1487 Qz45f Qzd Qza27 Qz2c1 Qz2be Qzb1.
Local Abbreviation account := (function_body guestFn_get_account).
Import Qz2d28 Qz1899 Qz1898 Qz1897 Qz1894.
Theorem account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
(sender_read_before_edit s tx addr \/exists h,aligned 3 addr /\w2n h<=w2n addr /\sender_empty_rows s tx h) ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log buf extra).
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
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(optional_sender_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB EF Cell Buf Key U P Le Ce Q eq_refl Initial Get Time)as Sz.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
change(sender_read_before_edit(state_frame t)tx addr);rewrite Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Sz].
assert(E:reached Qz15.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
refine(sender_read_carry b mid tx addr Tg Dom Byte _ Sz).
intros tab ks ns overlay R O View x CellX;apply Keep.
destruct(sender_cells_peer bs pl rows n bo arr tx log buf extra b addr tab ks ns overlay
ltac:(pose proof(w2n_lt hp);lia) Q R O View x CellX hp old fresh Ptr Block Tx Gr)
as(base & len & Owner & Lo & EndX).
destruct Owner as[(-> & ->)|[Ereg|(q & I & _ & Seg)]];[lia|specialize(Ext hp Ptr base len Ereg);lia|].
destruct(instance_span b hp q base len (proj1(proj1 Gr q (in_or_app _ _ _ (or_intror I)))) Seg);lia.
Qed.
Theorem first_account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr h rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
aligned 3 addr ->w2n h<=w2n addr ->sender_empty_rows s tx h ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Al Low Empty Run Cut.
refine(account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv
D At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr _ Run Cut).
right;exists h;auto.
Qed.
End Qz2d29.

Module Qz2d2a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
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

Import Qz1894 Qz1897 Qz2d29.
Theorem admission_sender_marked_tail input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
has_word s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows s tx h ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word next(strlit "sender")key /\sender_read_before_edit next tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan.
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
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qze0d.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qze0d.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:sender_empty_rows en tx h).
{ apply(sender_empty_rows_frame s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(first_account_marked_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Qz2d2a.

Module Qz2d2b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz18a1 Qz2d0d Qz2d12 Qz2d14 Qz188a Qz2226.
Import Qz2d10 Qz2d15 Qz2d17 Qz1847 Qzd44.
Import Qz2d27 Qz2d2a Qz1897 Qz1894.
Theorem price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
has_word p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows p tx h ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
exists bound,child_run admission_binding p after_check bound /\caller_path environment_mark environment_allocation e after_check bound /\
has_word bound(strlit "sender")key /\sender_read_before_edit bound tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\
(forall storage,w2n bs<=w2n arr ->w2n arr+128<=floor ->w2n tx+72<=w2n storage ->
storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Qz18a1.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qz18a1.check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_marked_tail input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P (reached_trans _ _ _ _ _ _ Out Here) Run ltac:(lia) SB Floor ltac:(lia) Low Buf ltac:(lia) Se Al HKey Empty Q Lp Ce)
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm).
pose proof Empty as(_ & Htx & _).
destruct(marked_admission_suffix input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Low Buf Code Tx Al ltac:(lia) End (conj Lm(conj Cm Sm)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender|].
split;[change(sender_read_before_edit(state_frame z)tx key);rewrite Final;exact Sz|].
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame z));rewrite Final;exact Lz|].
split;[exact(withdrawal_scan_catalog_frame last bound _ _ _ _ _ _ _ _ _ _ _ _ Final Cz)|].
intros storage Ord Fl Above Ep.
exact(proj2(proj2(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia) SB Ord Code Fl Tx Buf Low Fit Q Se Lp Ce Above Ep))).
Qed.
End Qz2d2b.

Module Qz2d2c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz18a4 Qz18a3 Qz188a Qz19f.
Import Qz2d0e Qz2d10 Qz2d11 Qz1847.
Import Qz2d29 Qz1898 Qz1897.
Theorem second_account_marked_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
sender_read_before_edit p tx key ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\sender_read_before_edit bound tx key /\
(forall storage,w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Marked.
destruct ProofBatch0076.Qz18a4.shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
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
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze0d.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & _).
assert(MarkEn:sender_read_before_edit en tx key).
{ change(sender_read_before_edit s tx key);refine(sender_read_carry p s tx key _ _ _ _ Marked).
- rewrite(f_equal snd Data:globals s=globals p);reflexivity.
- rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)).
- exact(Qze0d.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)).
- intros;rewrite(f_equal fst Data:memory s=memory p);reflexivity. }
pose proof(account_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name (or_introl MarkEn) Run ltac:(lia))as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros storage Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee).
Qed.
End Qz2d2c.

Module Qz2d2d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.

Import Qz183a Qz1839 Qz150a Qza0c.

Import Qz1813 Qze0e Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzd5 Qzafb Qz1578.
Import panLang.
Import Qzd Qz9a8 Qz9a9 Qz80b.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1888 Qz188a Qz1889 Qz19f.
Import Qz1899 Qz1898 Qz1897 Qzd7a Qzf8b Qz145a Qz9a7 Qz849 Qz89e.
Import Qz1896 Qz187d Qz14b3 Qz1893 Qz81f Qz5c0 Qz434 Qz1c0 Qz1b6 Qz591 Qz1783 Qze00 Qz195 Qzb0 Qz198 Qz96b Qz54c.
Import Qz189a Qz96d Qz81d.
Import Qz1830 Qzd6c.
Import Qz189b.
Import Qz189c.
Lemma sender_phase_high {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n bs<=w2n x ->memory t x=memory s x) ->sender_phase live s tx key ->sender_phase live t tx key.
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,transaction_peer_cell bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span s hp q b len Ready Seg)as(B & Top).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
destruct live.
- exact(sender_present_transport bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia) Q G D E Cells Phase).
- refine(sender_read_carry s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(sender_cells_peer bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Q R O Vw x X).
Qed.
End Qz2d2d.

Module Qz2d2e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.

Import Qz183a Qz1839 Qz150a Qza0c.

Import Qz1813 Qze0e Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzd5 Qzafb Qz1578.
Import panLang.
Import Qzd Qz9a8 Qz9a9 Qz80b.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1888 Qz188a Qz1889 Qz19f.
Import Qz1899 Qz1898 Qz1897 Qzd7a Qzf8b Qz145a Qz9a7 Qz849 Qz89e.
Import Qz1896 Qz187d Qz14b3 Qz1893 Qz81f Qz5c0 Qz434 Qz1c0 Qz1b6 Qz591 Qz1783 Qze00 Qz195 Qzb0 Qz198 Qz96b Qz54c.
Import Qz189a Qz96d Qz81d.
Lemma overlay_value_outside_search {F}(s:state 64 F) hp item ks ns key (extra:word 64->N->Prop):
instance_ready s hp item ->table_bytes item=20 ->table_stride item=24 ->apart_from extra item ->
query_owned extra key ->singleton_sender_view s (table_address item)ks(n2w 24)ns(n2w 1)key ->
~singleton_sender_cells(table_address item)ks(n2w 24)ns(n2w 1)key(node_field_word ns(n2w 1)(n2w 8)).
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape) Size Str Apart [Fit Query] V.
set(a:=table_arrays_at item)in *;set(cap:=array_capacity a)in *.
assert(Ix:1<=cap)by(unfold cap,array_capacity;lia).
assert(L:exists pos,insertion_table_layout s (table_address item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (Lo & Room & Lim) & KL & KN & _ & _ & _ & _ & [_ K] & [_ N] & _).
destruct V as(_ & _ & [_ K'] & [_ N'] & _);rewrite K in K';injection K' as <-;rewrite N in N';injection N' as <-.
set(ns:=array_nodes a)in *.
assert(At8:w2n(node_field_word ns(n2w 1)(n2w 8))=w2n ns+40).
{ rewrite(bounded_node_field ns(n2w 1)(n2w 8) cap ltac:(pose proof(w2n_lt(array_order a));lia) Ix ltac:(change(8<32);lia)).
change(w2n(n2w 1:word 64))with 1;change(w2n(n2w 8:word 64))with 8;lia. }
intros[(off & Off & Header)|[Tag|(j & J & [Stored|Asked])]].
- assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
rewrite Header,frame_slot_offset in At8 by(pose proof(w2n_lt ns);lia);lia.
- rewrite Tag,(bounded_node_field ns(n2w 1)(n2w 24) cap ltac:(pose proof(w2n_lt(array_order a));lia) Ix ltac:(change(24<32);lia))in At8.
change(w2n(n2w 1:word 64))with 1 in At8;change(w2n(n2w 24:word 64))with 24 in At8;lia.
- destruct(row_query_segment(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia) Ix
ltac:(pose proof(w2n_lt ns);lia))as(_ & Words).
assert(Q:query_words (array_keys a+n2w 1*n2w 24)%w 20 (node_field_word ns(n2w 1)(n2w 8))).
{ exists j;split;[exact J|rewrite Stored;unfold sender_leaf_key;rewrite(proj1 WORD_ADD_0);reflexivity]. }
destruct(Words _ Q);lia.
- assert(Q:query_words key 20(node_field_word ns(n2w 1)(n2w 8)))by(exists j;auto).
destruct(Query _ Q)as(b & len & R & Low & High).
assert(Seg:instance_segments item ns ((cap+1)*32))by(right;right;left;auto).
specialize(Apart b len ns _ R Seg);unfold segment_apart in Apart;lia.
Qed.
Theorem repeat_overlay_set {F}(s t:state 64 F) bs pl rows count bo arr tx log buf extra tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
sender_overlay_present s tx key ->gas_cell s tx 16=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros Group ((Ts & r & rk & rn & Read & View & Lane) & o & ok & onode & Over & Ov) Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as <-.
pose proof Group as((hp & old & fresh & Ptr & A & Limit & BsFit & TxFit & Bs & Ts' & Block & Tx & Unique & Gr & Range) & Ext & Apart).
set(row:=Build_record_table 16 20 24 32).
destruct(row_binding_member s tx _ fresh row Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Eq & ([_ Field] & Size & Str)).
change(gas_cell s tx 16=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In item (old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Outside:~singleton_sender_cells tab ok (n2w 24) onode (n2w 1) key(node_field_word onode(n2w 1)(n2w 8))).
{ rewrite Addr in Ov|-*;apply(overlay_value_outside_search s hp item ok onode key extra
(proj1(proj1 Gr item I)) Size Str (Apart hp old fresh Ptr Block Tx Gr item I) Q Ov). }
destruct(overlay_set_keeps_read bs pl rows count bo arr tx log buf extra s t tab key value ret Group Slot M T K V Q Run
r rk rn Read View)as(Keep & Header).
set(accept:=fun (base idx:word 64)=>base=onode /\idx=n2w 1).
destruct(resident_sender_set_exact s t tab key (Word value) ret accept M T K V
(singleton_view_index s tab ok (n2w 24) onode (n2w 1) key accept Ov (conj eq_refl eq_refl)) Run)
as(G & base & idx & (-> & ->) & Value & Other).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
split.
- split;[rewrite G;exact Ts|exists r,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ok,onode;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|].
apply(singleton_view_frame s t _ _ _ _ _ _ D E);[|exact Ov].
intros x Cell;apply Other;intro X;subst x;contradiction.
Qed.
End Qz2d2e.

Module Qz2d2f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Import Ast.
Import Qz2d07 Qzdf4 Qz1578 Qzd Qz1564 Qza0 Qzf Qz1d0 Qz1dd Qzb Qz9cc Qza01 Qz848 Qz2ef.
Import Qz189a Qz2d2e Qz189b Qz1898 Qz1899 Qz1897 Qz1830.
Theorem journal_set_sender_present {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
(sender_read_before_edit s tx key \/sender_overlay_present s tx key) ->query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V Own Align Above Status Q Run.
pose proof Q as(Fit & Cover).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
set(solo:=sender_regions(fun _ _=>False)key).
assert(Ticket:query_owned solo key)by(apply allocated_sender_query;[exact Align|pose proof(Bounds hp H key 24 Own);pose proof(w2n_lt hp);lia]).
assert(G:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(PeerKeep:forall x,transaction_peer_cell bs pl rows n bo arr tx log buf solo s x ->memory en x=memory s x).
{ intros x Geo;destruct(sender_peer_extent bs pl rows n bo arr tx log buf key s extra hp Layout H Own ltac:(lia) Above x Geo);apply Write;assumption. }
change(sender_overlay_present(state_frame t)tx key);rewrite Frame.
destruct Status as[Empty|Present].
- refine(first_overlay_set bs pl rows n bo arr tx log buf extra en fin tab key value rv Le _ Align Se
(path_mapped _ _ _ _ M At) Te Ke Ve Q Body).
refine(sender_read_carry s en tx key G Dom Byte _ Empty).
intros r ks ns o R O Vw x X;apply PeerKeep.
exact(sender_cells_peer bs pl rows n bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Ticket R O Vw x X).
- refine(repeat_overlay_set en fin bs pl rows n bo arr tx log buf extra tab key value rv Le _ Se
(path_mapped _ _ _ _ M At) Te Ke Ve Q Body).
exact(sender_present_transport bs pl rows n bo arr tx log buf key s en ltac:(pose proof(w2n_lt hp);lia) Ticket G Dom Byte PeerKeep Present).
Qed.
End Qz2d2f.

Module Qz2d30.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Import Ast.
Import Qz2d07 Qzdf4 Qz1578 Qzd Qz1564 Qza0 Qzf Qz1d0 Qzb Qz9cc Qza01 Qz848 Qz2ef.
Import Qz2d08 Qz2d09 Qzdf8 Qz822 Qz2c1 Qz9a8 Qz89e Qz1dd Qzc7.
Import extra.
Import Qz2d2f Qz189a Qz1897.
Theorem ordinary_write_sender_present {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
(sender_read_before_edit s tx key \/sender_overlay_present s tx key) ->query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->
sender_overlay_present t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Own Align Above Status Q Run.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=table_address item)in *.
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord tab))
by(exact(withdrawal_field_value s "ts" tx 16 tab Ts Slot)).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
exact(journal_set_sender_present en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Own Align Above Status Q Body).
Qed.
End Qz2d30.

Module Qz2d31.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz9a8 Qz1fb3.
Import Qzb0 Qzdf9 Qzdf8 Qzdf7 Qz505 Qzb1 Qza27 Qzd85 Qz11 Qz2c1 Qzc4 Qz1b8.
Import Qz1fd5.
Section Commit.
Context {F:Type}(Pre P:state 64 F->Prop)(addr:word 64).
Hypothesis PreFrame:forall s t,state_frame t=state_frame s ->Pre s ->Pre t.
Hypothesis Data:data_stable P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Hypothesis First:forall s t e1 e2 val,mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Local Lemma frame s t:state_frame t=state_frame s ->P s ->P t.
Proof. intros E;apply(Data s t (f_equal (@memory _ _)E)(f_equal (@globals _ _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)). Qed.
Local Lemma first_call s t val e1 e2:mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ en fin rv eq_refl E)as(u & Call & End).
exact(frame u t(eq_trans Exit(direct_return_frame _ _ _ _ End))(First en u (Var Local(strlit "addr"))(Var Local(strlit "a")) val Me(PreFrame s en Entry W)K Va Call)).
Qed.
Theorem first_commit_post s t val ret:mapped s ->Pre s ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(first_call s u val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
lazymatch goal with |- P ?fin=>apply(frame last fin eq_refl) end;apply(frame z last(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(frame fin z Exit(ProofBatch0090.Qz1fd5.destroy_returns P addr Data Put Clear en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.

End Commit.
End Qz2d31.

Module Qz2d32.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Import Ast.
Import Qz2d07 Qzdf4 Qz1578 Qzd Qz1564 Qza0 Qzf Qz1d0 Qzb Qz9cc Qza01 Qz848 Qz2ef.
Import Qz2d08 Qz2d09 Qzdf8 Qz822 Qz2c1 Qz9a8 Qz89e Qz1dd Qzc7.
Import extra.
Import Qz2d0a Qz1883 Qz1fd5 Qzd85 Qz19f Qzdf7 Qza1.
Import Qzdf2 Qzdf9 Qzb0 Qz2c1 Qz171 Qza27.
Import Qz2d0b Qz2d30 Qz2d31 Qz189b Qz189a Qz1897 Qz1830 Qz1898.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Local Abbreviation inv := (sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage (F:=F)).
Local Abbreviation status s := (sender_read_before_edit s tx key \/sender_overlay_present s tx key).
Theorem sender_commit_present (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
set(Pre:=fun u:state 64 F=>inv u /\status u).
set(Post:=fun u:state 64 F=>exists v,mapped v /\memory_globals u=memory_globals v /\memaddrs u=memaddrs v /\be u=be v /\
inv v /\sender_overlay_present v tx key).
assert(PreFrame:forall u v,state_frame v=state_frame u ->Pre u ->Pre v).
{ intros u v Frame [I S];split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage u v Frame I)|].
change(status(state_frame v));rewrite Frame;exact S. }
assert(Data:data_stable Post).
{ intros u v Mem Gl Dom Be (x & Mx & D & B & E & Invx & W);exists x;unfold memory_globals in *;rewrite Mem,Gl,Dom,Be;auto 8. }
assert(Get:forall u,Post u ->inv u /\sender_overlay_present u tx key).
{ intros u (v & Mv & D & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv D Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst D:memory u=memory v)as Mem;pose proof(f_equal snd D:globals u=globals v)as Gl.
split;[unfold sender_commit_invariant,root_known_empty,gas_cell;rewrite Mem,Gl;auto 8|].
pose proof Lv as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _) & Ext & _).
refine(sender_present_transport bs pl rows n bo arr tx log buf key v u ltac:(pose proof(w2n_lt hp);lia) _
ltac:(rewrite Gl;reflexivity) Dom Byte _ W).
- apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia].
- intros;rewrite Mem;reflexivity. }
assert(Write:forall u v e1 e2 value,mapped u ->Pre u ->eval u e1=Some(ValWord key) ->eval u e2=Some(ValWord value) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,u)=(None,v) ->Post v).
{ intros u v e1 e2 value Mu ((Lu & Cu & J & Cap & Sl & Rt) & S) A V Write.
pose proof(ordinary_write_sender_present u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Own Al Above S Q Write)as Pres.
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
exists v;split;[exact(mapped_preserved _ _ _ _ Write Mu)|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold sender_commit_invariant,root_known_empty;rewrite Root;auto 8|exact Pres]. }
refine(proj2(Get t _)).
refine(first_commit_post Pre Post key PreFrame Data _ _ Write s t val ret M (conj Inv Status) Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Wr;destruct(Get u Pu)as(I & Present).
exact(Write u v e1 e2 value Mu (conj I(or_intror Present)) A V Wr).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Align & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:empty_transaction_storage u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl) Rt))).
pose proof(destroy_storage_empty_frame u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);exact(Data u v (f_equal fst E)(f_equal snd E) D B Pu).
Qed.
Theorem sender_commit_tail_present (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(commit_balance,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
destruct(returning_sequence _ _ s t ret (eq_refl:falls_through(withdraw_call(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(withdraw_binary s u (strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (function_body guestFn_modify_state_commit) key val
(proj1 M) ltac:(vm_compute;reflexivity) Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(StatE:status en)by(change(status(state_frame en));rewrite Entry;exact Status).
pose proof(sender_commit_present en fin val rv Me Low Past Tx Floor Cell Buf Code Own Al Above Q
(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en Entry Inv) StatE A V Body)as Present.
pose proof(eq_trans(direct_return_frame _ _ _ _ End)Exit)as Last.
change(sender_overlay_present(state_frame t)tx key);rewrite Last;exact Present.
Qed.
End SenderCommit.
End Qz2d32.

Module Qz2d33.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz2211 Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz188a Qz18a3 Qz2d05.
Import Qz187e Qz2d29 Qz189a Qz189c.
Theorem sender_mutation_phase input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
regions key 24 ->aligned 3 key ->sender_phase live s tx key ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists mid fin,reached(sender_edit_body balance)s commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
sender_phase live mid tx key /\
has_word mid(strlit "addr")key /\ (exists copied,has_word mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Own AlignKey Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(sender_edit_body balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(PhaseZ:sender_phase live z tx key).
{ destruct live.
- pose proof Layout as((hp & os & fs & Ptr & A & Hi & _) & _).
destruct(account_overlay_frame en z value key hp (fun _=>True) (path_mapped _ _ _ _ Ms Enter) Name Ptr A Hi
(present_sender_pair en tx key (fun _=>True) Phase) Get)as(_ & Words & _).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
apply(sender_phase_older en z bs pl rows n bo arr tx log buf regions hp key true Layout Ptr Own AlignKey
ltac:(change(FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));congruence) Dom Byte
(fun x Top=>Words x Logic.I Top) Phase).
- exact(account_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name (or_introl Phase) Get ltac:(lia)). }
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_edit_commit_arguments _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qze0d.reached_byte_order _ _ _ _ At);symmetry;exact(Qze0d.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia) Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ exact(sender_phase_older b mid bs pl rows n bo arr tx log buf regions h key live Lz Hp Own AlignKey
ltac:(rewrite G,FLOOKUP_UPDATE;reflexivity) Dm Be Old PhaseZ).
+ split.
* unfold has_word;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia) Ltx Above Empty)as Ez.
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez (fun a _ E=>Old a E)).
Qed.
End Qz2d33.

Module Qz2d34.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz2211 Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz188a Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz2d32 Qz189c Qz189a Qz1897 Qz2d33.
Theorem returning_edit_sender_present input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage live (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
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
regions key 24 ->aligned 3 key ->w2n tx<=w2n key ->sender_phase live s tx key ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_overlay_present t tx key.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Own AlignKey KeyLow Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(sender_mutation_phase input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Own AlignKey Phase Run Cut)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & PhaseM & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
assert(Status:sender_read_before_edit mid tx key \/sender_overlay_present mid tx key)by(destruct live;[right|left];exact PhaseM).
pose proof(sender_commit_tail_present bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Own AlignKey KeyLow Q (conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero))))) Status A V Commit)as Present.
change(sender_overlay_present(state_frame t)tx key);rewrite Exit;exact Present.
Qed.
End Qz2d34.

Module Qz2d35.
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
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz2d0c Qz18a4 Qz185a Qz10c0 Qz1038 Qz953 Qz188a Qz189f Qz2211.
Import Qz2d0d Qzdf9 Qz189c Qz2d2d Qz2d34 Qz189a Qz1897.
Definition balance_mark(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "set_account_balance")|_=>false end.
Definition balance_site:=Seq(withdraw_call(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")])(Seq Skip environment_allocation).
Local Abbreviation cut := (before_mark balance_mark second_account_tail).
Local Definition allowed f := bool_decide(f=strlit "increment_nonce") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Example balance_cut:first_before balance_mark environment_mark second_account_tail=Some balance_site /\
spine_slot balance_mark (strlit "sender") second_account_tail=true /\
checked_frame_control fee_primitive allowed cut=true /\(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true /\
allcalls(strlit "increment_nonce")cut=[[Var Local(strlit "sender")]].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem before_balance_marked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path balance_mark balance_site e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
aligned 3 key ->w2n tx<=w2n key ->inv s ->sender_read_before_edit s tx key ->
inv e /\exists live,sender_phase live e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
set(watch:=fun v:state 64 HostMemory.HostMemory=>exists live,sender_phase live v tx key).
assert(Own:regions key 24)by(right;auto).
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
{ intros u v Fr ((Lu & Cu & Eu) & Wu);split;[|destruct Wu as(live & Phase);exists live;change(sender_phase live(state_frame v)tx key);rewrite Fr;exact Phase]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins balance_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:f=strlit "increment_nonce" ->pair z).
{ intros ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj2(proj2(proj2(proj2 balance_cut))))in Actual;destruct Actual as[Eq|[]].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2(proj2 balance_cut)))) At);exact Sender).
destruct(sender_edit_entry false u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_returning_sender_edit input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _);split;[exact(conj Lz(conj Cz(conj Sl Root)))|].
destruct Wu as(live & Phase);exists true.
refine(returning_edit_sender_present input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage live regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) _ SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty
Own AlignKey KeyLo Phase Exec ltac:(lia)).
intros entry nib AtNib Nib NB b len [[_ Hi]|[-> ->]];lia. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[N|Bl].
+ apply bool_decide_spec in N;exact(Edit N).
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split.
2:{ destruct Wu as(live & W);exists live.
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
exact(sender_phase_high en z bs pl rows n bo arr tx log buf regions key live L Own AlignKey ltac:(lia)
ltac:(rewrite Ts,Tz;reflexivity) Dom Byte High W). }
exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split.
2:{ destruct Wu as(live & W);exists live;pose proof L as((hp & os & fs & Hp & _) & _).
refine(sender_phase_older en z bs pl rows n bo arr tx log buf regions hp key live L Hp Own AlignKey
ltac:(rewrite(f_equal snd Data:globals z=globals en);reflexivity) Dom Byte _ W).
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1(proj2(proj2 balance_cut))) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init(ex_intro _ false StartW)))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.
End Qz2d35.

Module Qz2d36.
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
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz2d0c Qz18a4 Qz185a Qz10c0 Qz1038 Qz953 Qz188a Qz189f Qz2211.
Import Qz2d0d Qzdf9 Qz189c Qz2d2d Qz2d34 Qz189a Qz1897.
Import Qz2d35 Qz822 Qzc7 Qz9c9.
Local Abbreviation balance_call := (withdraw_call(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")]).
Lemma balance_call_exit {F}(s e:state 64 F):
caller_path environment_mark environment_allocation e balance_site s ->
exists z,evaluate(balance_call,s)=(None,z) /\state_frame z=state_frame e /\clock z=clock e.
Proof.
intros Path;destruct(before_mark_frame _ _ _ _ _ Path)as(z & Run & Fr).
destruct(before_mark_clock _ _ _ _ _ Path)as(z' & Run' & E);rewrite Run in Run';injection Run' as <-.
change(evaluate(Seq balance_call (Seq Skip Skip),s)=(None,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_call,s))as[[r|]last]eqn:Call;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in Run;
cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-.
exists last;auto.
Qed.
Theorem environment_sender_present input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
aligned 3 key ->w2n tx<=w2n key ->inv s ->sender_read_before_edit s tx key ->
sender_overlay_present e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
destruct(split_caller_path balance_mark environment_mark _ _ _ _ _ Path (proj1 balance_cut))as(u & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
destruct(before_balance_marked input ctxt s0 k out price s u lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Head ltac:(lia) Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW)
as((L & Scan & Empty) & live & Phase).
destruct(balance_call_exit u e Tail)as(z & Call & Frame & Cl).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & val & fin & Args & Look & Body & _ & Exit).
assert(Entry:Qz1d0.entry_call u (strlit "set_account_balance") [Var Local(strlit "sender");Var Local(strlit "bal")] pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Call]]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Visit))as Mu.
assert(Su:has_word u(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head (proj1(proj2 balance_cut)));exact Sender).
destruct(sender_edit_entry true u _ pc ls rt key (proj1 Mu) eq_refl Su Entry)as(-> & Name).
set(en:=set_locals ls(dec_clock u))in *.
assert(Esite:reached admission_binding price (sender_edit_body true) en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|eapply called_run;exact Entry]. }
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Visit);lia) Bo)as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
assert(Cf:lower<=clock fin).
{ rewrite Exit in Cl;change(clock fin=clock e)in Cl;lia. }
pose proof(returning_edit_sender_present input ctxt s0 k out price en fin lower true val bs pl rows n bo arr tx log buf cell dir floor key storage live regions
D U P Out Price Esite Bo (proj1(Names _ _ Esite)) ltac:(intros entry nib AtNib Nib NB b len [[_ Hi]|[-> ->]];lia)
SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Ce Above Empty (or_intror(conj eq_refl eq_refl)) AlignKey KeyLo Phase Body Cf)as Present.
change(sender_overlay_present(state_frame e)tx key);rewrite <-Frame,Exit;exact Present.
Qed.
End Qz2d36.

Module Qz2d37.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d1b Qz2d1c.

Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz150d Qz157a Qz1564 Qz9ab Qzd7f Qzd77 Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qza14 Qzb1 Qz1a0 Qz2c1.
Import Qz157b.
Import Qz2d1b Qz1756 Qz2d24.
Import Qz2d25.
Open Scope N_scope.

(* The environment-level request invariant without the current transaction's return. *)
Theorem ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e /\
(digit_workspace_before start pl ->input_nibble_order start pl ->admission_header_words pre e pl bo).
Proof.
intros D start U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & J & B & Al & Buf & Fit & Fl & Order & Q & Size & L & Scan & Empty & _ & Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta;do 12(split;[assumption|]);exact Words.
Qed.

Theorem ordinary_transaction_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & J & B & Al & Buf & Fit & Fl & Order & Q & Size & L & Scan & Empty & _).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
exact(conj J(conj B(conj Al(conj Buf(conj Fit(conj Fl(conj Order(conj Q(conj Size(conj L(conj Scan Empty))))))))))).
Qed.

Theorem ordinary_environment_invariant_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
(forall off,List.In off [48;56] ->gas_cell e pl off=gas_cell pre pl off) ->
(forall off,List.In off [56;64] ->gas_cell e bo off=gas_cell pre bo off) ->
transaction_request_invariant bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap PlCells BoCells.
pose proof(ordinary_transaction_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P
Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap)as Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(FromPre:reached tx_body pre (transaction_after_fresh false)m)
by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ FromPre (cut_path_reaches _ _ _ _ _ Path))as AtE.
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Head)))as Rp.
destruct Qz2d04.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
pose proof(output_storage_key_binding input ctxt s0 k out environment_allocation e D Ro (reached_trans _ _ _ _ _ _ Site (cut_path_reaches _ _ _ _ _ Tail)))as Sk.
destruct Initial as(Output & Prior).
assert(Each:forall c,cells c ->request_output_state e bo arr(n2w 0) /\prior_withdrawal_catalog e bo arr pl rows n bs c).
{ intros c InC;destruct(Tables c InC)as(tx & log & buf & dir & floor & key & storage & J & B & Al & Lo & Hi & Fl & _ & _ & _ & L & Scan & _).
exact(ordinary_catalog_from_environment_cells pre e environment_allocation bs pl rows n bo arr tx log buf c dir floor
(path_mapped _ _ _ _ M Root) AtE Sk Output (Prior c InC) J B Al Lo Hi Fl (proj1 L) Scan PlCells BoCells). }
destruct Cells as(c & C);split;[exact(proj1(Each c C))|intros d Hd;exact(proj2(Each d Hd))].
Qed.

Theorem ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
digit_workspace_before start pl ->input_nibble_order start pl ->transaction_request_invariant bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Digit Nib.
pose proof Cells as(c & InC).
destruct(ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Words).
destruct(Words Digit Nib)as(Pl & Bo).
exact(ordinary_environment_invariant_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Pl Bo).
Qed.
End Qz2d37.

Module Qz2d38.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qz1894 Qz2d2b Qz2d2c Qz1897.
Import Qz2d36 Qz189a Qz2d0d.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz150d Qz157a Qz1564 Qz9ab Qzd7f Qzd77 Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qza14 Qzb1 Qz1a0 Qz2c1.
Import Qz157b.
Import Qz2d1b Qz1756.
Import Qz2d25 Qz2d24.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)
Theorem transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists out p q tx log buf dir floor key,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached Qz15.entry_call start output_init out /\reached output_init out admission_binding p /\
reached admission_binding p second_account_tail q /\caller_path environment_mark environment_allocation e second_account_tail q /\
aligned 3 key /\w2n tx+72<=w2n key /\has_word q(strlit "sender")key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions q /\withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor /\
sender_read_before_edit q tx key /\sender_overlay_present e tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n key.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz15.entry_call start Qz9ab.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct Qz2d04.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(second_account_marked_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Mb)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupStorage).
exists out,p,q,tx,log,buf,dir,floor,key;cbv zeta.
pose proof(reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & actual & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia) Floor Order (conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
do 5 (split;[assumption|]);split;[lia|];do 4 (split;[assumption|]).
split;[exact(environment_sender_present input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order KeyAlign ltac:(lia) (conj Lq(conj Cq Eq)) Mq)|].
split;[|split;lia].
exact(proj1(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order (conj Lq(conj Cq Eq)))).
Qed.
End Qz2d38.

Module Qz2d39.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz18b2 Qz182e Qz1567 Qzdfc Qzd7f Qzd77 Qz1564 Qz150d Qz45e Qz1a0 Qz7ce Qz15 Qz1d0 Qz1db Qz348 Qz250 Qz1e3 Qzaf Qz30c Qz7ca Qz13fc Qzb Qzf Qzd Qz1e Qz26 Qz1dd Qz2ef.
Import Qz13fa Qz1e3a.
Import Qz5f6 Qz186a Qz18b1 Qz9b.
Import Qz18c4 Qz1839 Qzd8c Qzd80.
Import Qzdde Qz12c.
Import Qz2004.
Import Qz2005 Qz1869.
Open Scope N_scope.


(* warmed_wrapper_catalog without the wrapper entry: the warm message tables give the site heap pointer and its alignment. *)
Theorem warmed_wrapper_catalog_reach {F}(e site:state 64 F) bo arr pl rows n bs ws
tx log buf dir floor fence(msg first:word 64):
mapped e ->warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->
heap_ptr_at e fence ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
warmed_message_tables site msg fence first ->
active_block_transaction_tables site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Proof.
intros Me ((eh & top & He & Ht & Span) & ToSite & Dom & Byte & Globals)
Words Group Scan Fence Sponge Bs Floor WT.
pose proof(eq_trans(eq_sym He)Fence)as E;injection E as <-.
destruct WT as(h & warm & Ptr & Al & _).
pose proof(eq_trans(eq_sym Ptr)Ht)as E;injection E as <-.
assert(Keep:forall x,w2n bs<=w2n x ->w2n x+8<=w2n eh ->memory site x=memory e x)
by(intros x Lo Hi;apply(Words eh x He);lia).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals site)k=FLOOKUP(globals e)k).
{ intros k [<-|[<-|[<-|[<-|[]]]]];apply Globals;cbn[List.In decoder_catalog_globals];tauto. }
split.
- exact(active_table_frame e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)eh h Group He Ht Al Span
(Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl))) Dom Byte Keep).
- apply(bounded_catalog_above_block e site bs pl rows n bo arr tx log buf ws dir floor eh h (w2n eh) Me Group
(withdrawal_catalog_before_seed e eh bs pl rows n bo arr tx log buf ws dir floor(w2n eh)Scan He(N.le_refl _))
Bs ltac:(lia) He Ht Al Span Dom Byte Keep Names).
Qed.
End Qz2d39.

Module Qz2d3a.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz30f Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz157b Qz16e6 Qz45e Qz428 Qz45d.
Import Qz5f6 Qz1875 Qz187e Qz187d Qz186a Qz1873 Qz1a0 Qz819 Qz1880 Qz174e Qz17ff Qz17f3 Qz1755 Qze0d Qz1db Qz1810 Qz1758 Qz1837 Qz1d1 Qz24e Qz197 Qz1874 Qzaf Qz7ca.
Import Qz1881 Qz1865 Qz17fe Qz5f7 Qz1882.
Import Qz18a5 Qzb1b Qz257 Qz150d.
Import Qz1869 Qz18b1.
Import Qz18b0 Qz12c.
Import Qz18b2 Qz1e63 Qz1ae9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The ordinary environment warming at an invoke site, also exporting both access-row links of the site's message. *)
Theorem ordinary_environment_warming_frame_links {F}(start mid site:state 64 F)lower bo arr pl rows n bs cells (watch:state 64 F->word 64->Prop):
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=F) in
(forall e h,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->inv e ->heap_ptr_at e h ->forall x,watch e x ->w2n sponge_frontier<=w2n x /\w2n x+8<=w2n h) ->mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(transaction_after_fresh false)mid ->lower<=clock site ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid ->
(exists c,cells c) ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n bo ->
(forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->inv e /\block_header_floor e bs (w2n sponge_frontier)) ->
(forall e a mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->
caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->lower<=clock a ->heap_ptr_at a mv ->
w2n mv<=w2n heap_limit ->(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->warming_key_count a /\warming_row_inputs a) ->
(forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
heap_ptr_at a mv ->(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\sender_protected_pair u key(creation_watched a mv bs pl rows n bo arr cells) /\forall x,watch e x ->sender_protected_pair u key (fun y=>y=x)) ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\
((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid /\lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x.
Proof.
intros inv WordRange M B U P Mid Cut Path Cells Pl Bs Env Warm Creation.
destruct(split_caller_path mark_msg process_message_binding _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(split_caller_path environment_mark mark_msg _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e & ToE & EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(path_clock_bound _ _ _ _ Ras)as Ta;pose proof(path_clock_bound _ _ _ _ Rea)as Te.
destruct(Env e ToE ltac:(lia))as(Ie & Fl).
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(environment_anchor_geometry start e a bo arr pl rows n bs cells M B Cells AtE EtoA Pl Bs Fl Ie)
as(mv & Ha & Limit & Ia & Sp & Lay & Order).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(ordinary_prefix_arenas start mid lower M B U P Mid ltac:(pose proof(path_clock_bound _ _ _ _ Rma);lia))
as(h & fp & sp & [H _] & Lo & Hi & _).
destruct(Warm e a mv ToE ltac:(lia) EtoA ToA ltac:(lia) Ha Limit Order)as((k & Nk & Bound) & Keys).
assert(NkVal:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(k<18446744073709551616);lia).
destruct(alloc_bounds_at_anchor mid a h mv (n2w k)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)
Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite NkVal;lia))as(KS & KK).
destruct(transaction_environment_heap start e environment_allocation M B eq_refl AtE)as(eh & He & _ & Le & _).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
assert(WordBounds:forall x,watch e x ->w2n sponge_frontier<=w2n x /\w2n x+8<=w2n mv)
by(intros x W;pose proof(WordRange e eh ToE ltac:(lia) Ie He x W);pose proof(Order eh He);lia).
assert(Fr:(exists first,(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\warmed_message_tables site mv mv first /\
(forall valid,(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->seeded_recipient s1 mv valid) ->warmed_recipient site mv valid) /\warming_header_transfer a site mv /\warming_word_transfer a site mv) /\frozen bo arr pl rows n bs cells a mv site /\forall x,watch e x ->memory site x=memory a x).
{ apply(warming_from_framed_msg_tablesL a mv bo arr pl rows n bs cells site (watch e) WordBounds Ma Ha Limit Ia Cells Sp ltac:(exists sponge_state_address,sponge_pad_address;exact Lay) KS KK).
- intros sn s1 tab Q Cr Hp;destruct(Keys sn s1 tab Q Cr Hp)as(KA & TX);split;[|exact(conj KA TX)].
destruct(precompile_warming_region start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _ (reached_root _ _)Cr))
as(base & Pb & L & R).
exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in L;lia|exact R]].
- intros u R Sender Keep;destruct(Creation e a u mv ToE ltac:(lia) EtoA ToA Ha Order R Sender Keep)as(key & Name & Pair & Words).
split;[exact(creation_call_from_sender_pair a u mv bo arr pl rows n bs cells (clock site)key Ha Ia Name Pair)|].
intros x W;exact(resident_lookup_word u key (clock site)x (path_mapped _ _ _ _ Ma R) Name (Words x W)).
- exact After. }
destruct Fr as((first & Links & Named & Tables & Target & Header & Older) & Fr & Words).
assert(Fa:frozen bo arr pl rows n bs cells e eh a).
{ apply(environment_message_frozen_frame start e a eh bo arr pl rows n bs cells sponge_state_address sponge_pad_address
M AtE EtoA He Le Cells Ie);[|exact(initialized_environment_sponge start e M B AtE)].
intros d x D Read;exact(prefix_catalog_read_floor e eh bs pl rows n bo arr d _ He (proj2 Ie d D) Pl Bs Fl x Read). }
split;[intros msg0 Hm0;unfold has_word in Named,Hm0;rewrite Named in Hm0;injection Hm0 as <-;exact Links|].
split;[exact(frozen_inv bo arr pl rows n bs cells a mv Cells Ma Ia Ha site(path_mapped _ _ _ _ Ma Ras)(reached_byte_order _ _ _ _ Ras) Fr)|].
split.
2:{ exists e;split;[exact ToE|split;[lia|split]].
- pose proof(path_mapped _ _ _ _ Ma Ras)as Ms.
destruct(frozen_core_at bo arr pl rows n bs cells e eh a Ma (reached_byte_order _ _ _ _ Rea) Fa)as(_ & _ & _ & _ & K1).
destruct(frozen_core_at bo arr pl rows n bs cells a mv site Ms (reached_byte_order _ _ _ _ Ras) Fr)as(_ & _ & (top & Ht & Low & High) & _ & K2).
split;[exists eh,top;pose proof(Order eh He);split;[exact He|split;[exact Ht|lia]]|].
split;[exact(reached_trans _ _ _ _ _ _ Rea Ras)|].
split;[rewrite(proj2 Ms);exact(eq_sym(proj2 Me))|split;[exact(reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Rea Ras))|]].
intros key [->|In].
+ exact(proj2(reached_keeps_key _ _ (proj1 message_transaction_pointer) _ _ _ _ (proj1 Me)
(proj2(proj2 environment_sender_slots)) (reached_trans _ _ _ _ _ _ Rea Ras))).
+ rewrite(K2 key In);exact(K1 key In).
- split.
{ intros fence Fence Seed;exists mv,first;split;[exact Named|split].
- destruct Tables as(top & warm & Ptr & Al & Lim & Room & Tail).
exists top,warm;split;[exact Ptr|split;[exact Al|split;[exact Lim|split;[exact(Order fence Fence)|exact Tail]]]].
- split;[|exists a;exact(conj EtoA(conj Ras(conj Ma(conj Ha(conj Limit(conj Order(conj Header(conj Older (warmed_funding_split start a site mv (proj1 M) Ma Ha Limit AtA Header)))))))))].
apply (Target (environment_recipient_value e));intros sn s1 tab Q Edge Tab.
exact(proj2(warming_target_from_environment start e a sn s1 mv tab M B AtE EtoA Ha Limit Order Seed Q Edge Tab)). }
intros x W;rewrite(Words x W).
destruct(WordRange e eh ToE ltac:(lia) Ie He x W)as(Floor & BoundX);exact(environment_message_word e a eh _ _ x Me He Le
(initialized_environment_sponge start e M B AtE) EtoA Floor ltac:(lia)). }
intros Before;destruct Cells as(c & C).
apply(frozen_receipt_rows a site mv bs pl rows n bo arr c cells Ma (path_mapped _ _ _ _ Ma Ras)
(reached_byte_order _ _ _ _ Ras) Ha C (proj2 Ia c C));[|exact Fr].
apply(frozen_receipt_rows e a eh bs pl rows n bo arr c cells Me Ma (reached_byte_order _ _ _ _ Rea) He C
(proj2 Ie c C) (Before e ToE ltac:(lia))).
exact Fa.
Qed.
End Qz2d3a.

Module Qz2d3b.
Import Qz18c4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e3a Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f.
Import Qz2d1b Qz2d1c.
Import Qz2d1d Qz1757 Qz1756 Qz19a8 Qz184e Qzd73 Qzcf0 Qz1865.
Import Qz18b2 Qz186a Qz187d Qz187e Qz1874.
Import Qz18a5 Qz189a Qz1830 Qz2d1e.
Import Qz18b1.
Import Qz183a Qz1869 Qz2005 Qz13fa Qzd6c.
Import Qz2d1f Qz1866 Qz2d20.
Import Qz2d21 Qzdde.
Import Qz2d23 Qz2004 Qzf20.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qz96 Qz1bd Qz9cc Qz3c6.

Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz157a Qz9ab Qz1e2 Qza14 Qzb1 Qz2c1.
Import Qz157b.
Import Qz2d1b Qz1756.

Import Qz1894 Qz2d2b Qz2d2c Qz1897.
Import Qz2d36 Qz189a Qz2d0d.
Import Qz2d25 Qz2d24.
Import Qz18b2 Qz182e Qz1567 Qzdfc Qzd7f Qzd77 Qz1564 Qz150d Qz45e Qz1a0 Qz7ce Qz15 Qz1d0 Qz1db Qz348 Qz250 Qz1e3 Qzaf Qz30c Qz7ca Qz13fc Qzb Qzf Qzd Qz1e Qz26 Qz1dd Qz2ef.
Import Qz13fa Qz1e3a.
Import Qz5f6 Qz186a Qz18b1 Qz9b.
Import Qz18c4 Qz1839 Qzd8c Qzd80.
Import Qzdde Qz12c.
Import Qz2004.
Import Qz2005 Qz1869.
Import Qz2d37 Qz2d38 Qz2d39.
Import Qz2d3a Qz1ae9.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)
Theorem ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=HostMemory.HostMemory) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall pre m site,reached Qz15.entry_call start tx_body pre ->inv pre ->
gas_cell pre bo 24=gas_cell first bo 24 /\block_receipt_rows pre bs bo arr ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
lower<=clock site ->
inv m ->ordinary_fresh_tables bo arr pl rows n bs cells m ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\
inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\
lower<=clock e /\warming_state_frame e site /\gas_cell site bo 24=gas_cell e bo 24 /\
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(environment_protects_interval e bs pl rows n bo arr protected /\environment_recipient_seed e /\environment_input_recipient e bs) ->
creation_count_source e lower ->forall c,cells c ->warmed_catalog_range start site bo arr pl rows n bs c protected).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached Qz15.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached Qz15.entry_call start Qz9ab.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start pre m lower bs pl rows n bo arr c M (declaration_base _ _ _ D) U P
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fsite Fresh(Cats c C) SepPre)as(Keep & Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply frame_slot_offset;pose proof(proj1 Initial)as(hp & buf & bs0 & tab & _ & _ & _ & Bound & _);pose proof(w2n_lt arr);lia. }
set(watch:=fun (e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n sponge_frontier<=w2n x /\forall h,heap_ptr_at e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\forall protect,sender_protected_pair u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out & p & q & tx & log & buf & dir & floor & key & _ & _ & _ & Tail & Align & _ & Sq & _ & _ & _ & Present & Layout & SB & Lower).
assert(Se:has_word e(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
destruct(sender_at_creation start e a u bs pl rows n bo arr tx log buf key mv _ M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) ToA R Bound Send MemKeep Layout (or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia) Se Present)as(Named & Hit).
exists key;split;[exact Named|intro protect;exact(present_sender_pair u tx key _ Hit)]. }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\lower<=clock e /\
inv e /\warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & ToE & TimeE & Ie & Data & AtMessage & Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_ & _ & PlEnd & _) & _);lia|].
intros h H;pose proof(proj2 Ie c C)as(_ & _ & (eh & log & buf & items & r & He & _ & _ & _ & BL & BH & _) & _).
unfold heap_ptr_at in H,He;rewrite H in He;injection He as <-.
pose proof(proj1 Ie)as(h0 & kb & bs0 & tab0 & _ & _ & _ & Bound & _);lia.
- assert(Older:forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as <-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(warming_block_rows e site bs pl rows n bo arr c prop (proj2 Ie c C) _ Data Older R0).
pose proof Catalog as((_ & _ & EndPl & _) & _);lia. }
intros protected LoProtected HiProtected (GapE & RecipientSeed & InBlock) Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx & log & buf & dir & floor & key & storage & J & B & _ & BufLo & EndB & Floor & _ & SenderQuery & StorageLo & L & Scan & Empty & SenderE & _).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached tx_body pre invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(path_code _ _ (proj1 M) _ _ At)as PreCode.
pose proof Data as((fence & h & Fence & Limit) & _);pose proof(proj1 L)as Group.
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof Catalog as((_ & _ & PlEnd & _) & _);lia).
exists tx,log,buf,dir,floor,fence,e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact Fence|split]]].
+ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) LocalSite));exact J.
+ split.
* rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ PreCode
(eq_refl:keeps_key builder_key after_builder_name tx_body=true) LocalSite));exact B.
* split;[exact EndB|split;[exact Floor|]].
destruct(AtMessage fence Fence RecipientSeed)as(msg & first_table & Named & WarmTables & Value & Origin).
pose proof(warmed_wrapper_catalog_reach e site bo arr pl rows n bs d tx log buf dir floor fence msg first_table
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid) Env) Data Older Group Scan Fence SB ltac:(lia) Floor WarmTables)as(SiteGroup & Bounded).
pose proof(warmed_wrapper_scan_seed e site bs pl rows n bo arr tx log buf d dir floor fence
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid) Env) Data Older Group Scan Fence SB ltac:(lia) Floor)as Registration.
assert(SenderRegion:message_sender_region site bs tx msg fence first_table).
{ pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(warmed_admission_sender e site bs pl rows n bo arr tx log buf msg fence first_table _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In decoder_catalog_globals];tauto)
ltac:(apply Globals;left;reflexivity) ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).
exists key;eexists;exact(conj SenderCell(conj Query(seed_owned_runtime_tables site bs tx msg fence first_table _ Owned))). }
pose proof Origin as(a0 & _ & _ & _ & _ & _ & _ & _ & _ & gas & bank & available & RegWord & BankWord & Free & Sum & Cap).
pose proof(warmed_input_recipient e site msg bs Value InBlock)as Range.
assert(EmptyEnv:gas_cell site msg 24=Word(n2w 0) ->empty_message site msg fence).
{ intro Zero;apply(warmed_creation_environment e site msg first_table fence Fence WarmTables Value Zero Origin).
- intros a PathA TimeA;apply(Count a PathA);pose proof TimeS;lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0 & Name0 & Pair).
exact(resident_lookup_word u key0 (clock site)_ (path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA)) Vis) Name0 (Pair _)). }
split;[exact SiteGroup|split;[exact Bounded|split;[exact Registration|split;[|exact(ex_intro _ msg(ex_intro _ first_table(conj Named(conj WarmTables(conj (ex_intro _ gas(conj RegWord Cap))(conj SenderRegion(conj EmptyEnv Range)))))))]]]].
pose proof Group as(h0 & os & fs & Hp0 & _ & _ & BT & TxEnd & _).
pose proof(eq_trans(eq_sym Hp0)Fence)as Eq;injection Eq as <-.
pose proof Data as(_ & _ & Dom & Byte & Globals).
assert(Storage0:storage_before site tx h0).
{ eapply(warmed_empty_storage e site bs pl rows n bo arr tx log (BuilderKeyBuffer buf) h0 storage Group Hp0 StorageLo Empty Dom).
- apply Globals;left;reflexivity.
- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
intros mv ft Warming;refine(let R:=warmed_interval_from_rows e site bs pl rows n bo arr tx log buf h0 protected Group
(GapE tx log buf Group) Hp0 LoProtected HiProtected ltac:(lia) Dom Byte _ _ _ mv ft Warming in conj(proj1 R)(conj(proj2 R)Storage0)).
-- apply Globals;cbn[List.In decoder_catalog_globals];tauto.
-- apply Globals;left;reflexivity.
-- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
assert(InvE:forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\ lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & E & T & KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H)) M (declaration_base _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia) Path Cells Sponge ltac:(lia) _ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_ & _ & PlBs & _) & _).
intros row tab Member RowSlot;pose proof(catalog_table_header_floor e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA & RowsA) & Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(warming_recipient_from_environment start e a sn s1 mv tab M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key & Named & Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qz2d3b.

Module Qz2d3c.
Import Qz18c4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e3a Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz248 Qz157f Qz1862 Qz1db.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz9ab Qz157b Qz1837 Qz188f.
Import Qz2d1b Qz2d1c Qz1580 Qzd02.
Import Qz2d1d Qz1757 Qz1756 Qz348 Qz250 Qz19a8 Qz184e Qzd73 Qzcfb Qzcf0 Qz1865.
Import Qz18b2 Qz186a Qz187d Qz187e Qz1874.
Import Qz18a5 Qz189a Qz1830 Qzb4d Qz2d1e.
Import Qz18b1.
Import Qz183a Qz1869 Qz2005 Qz13fa Qzd6c.
Import Qz2d1f Qz1866 Qz2d20.
Import Qz2d21 Qzdde.
Import Qz2d23 Qz2004 Qzf20.
Import Qz1755 Qz150d Qzd71.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* Under the guarded request invariant at a transaction entry, the journal global at any later
   invoke_message site of that transaction ends below the output block and the array. *)
Lemma guarded_journal_bound {F}(en site:state 64 F)bo arr pl rows n bs cells c log:
code en=guest_table ->transaction_request_invariant bo arr pl rows n bs cells en ->cells c ->
reached tx_body en invoke_message site ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr.
Proof.
intros C(_ & All)Cc R Js.
destruct(All c Cc)as(_ & (idx & hp & key & j & owner & tab & _ & _ & Log & _ & _ & _ & End & Gap & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ C
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) R))in Js.
rewrite Log in Js;injection Js as <-.
exact(conj End Gap).
Qed.

(* The same, with the site given by the transaction's fresh call and caller path (as in the guarded warming framework). *)
Lemma guarded_journal_bound_at {F}(en mid site:state 64 F)bo arr pl rows n bs cells c log:
code en=guest_table ->transaction_request_invariant bo arr pl rows n bs cells en ->cells c ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,mid) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n log+journal_bytes<=w2n arr+128.
Proof.
intros C Inv Cc Fresh Path Js.
assert(LocalSite:reached tx_body en invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ Path)]).
destruct(guarded_journal_bound en site bo arr pl rows n bs cells c log C Inv Cc LocalSite Js)as(E & G);lia.
Qed.
End Qz2d3c.

Module Qz2d3d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Local Abbreviation check := (function_body guestFn_check_transaction).

Theorem returning_check_regions input ctxt s0 k out s t lower key rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->has_word s(strlit "sender")key ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->w2n bs<=w2n a ->w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender SB Fl Low Buf Key Tx High Own Q L C.
destruct(ordinary_admission_account_regions input ctxt s0 k s t lower key rv D U P (reached_trans _ _ _ _ _ _ Out Site) Run Cut Sender)
as(next & last & Visit & Rest & Exit & Name & Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf cell dir floor regions SB Fl Low Buf ltac:(lia) High Q L C)as(Ln & Cn & First).
destruct(ordinary_admission_suffix_words input ctxt s0 k out next last rv bs pl rows n bo arr tx log buf cell dir floor regions D Out
(reached_trans _ _ _ _ _ _ Site Visit) Fl Low Buf Key Tx Own Rest Ln Cn)as(Lt & Ct & Words).
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame t));rewrite Exit;exact Lt|split].
- exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Ct).
- intros b len a I A Lo Hi;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Words b len a I A Lo Hi)(First b len a I A)).
Qed.
End Qz2d3d.

Module Qz2d3e.
Import Qz1a0.
Import Qz1dff.
Import Qzc4e Qz1dfb.
Import Qz1dfe.
Import Qz197.
Import Qz4b6.
Import alignment.
Import Qzd9c Qz509 Qz351.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz1df9 Qz1dfd Qz1dee Qzb5.
Import Qzd9c Qz1dfe Qz1dfc Qza0 Qz9c4.
Local Opaque evaluate guest_table guestAst function_body.
Local Definition tag_write:prog 64:=Store(increment(strlit "tx")(n2w 0))(loc "t").
Local Definition check_top:prog 64:=If(Cmp asm.NotEqual(RField 0(loc "top"))(Const(n2w 1)))(Raise(strlit "TxErr")(Const(n2w 3)))Skip.
Theorem slices_transaction_tag {F}(s b:state 64 F) tx tag:
code s=guest_table ->caller_path(binding_name "lst")slices_binding b after_tx_alloc s ->
has_word b(strlit "tx")tx ->has_word b(strlit "t")tag ->gas_cell b tx 0=Word tag.
Proof.
intros C Path Tx Tag;pose proof(caller_follows_spine _ _ _ _ _ Path)as P.
change(follows_route [seq_second;seq_second;seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second;seq_second] after_tx_alloc s slices_binding b)in P.
do 7 (let q:=fresh "q" in let u:=fresh "u" in destruct P as(q & u & [= <-] & _ & P)).
change(follows_route [seq_second;seq_second](Seq tag_write(Seq check_top slices_binding)) u5 slices_binding b)in P.
destruct P as(q & after_store & [= <-] & StoreEdge & q' & v & [= <-] & GuardEdge & _ & ->).
inversion StoreEdge;subst;inversion GuardEdge;subst.
match goal with A:evaluate(tag_write,?before)=(None,?post),B:evaluate(check_top,?post)=(None,b) |- _=>
rename A into Put;rename B into Check end.
pose proof(fallthrough_raise_guard _ _ _ _ _ Check)as B.
subst b.
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & G).
unfold has_word in Tx,Tag;rewrite Loc in Tx,Tag.
destruct(stored_word _ after_store _ (loc "t") _ tag (increment_eval _ _ tx (n2w 0) Tx) Tag Put)as(_ & Cell & _).
exact Cell.
Qed.
End Qz2d3e.

Module Qz2d3f.
Import Qz2ef.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz34b.
Import Qze3 Qzc1 Qz2e3 Qz2bb Qz2bd Qzc0 Qz112 Qz8e.
Import alignment.
Import Qzca4 Qz1df9 Qz1dfa Qz10ee Qz311 Qz351 Qz509 Qz17f3.
Import Qz1dfc Qz1dff Qz2e3 Qzd9c.
Local Abbreviation choice:=(Seq decode_recipient_choice(Seq write_recipient recipient_suffix)).
Local Opaque evaluate guest_table guestAst.
Local Example choice_scoped:prefix_target recipient_mark [strlit "t"; strlit "tx"]after_slices=Some choice.
Proof. reflexivity. Qed.
Local Lemma tag_before_choice {F}:@record_prefix_frame 8 F(before_mark recipient_mark after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name recipient_mark rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply ProofBatch0086.Qz1dfc.prefix_read;reflexivity|
apply ProofBatch0086.Qz1dfc.prefix_store;split;vm_compute;discriminate ||reflexivity|
apply ProofBatch0086.Qz1dfc.prefix_seq;[reflexivity| |]|apply ProofBatch0086.Qz1dfc.prefix_if|
apply ProofBatch0086.Qz1dfc.prefix_decl;[discriminate|]|
apply ProofBatch0086.Qz1dfc.prefix_framed_call;[lia|first [exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]]|
apply ProofBatch0086.Qz1dfc.prefix_bind;[lia|discriminate|exact(@bytes_item_frame F)|]].
Qed.
Theorem tag_at_recipient_choice {F}(en b:state 64 F) tx hp fp sp:
mapped en ->has_word en(strlit "tx")tx ->aligned 3 tx ->arena_pointers en hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
caller_path recipient_mark choice b after_slices en ->
gas_cell b tx 0=gas_cell en tx 0 /\FLOOKUP(locals b)(strlit "t")=FLOOKUP(locals en)(strlit "t").
Proof.
intros M T A P O Fit Route;split.
- destruct(before_mark_state _ _ _ _ _ Route)as(z & E & Data).
destruct(tag_before_choice en z tx hp fp sp M P O T A Fit E)as(_ & Words).
unfold gas_cell;rewrite <-(f_equal fst Data:memory z=memory b),Words;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- exact(checked_path_slots _ _ _ _ _ _ Route choice_scoped _ (or_introl eq_refl)).
Qed.
End Qz2d3f.

Module Qz2d40.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz197 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Ast.
Import Qzb7 Qz1cc Qzb5 Qz1e Qz128 Qz171 Qz99.
Import Qz1ded.
Import Qz1dee Qz3dd Qz3c5 Qz24e Qz2e3 Qz1df8 Qz1d5 Qz2c1 Qz1db Qz209.
Import Qz1df9.
Local Opaque evaluate guest_table guestAst recipient_suffix.
Lemma setcode_recipient_value {F}(s t:state 64 F) tx arr j count lo hi (tab:word 64):
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "arr")arr ->has_word s(strlit "k")(n2w j) ->
has_word s(strlit "t")(n2w 4) ->bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->
evaluate(decode_recipient_choice,s)=(None,t) ->
has_word t(strlit "tx")tx /\exists key,has_word t(strlit "w")key /\lo<=w2n key /\w2n key+27<=w2n tab.
Proof.
intros M Tx A K Tag Rows J End Run.
assert(Guard:eval s recipient_guard=Some(ValWord(n2w 1))).
{ change(eval s(Cmp NotLower (loc "t")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)));cbn[eval loc];rewrite Tag;reflexivity. }
unfold decode_recipient_choice in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
change(evaluate(read_recipient_arm true,s)=(None,t))in Run.
destruct(width_call_result _ _ _ _ Run)as(vs & pc & ls & sh & val & z & Args & L & Body & ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as <-.
split;[apply bind_other;[discriminate|exact Tx]|].
unfold lookup_code in L;rewrite(proj1 M),fixed_bytes_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(address_from_descriptor_table en z arr count lo hi j tab val M ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) Rows J End Body)as(key & -> & Range).
exists key;exact(conj(bind_same _ _ _)Range).
Qed.
End Qz2d40.

Module Qz2d41.
Import Qzaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz197 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Ast.
Import Qzb7 Qz1cc Qzb5 Qz1e Qz128 Qz171 Qz99.
Import Qz1ded.
Import Qz1dee Qz3dd Qz3c5 Qz24e Qz2e3 Qz1df8 Qz1d5 Qz2c1 Qz1db Qz209.
Import Qz1df9 Qz1dfc Qzca4 Qz3c4 Qz2ef Qz311 Qz34b Qz348 Qz3c6 Qz1f1.
Import alignment.
Local Opaque evaluate guest_table guestAst recipient_suffix.
Import Qz2d40 Qzc0.
Local Example returns_tx:returns_local(strlit "tx")recipient_suffix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_recipient_tag {F}(s t:state 64 F):
evaluate(decode_recipient_choice,s)=(None,t) ->exists tag,has_word s(strlit "t")tag.
Proof.
unfold decode_recipient_choice;rewrite evaluate_eqn;cbn[evaluate_body].
change(recipient_guard)with(Cmp NotLower (loc "t")(panLang.Const(n2w 3))).
cbn[eval loc];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:E;try discriminate.
intros _;exists w;exact E.
Qed.
Theorem typed_recipient_choice_returns {F}(b fin:state 64 F) ret tx arr j count lo hi (tab hp fp sp:word 64):
mapped b ->evaluate(Seq decode_recipient_choice(Seq write_recipient recipient_suffix),b)=(Some(panSem.Return ret),fin) ->
has_word b(strlit "tx")tx ->has_word b(strlit "arr")arr ->has_word b(strlit "k")(n2w j) ->
bounded_descriptors b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->
arena_pointers b hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
(exists tag,has_word b(strlit "t")tag) /\gas_cell fin tx 0=gas_cell b tx 0 /\
(has_word b(strlit "t")(n2w 4) ->exists key,ret=ValWord tx /\gas_cell fin tx 152=panSem.Word key /\lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(returning_sequence decode_recipient_choice _ b fin ret eq_refl Exec)as(c & Read & Rest).
destruct(returning_sequence write_recipient _ c fin ret eq_refl Rest)as(after & Put & Tail).
assert(Choice:@record_prefix_frame 8 F decode_recipient_choice).
{ unfold decode_recipient_choice;apply ProofBatch0086.Qz1dfc.prefix_if;unfold read_recipient_arm,width_call;
apply ProofBatch0086.Qz1dfc.prefix_framed_call;try lia;[apply fixed_item_frame|apply to_item_frame]. }
destruct(Choice b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc & Prev).
assert(T:has_word c(strlit "tx")tx)by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") decode_recipient_choice eq_refl _ _ _ Read Logic.I);exact Tx).
assert(Ta:has_word after(strlit "tx")tx)by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact T).
assert(Pa:arena_pointers after hp fp sp)by(unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ Put));exact Pc).
pose proof(recipient_tail_preserves_record after fin tx hp fp sp ret (mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Read Mb))
Ta Al Pa O Fit Tail)as Keep.
assert(F152:w2n(tx+n2w 152)%w=w2n tx+152)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(F0:w2n(tx+n2w 0)%w=w2n tx)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
split;[exact(decoder_recipient_tag _ _ Read)|split].
- unfold gas_cell;rewrite Keep by lia.
rewrite(store_above c after _ _ (tx+n2w 152)%w (w2n tx+8)(mapped_preserved _ _ _ _ Read Mb)(increment_eval c _ tx (n2w 152) T)ltac:(lia) Put)by lia.
apply Prev;lia.
- intros Tag;destruct(setcode_recipient_value b c tx arr j count lo hi tab Mb Tx A K Tag Rows J End Read)as(_ & key & W & Bounds).
destruct(stored_word c after _ (loc "w") _ key (increment_eval c _ tx (n2w 152) T) W Put)as(_ & Cell & _).
exists key;split;[eapply(returns_local_sound _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold gas_cell;rewrite Keep by lia;exact Cell.
Qed.
End Qz2d41.

Module Qz2d42.
Import Qz1a0.
Import Qz1dff.
Import Qzc4e Qz1dfb.
Import Qz1dfe.
Import Qz197.
Import Qz4b6.
Import alignment.
Import Qzd9c Qz509 Qz351.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz1df9 Qz1dfd Qz1dee Qzb5.
Local Example read_path:prefix_target recipient_mark [strlit "tx";strlit "lst"] after_slices=
Some(Seq decode_recipient_choice(Seq write_recipient recipient_suffix)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark recipient_mark after_slices)=true /\
call_global_check heap_key(enabled decoder_heap_readers)(before_mark recipient_mark after_slices)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match after_slices with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq decode_recipient_choice(Seq write_recipient recipient_suffix).
Local Example arr_path:unique_route(spine_route recipient_mark after_arr) recipient_mark after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F) arr count:
code s=guest_table ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
caller_path recipient_mark at_recipient t after_slices s ->has_word t(strlit "arr")arr.
Proof.
intros C L P;pose proof(caller_follows_spine _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route recipient_mark after_arr)after_slices s at_recipient t)in Path.
destruct Path as(q & u & [= <-] & Edge & Tail).
assert(A:has_word u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn [eval]in H;rewrite L in H;injection H as <- end;apply bind_same. }
unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "arr") u t arr_path eq_refl (child_code _ _ _ _ C Edge) Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F) arr count fields:
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
has_word s(strlit "nfields")fields ->caller_path recipient_mark at_recipient t after_slices s ->count=fields.
Proof.
intros L N P;pose proof(caller_follows_spine _ _ _ _ _ P)as Path.
destruct Path as(q & u & [= <-] & Edge & q' & v & [= <-] & Check & Tail).
assert(Names:forall name,name<>strlit "arr" ->FLOOKUP(locals u)name=FLOOKUP(locals s)name).
{ inversion Edge;subst;intros name Ne;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
inversion Check;subst;match goal with H:evaluate(If _ _ _,_)=(None,_)|-_=>rename H into Test end.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test.
rewrite(Names(strlit "lst")ltac:(discriminate)),(Names(strlit "nfields")ltac:(discriminate)),L,N in Test.
destruct(classical_dec(count=fields))as[Eq|Ne];[exact Eq|].
change((if negb(bool_decide((if negb(bool_decide(count=fields)) then n2w 1 else n2w 0)= (n2w 0:word 64))) then evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)else evaluate(Skip,u))=(None,v))in Test.
destruct(bool_decide(count=fields))eqn:C in Test;[apply bool_decide_spec in C;contradiction|].
change(evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)=(None,v))in Test;rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test;repeat match type of Test with context[match ?x with _=>_ end]=>destruct x in Test end;discriminate.
Qed.
Local Lemma materialized_args {F}(en:state 64 F) name body pc params sh (p rem:word 64):
FLOOKUP guest_table name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->
lookup_code guest_table name [ValWord p;ValWord rem]=Some(pc,(params,sh)) ->
has_word(set_locals params en)(strlit "p")p /\has_word(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F) args params sh h f sp p rem out:
mapped en ->arena_pointers en h f sp ->ordered_arenas h f sp ->w2n p+w2n rem<=w2n h ->
args=[ValWord p;ValWord rem] ->
lookup_code guest_table slices_name args=Some(function_body guestFn_rlp_list_to_slices,(params,sh)) ->
evaluate(function_body guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->
exists count,out=panSem.RStruct[ValWord h;ValWord count] /\bounded_descriptors mid h (w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound -> Look Run.
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args (dec_clock en) _ _ _ _ _ p rem Fn Look)as(Par & Length).
exact(returned_slice_descriptors (set_locals params(dec_clock en)) mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(binding_name "tx")[strlit "p";strlit "len"]rlp_decoder=Some transaction_alloc.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled decoder_heap_readers)(before_mark(binding_name "tx")rlp_decoder)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz2d3e Qz2d3f Qz2d41.
Theorem allocated_recipient_with_tag {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists b pre tx arr count j,reached rlp_decoder s slices_binding b /\reached rlp_decoder s decode_recipient_choice pre /\has_word pre(strlit "tx")tx /\
FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\
has_word pre(strlit "arr")arr /\has_word pre(strlit "k")(n2w j) /\3<=j<=5 /\j<w2n count /\(forall p len base,has_word s(strlit "p")p ->has_word s(strlit "len")len ->heap_ptr_at s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx /\w2n tx+400<=w2n arr /\envelope_top b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->bounded_descriptors pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi (tab:word 64),
bounded_descriptors pre arr (w2n count) lo hi ->hi+7<=w2n tab ->
exists key,ret=ValWord tx /\gas_cell t tx 152=panSem.Word key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab) /\
(gas_cell t tx 0=Word(n2w 4) -> lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as (First & Second & _ & Heap2 & _);destruct read_checks as(Third & Heap3).
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & _ & Bind1).
destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path1 First M Arenas) as (tx & fp & sp & P & O).
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated tx fp sp v (proj1 Ma) P O L Alloc) as (-> & Room & P1 & O1 & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first(strlit "tx")tx) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path2 Second M1 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P1 O1))))) as (h & f & sp' & Pb & Ob).
pose proof(prefix_heap_slot _ _ _ _ _ Path2 (proj1 M1) Heap2) as H1.
assert(Hh:h=heap_next tx(n2w 400)).
{ pose proof(proj1 Pb) as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h)) in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h)) in H;rewrite(proj1 P1) in H;injection H;auto. }
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact T1).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(bounded_slices_frame (set_locals params(dec_clock b)) mid h f sp' out Mb Pb Ob Slices) as (n & -> & _ & SliceRoom & P2 & O2 & (_ & _ & BelowSlice) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ (set_locals params(dec_clock b)) _ _ Slices Mb).
destruct(checked_prefix_path _ _ _ _ read_path _ _ _ _ _ R3 Body) as (pre & last & Path3 & R & Slots3 & End).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path3 Third M2 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P2 O2))))) as (hp & ff & ss & P3 & O3).
pose proof(prefix_heap_slot _ _ _ _ _ Path3 (proj1 M2) Heap3) as H2.
assert(Hp:hp=heap_next h(n2w(w2n n*16))) by (pose proof(proj1 P3) as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp)) in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp)) in H;rewrite(proj1 P2) in H;injection H;auto).
assert(Tp:has_word pre(strlit "tx")tx) by (unfold has_word;rewrite(Slots3 _ (or_introl eq_refl));unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp) by (change(w2n(n2w 400:word 64)) with 400 in Room;subst h hp;lia).
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (e2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
(* Recover the exit frames of the two successful declaration calls. *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args) by congruence end;subst args'.
assert(FnEq:fn'=function_body guestFn_rlp_list_to_slices) by congruence;assert(ParamEq:params'=params) by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in End';rewrite Body in End';injection End' as <-.
destruct reflected_field_count as(_b & Fields & ->).
destruct(Fields F first b Logic.I Path2)as(nf & Name & NF).
assert(NF2:has_word second(strlit "nfields")nf)by(unfold second,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct reflected_recipient_index as(_b & Index & ->).
destruct(Index F second pre Logic.I Path3)as(i & Ki & IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _ (or_intror(or_introl eq_refl)));unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:has_word pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n (proj1 M2));[unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+ intros src bytes base PS LS Base Pos Bound.
pose proof(checked_path_slots _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:has_word first(strlit "p")src)by(unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs (strlit "p")(or_introl eq_refl));exact PS).
assert(LF:has_word first(strlit "len")bytes)by(unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs (strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(prefix_heap_slot _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(envelope_slice_origin F first b src bytes M1 PF LF Pos Bound Path2)]].
+ intros p rem V1 V2 Range;cbn [extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence) Known Slices)as(num & Num & Rows);injection Num as <-.
apply(read_prefix_descriptors second pre tx h (w2n n) (heap_next h(n2w(w2n n*16))) f sp' _ _ M2 P2 O2);[unfold second,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+ intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(recipient_choice_returns pre last ret tx h (w2n i) (w2n n) lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki) Rows J Limit Al P3 O3 Before)as(key & Ret & W & Bounds).
pose proof(f_equal fst (eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold gas_cell;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(typed_recipient_choice_returns pre last ret tx h (w2n i) (w2n n) lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki) Rows J Limit Al P3 O3 Before)
as((tag & NameTag) & Field & Fixed).
assert(Tsecond:has_word second(strlit "tx")tx)by(unfold second,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(tag_at_recipient_choice second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite <-Hp) Path3)as(Header & Local).
assert(TagB:has_word b(strlit "t")tag).
{ unfold has_word in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(slices_transaction_tag first b tx tag (proj1 M1) Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold gas_cell in Is4;rewrite EndMem in Is4.
change(gas_cell last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(gas_cell b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' & _ & W' & Lower & Upper);rewrite W in W';injection W' as <-;auto.
Qed.






Theorem decoder_recipient_with_type {F}(s t:state 64 F) ret src bytes base:
mapped s ->guest_arenas s ->has_word s(strlit "p")src ->has_word s(strlit "len")bytes ->
heap_ptr_at s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->
evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n src<=w2n key /\w2n key+27<=w2n src+w2n bytes+7) /\
(gas_cell t base 0=Word(n2w 4) ->w2n src<=w2n key).
Proof.
intros M A P L H Pos Fit Run;destruct(allocated_recipient_with_tag s t ret M A Run)as(b & pre & tx & arr & n & j & _ & _ & _ & _ & _ & _ & _ & _ & Origin & Cells & Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> & Room & flag & data & sz & tail & Top & Lower & End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _ (n2w limit)(Cells data sz V1 V2 ltac:(lia)) ltac:(rewrite End,Cast;reflexivity ||lia))as(key & Ret & W & Bounds & Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag);lia]]];destruct Bounds as[Z|(D & E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
End Qz2d42.

Module Qz2d43.
Import Qz1a0.
Import Qz1dff.
Import Qzc4e Qz1dfb.
Import Qz1dfe.
Import Qz197.
Import Qz4b6.
Import alignment.
Import Qzd9c Qz509 Qz351.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz1df9 Qz1dfd Qz1dee Qzb5.
Import Qz2d42.
Local Lemma transaction_input_locals {F}(en:state 64 F) name body pc params sh (p len:word 64):
FLOOKUP guest_table name=Some([(strlit "p",One);(strlit "len",One)],(body,One)) ->
lookup_code guest_table name [ValWord p;ValWord len]=Some(pc,(params,sh)) ->
has_word(set_locals params en)(strlit "p")p /\has_word(set_locals params en)(strlit "len")len.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];split;reflexivity|discriminate]. Qed.
Lemma returning_envelope_nonempty {F}(s t:state 64 F) len rv:
has_word s(strlit "len")len ->evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->0<w2n len.
Proof.
intros Len Run;destruct(N.eq_dec(w2n len)0)as[Zero|Pos];[|lia].
assert(Eq:len=n2w 0)by(rewrite <-(n2w_w2n len),Zero;reflexivity);subst len.
lazymatch eval hnf in rlp_decoder with Seq ?p ?q=>destruct(seq_return_after p q s t rv (Qz137.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) p eq_refl) Run)as(u & Guard & _) end.
rewrite evaluate_eqn in Guard;cbn [evaluate_body eval]in Guard;rewrite Len in Guard.
change(evaluate(Raise(strlit "TxErr")(Const(n2w 1)),s)=(None,u))in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;
repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x in Guard end;discriminate.
Qed.
Theorem transaction_recipient_with_type {F}(s t:state 64 F)rv p len base:
mapped s ->guest_arenas s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
heap_ptr_at s base ->w2n p+w2n len<=w2n base ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n p+w2n len+7) /\
(gas_cell t base 0=Word(n2w 4) ->w2n p<=w2n key).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st) in * end.
rewrite evaluate_eqn in T;cbn [evaluate_body] in T;rewrite fix_clock_evaluate in T.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in T;cbn [evaluate_body] in T.
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate T].
assert(C:code caller=guest_table) by apply M.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(evaluate(rlp_decoder,set_locals ls(dec_clock caller))) as [[res|] child] eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _) in T;[discriminate T|];destruct(is_valid_value _ _ _ _) in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn [evaluate_body eval set_kvar set_var set_locals locals] in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _) in T;[injection T as <- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn [extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(transaction_input_locals (dec_clock caller) _ _ _ _ _ p len Fn L)as(Pin & Lin).
destruct(Aren)as(hp & fp & sp & Ptr & Ord).
assert(Ain:guest_arenas(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(decoder_recipient_with_type (set_locals ls(dec_clock caller)) child _ p len base M Ain Pin Lin H (returning_envelope_nonempty _ _ _ _ Lin Call) Fit Call).
- destruct(bool_decide _) in T;[destruct(FLOOKUP _ _) in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn (Raise _ _)) in T;cbn [evaluate_body] in T;destruct(FLOOKUP _ _) in T;[|discriminate T];destruct(eval _ _) in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.
Theorem transaction_recipient_in_input {F}(s t:state 64 F)rv p len base:
mapped s ->guest_arenas s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
heap_ptr_at s base ->w2n p+w2n len<=w2n base ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n p+w2n len+7).
Proof.
intros M Aren P Len H Fit Run;destruct(transaction_recipient_with_type s t rv p len base M Aren P Len H Fit Run)as(key & V & W & B & _);exists key;auto.
Qed.
End Qz2d43.

Module Qz2d44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Definition iteration_pointer_address:exp 64:=Op Add[loc "ptxs";scaled_index].
Definition iteration_length_address:exp 64:=Op Add[loc "ptxs";scaled_index;panLang.Const(n2w 8)].
Lemma iteration_span_arguments {F}(s:state 64 F) arr n j pl vs:
has_word s(strlit "ptxs")arr ->has_word s(strlit "i")(n2w j) ->j<n ->
descriptors_below_payload s arr n pl ->extra.OPT_MMAP(eval s)decode_args=Some vs ->
exists p len,vs=[ValWord p;ValWord len] /\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p & len & P & L & _ & Range).
assert(Pa:eval s iteration_pointer_address=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(indexed_eval s _ _ arr (n2w j) 16 Arr I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s iteration_length_address=Some(ValWord(tx_length_cell arr j))).
{ cbn[iteration_length_address scaled_index loc eval extra.OPT_MMAP];rewrite Arr,I;
change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(tx_length_cell arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold tx_length_cell;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One iteration_pointer_address;panLang.Load One iteration_length_address]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One iteration_pointer_address))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One iteration_length_address))as[b|]eqn:B;[|discriminate].
pose proof(successful_descriptor_load s _ _ _ _ Pa P A)as ->;pose proof(successful_descriptor_load s _ _ _ _ La L B)as ->;injection Args as <-;exists p,len;auto.
Qed.
End Qz2d44.

Module Qz2d45.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f.
Theorem decoder_before_dispatch_binding {F}(start u:state 64 F):mapped start ->reached Qz15.entry_call start tx_call u ->
exists iter ls rv last,reached Qz15.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz1d0.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
FLOOKUP(locals u)(strlit "tx")=Some rv /\ globals u=globals last /\memory u=memory last /\memaddrs u=memaddrs last /\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(recover_route _ _ _ _ start u iteration_dispatch_route (proj1 M) Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid)) by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont) by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At) as Mi.
destruct(installed_binding_edge [seq_second;seq_first] tx_dispatch_mark _ _ _ _ _ tx_call iter cont iteration_dispatch_route (proj1 Mi) Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2d45.

Module Qz2d46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qz45e Qzca8 Qz2d43 Qzc8f Qz2d44 Qzc07.
Import Qz19a3 Qz2d45.
Theorem dispatch_decoder_recipient_with_type {F}(start u:state 64 F):
mapped start ->reached Qz15.entry_call start tx_call u ->
(forall iter,reached Qz15.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz15.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base /\w2n key+20<=w2n p+w2n len) /\
(gas_cell u base 0=Word(n2w 4) ->w2n p<=w2n key) /\w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Qz2d45.decoder_before_dispatch_binding start u M R)as(iter & ls & rv & last & At & Path & Enter & Run & Tx & G & Mem & Dom & I).
destruct(Bounds iter At Path)as(arr & n & j & pl & base & Arr & Ord & J & Rows & Aren & Hp & Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs & Args & L & Tick);destruct(iteration_span_arguments iter arr n j pl vs Arr Ord J Rows Args)as(p & len & -> & End).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(Qz2d43.transaction_input_locals (dec_clock iter) _ _ _ _ _ p len Fn L)as(P & Len).
assert(Ain:guest_arenas(set_locals ls(dec_clock iter)))by(destruct Aren as(h & f & sp & Gs & Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(transaction_recipient_with_type (set_locals ls(dec_clock iter)) last rv p len base Mi Ain P Len Hp ltac:(lia) Run)as(key & -> & Cell & Safe & Typed).
destruct Aren as(old & fp & sp & Ptr & OrdA);unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
destruct(Rows j J)as(q & bytes & _ & _ & Low & High).
destruct(decoder_prior_word (set_locals ls(dec_clock iter)) last old fp sp _ (n2w 0) Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia) Run)
as(next & Last & OrdN & Room & _).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold gas_cell in *;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold gas_cell;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold arena_pointers;rewrite G;exact Last|auto].
Qed.

Theorem dispatch_decoder_recipient_span_on_path {F}(start u:state 64 F):
mapped start ->reached Qz15.entry_call start tx_call u ->
(forall iter,reached Qz15.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz15.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base /\w2n key+20<=w2n p+w2n len) /\
w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(dispatch_decoder_recipient_with_type start u M R Bounds)
as(iter & p & len & base & key & Path & At & Args & Hp & Tx & Cell & K & _ & Rest).
exists iter,p,len,base,key;exact(conj Path(conj At(conj Args(conj Hp(conj Tx(conj Cell(conj K Rest))))))).
Qed.

Theorem dispatch_decoder_recipient_on_path {F}(start u:state 64 F):
mapped start ->reached Qz15.entry_call start tx_call u ->
(forall iter,reached Qz15.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz15.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base) /\
w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(dispatch_decoder_recipient_span_on_path start u M R Bounds)
as(iter & p & len & base & key & Path & At & Args & Hp & Tx & Cell & K & Rest).
exists iter,p,len,base,key;split;[exact Path|split;[exact At|split;[exact Args|split;[exact Hp|split;[exact Tx|split;[exact Cell|]]]]]].
split;[destruct K as[Zero|(Low & High & _)];auto|exact Rest].
Qed.
End Qz2d46.

Module Qz2d47.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc91 Qz1d5.
Import Qz3c4 Qz45e Qz1a0 Qz96.
Definition process_recipient_layout {F}(s:state 64 F) tx key:=
has_word s(strlit "tx")tx /\gas_cell s tx 152=panSem.Word key /\
(key=n2w 0 \/w2n key+27<=w2n tx) /\w2n sponge_frontier<=w2n tx /\
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp.
End Qz2d47.

Module Qz2d48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc91 Qz1d5.
Lemma process_call_transaction {F}(s en:state 64 F) tx:
code s=guest_table ->has_word s(strlit "tx")tx ->child_run tx_call s tx_body en ->has_word en(strlit "tx")tx.
Proof.
intros C Tx Edge;unfold tx_call in Edge;inversion Edge;subst.
match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _)end.
cbn [extra.OPT_MMAP loc eval]in A;rewrite Tx in A;destruct(FLOOKUP(locals s)(strlit "i"))as[i|]in A;[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
reflexivity.
Qed.
End Qz2d48.

Module Qz2d49.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz30c Qz2d46 Qz2d44 Qz19a3 Qzc91 Qz2d47 Qz2d48 Qz45e.

Lemma bounded_iteration_pointer {F}(s:state 64 F)p len:
iteration_input_bounded s ->extra.OPT_MMAP(eval s)decode_args=Some[ValWord p;ValWord len] ->
w2n sponge_frontier<=w2n p.
Proof.
intros(arr & n & j & pl & base & Arr & I & J & Rows & _) Args.
destruct(Rows j J)as(ptr & size & P & L & Floor & Range).
assert(Pa:eval s iteration_pointer_address=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(indexed_eval s _ _ arr (n2w j) 16 Arr I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One iteration_pointer_address;panLang.Load One iteration_length_address]=Some[ValWord p;ValWord len])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One iteration_pointer_address))as[a|]eqn:A;[|discriminate].
destruct(eval s(panLang.Load One iteration_length_address))as[b|];[|discriminate].
rewrite(successful_descriptor_load s _ _ _ _ Pa P A)in Args;injection Args as -> _;exact Floor.
Qed.

Theorem process_recipient_warming_origin {F}(start en:state 64 F) lower (floor:N):
mapped start ->reached Qz15.entry_call start tx_body en ->
lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter /\forall hp,heap_ptr_at iter hp ->floor<=w2n hp) ->
exists tx key,floor<=w2n tx /\process_recipient_layout en tx key /\aligned 3 tx /\(key=n2w 0 \/w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Bounds;destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
assert(OnPath:forall iter,reached Qz15.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->
iteration_input_bounded iter /\forall hp,heap_ptr_at iter hp ->floor<=w2n hp).
{ intros iter Site To;apply Bounds;[pose proof(path_clock_bound _ _ _ _ To);lia|exact Site]. }
destruct(dispatch_decoder_recipient_on_path start u M At (fun iter Site To=>proj1(OnPath iter Site To)))
as(iter & p & len & tx & key & To & Site & Args & Hp & Tx & Cell & K & Low & hp & fp & sp & Ptr & Ord & Fit).
destruct(OnPath iter Site To)as(Bd & Size).
pose proof(bounded_iteration_pointer iter p len Bd Args)as Floor.
assert(Al:aligned 3 tx).
{ destruct Bd as(arr & n & j & pl & base & _ & _ & _ & _ & (h & f & sp0 & P & O) & _).
unfold heap_ptr_at in Hp;rewrite(proj1 P)in Hp;injection Hp as <-;exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))). }
exists tx,key;split;[exact(Size tx Hp)|];split;[|split;[exact Al|]];[|destruct K as[Zero|Range];[left;exact Zero|right;lia]].
split;[exact(process_call_transaction u en tx (proj1(path_mapped _ _ _ _ M At)) Tx Edge)|].
split;[unfold gas_cell in *;rewrite Mem;exact Cell|split;[destruct K;[now left|right;lia]|split;[exact Low|]]].
exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|auto].
Qed.



Theorem creation_recipient_excludes_setcode {F}(start en:state 64 F) lower tx:
mapped start ->reached Qz15.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->gas_cell en tx 152=panSem.Word(n2w 0) ->gas_cell en tx 0<>panSem.Word(n2w 4).
Proof.
intros M R Cut Input Name Zero Is4.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
assert(Bounds:forall iter,reached Qz15.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter).
{ intros iter Site To;apply Input;[pose proof(path_clock_bound _ _ _ _ To);lia|exact Site]. }
destruct(dispatch_decoder_recipient_with_type start u M At Bounds)as(iter & p & len & base & key & To & Site & Args & Hp & Tx & Cell & _ & Typed & _).
pose proof(process_call_transaction u en base (proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold has_word in Name,Bound;rewrite Name in Bound;injection Bound as <-.
unfold gas_cell in Zero,Is4,Cell,Typed;rewrite Mem in Zero,Is4.
rewrite Zero in Cell;injection Cell as <-.
specialize(Typed Is4);pose proof(bounded_iteration_pointer iter p len (Bounds iter Site To)Args)as Floor.
change(w2n p<=0)in Typed;change(w2n sponge_frontier)with 2701132496 in Floor;lia.
Qed.
End Qz2d49.

Module Qz2d4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import alignment.
Import Qz19ba Qzd6a Qzd39 Qz432 Qz2d49 Qz2d47 Qz19a3 Qz45e.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz15.entry_call start lower.
Hypothesis P:saved_pair_words Qz15.entry_call start lower.
Hypothesis Seed:forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.

Lemma guarded_iteration iter:reached Qz15.entry_call start tx_iteration iter ->lower<=clock iter ->guard iter.
Proof.
intros At Cut;destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(init & j & R & Hist).
apply(guarded_transaction_frame first bo arr pl rows n bs ws head (dec_clock head) eq_refl).
refine(prior_iteration_invariant start lower guard (guarded_transaction_frame first bo arr pl rows n bs ws) _ Body init head j M R Hist _ (Seed init R)).
- intros u v rv Site Run T (Mu & [Out Cat] & Word & Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+ exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
+ intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
- change(lower<=clock head-1)in Cut;lia.
Qed.

Theorem guarded_decoder_origin en:
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
exists tx key,w2n arr+128<=w2n tx /\process_recipient_layout en tx key /\aligned 3 tx /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key).
Proof.
intros At Cut Input;apply(process_recipient_warming_origin start en lower _ M At Cut).
intros iter Time Site;split;[exact(Input iter Time Site)|].
destruct(guarded_iteration iter Site Time)as(_ & [Out _] & _).
destruct Out as(h & buf & block & tab & _ & _ & _ & _ & (_ & _ & (top & Ptr & Bound) & _) & _).
intros hp H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Guarded.
End Qz2d4a.

Module Qz2d4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import alignment.
Import Qz19ba Qzd6a Qzd39 Qz432 Qz2d49 Qz2d47 Qz19a3 Qz45e.
Import Qz2d4a Qz1864 Qzb4d Qz17f3 Qz50a Qzbfd Qz2223.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz15.entry_call start lower.
Hypothesis P:saved_pair_words Qz15.entry_call start lower.
Hypothesis Seed:forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.



End Guarded.
End Qz2d4b.

Module Qz2d4c.
Import Qz255.
Import Qz2ef.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz34b.
Import Qze3 Qzc1 Qz2e3 Qz2bb Qz2bd Qzc0 Qz112 Qz8e.
Import alignment.
Import Qzca4 Qz1df9 Qz1dfa Qz10ee Qz311 Qz351 Qz509 Qz17f3.
Import Qz18d9 Qz1257 Qz1255 Qz3c9.
Import Qz1dfb Qz18d8 Qzd9 Qz2bc.
Definition clear_tx:=Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]:prog 64.
Definition save_input off k:=Store(increment tx_key(n2w off))(Var Local k):prog 64.
Example clear_to_extent:after_tx_alloc=Seq clear_tx(Seq(save_input 384(strlit "p"))(Seq(save_input 392(strlit "len"))after_source_extent)).
Proof. reflexivity. Qed.

Theorem clear_access_fields {F}(s t:state 64 F) tx hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->aligned 3 tx ->
w2n tx+400<=w2n hp ->evaluate(clear_tx,s)=(None,t) ->
globals t=globals s /\locals t=locals s /\zero_words_before t tx 50.
Proof.
intros M A O T Al Fit E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & v & mid & Args & Look & Run & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
destruct(clear_word_call s mid 400 tx pc ls sh v ltac:(vm_compute;reflexivity) eq_refl (proj1 M) Look Al ltac:(pose proof(w2n_lt hp);lia) Run)as(G & _).
split;[exact G|split;[reflexivity|]].
unfold lookup_code in Look;rewrite(proj1 M),memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
refine(zeroed_word_range 400 (set_locals (FEMPTY |++ [(strlit "dst",ValWord tx);(strlit "n",ValWord(n2w 400))])(dec_clock s)) mid tx v ltac:(vm_compute;reflexivity) eq_refl _ _ Al ltac:(pose proof(w2n_lt hp);lia) Run).
Unshelve. all:unfold has_word;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord tx) |+ (strlit "n",ValWord(n2w 400)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem envelope_access_fields {F}(s b:state 64 F) tx hp fp sp ptr len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->aligned 3 tx ->
w2n tx+400<=w2n hp ->has_word s(strlit "p")ptr ->has_word s(strlit "len")len ->
caller_path(binding_name "lst")slices_binding b after_tx_alloc s ->
forall off,off=208 \/off=216 ->gas_cell b tx off=panSem.Word(n2w 0).
Proof.
intros M A O T Al Fit Ptr Len Path off Which;rewrite clear_to_extent in Path.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(u & Clear & Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(v & PutP & Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(w & PutN & Tail).
destruct(clear_access_fields s u tx hp fp sp M A O T Al Fit Clear)as(Gu & Lu & Zero).
assert(Tu:has_word u tx_key tx)by(unfold has_word;rewrite Lu;exact T).
assert(Pu:has_word u(strlit "p")ptr)by(unfold has_word;rewrite Lu;exact Ptr).
destruct(stored_word u v _ (Var Local(strlit "p")) _ ptr (increment_eval _ _ _ (n2w 384) Tu) Pu PutP)as(_ & _ & Kp).
destruct(store_keeps_bindings _ _ _ _ PutP)as(Lv & Gv).
assert(Tv:has_word v tx_key tx)by(unfold has_word;rewrite Lv;exact Tu).
assert(Nv:has_word v(strlit "len")len)by(unfold has_word;rewrite Lv,Lu;exact Len).
destruct(stored_word v w _ (Var Local(strlit "len")) _ len (increment_eval _ _ _ (n2w 392) Tv) Nv PutN)as(_ & _ & Kn).
destruct(store_keeps_bindings _ _ _ _ PutN)as(Lw & Gw).
assert(Tw:has_word w tx_key tx)by(unfold has_word;rewrite Lw;exact Tv).
assert(Aw:arena_pointers w hp fp sp)by(unfold arena_pointers;rewrite Gw,Gv,Gu;exact A).
assert(Mw:mapped w)by exact(mapped_preserved _ _ _ _ PutN(mapped_preserved _ _ _ _ PutP(mapped_preserved _ _ _ _ Clear M))).
destruct(before_mark_state _ _ _ _ _ Tail)as(z & Run & Same).
destruct(checked_envelope_header_cells w z tx hp fp sp Mw Aw O Tw ltac:(intros x sh Bad;discriminate) Fit Run)as(_ & Keep).
assert(Off:w2n(tx+n2w off)%w=w2n tx+off)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
unfold gas_cell;rewrite<-(f_equal fst Same:memory z=memory b),(Keep (tx+n2w off)%w ltac:(lia) ltac:(lia)),Kn,Kp.
- destruct Which as[->| ->];[exact(Zero 26 ltac:(lia))|exact(Zero 27 ltac:(lia))].
- intro E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2d4c.

Module Qz2d4d.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qzb8 Qzb5 Qzc4e Qz1252 Qz8e Qz18d8 Qz1cbf.
Example nfields_range:pvrange(strlit "nfields")(binding_name "lst")after_tx_alloc 0 18446744073709551615=Some(9,14).
Proof. vm_compute;reflexivity. Qed.

Import Qz2d4c.
Theorem decoder_list_fields_cleared {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists(second last:state 64 F) tx h cnt fp sp,(forall off,off=208 \/off=216 ->gas_cell second tx off=panSem.Word(n2w 0)) /\reached rlp_decoder s after_slices second /\
evaluate(after_slices,second)=(Some(panSem.Return rv),last) /\memory_globals t=memory_globals last /\mapped second /\
has_word second(strlit "tx")tx /\w2n tx+400<=w2n h /\
FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\
bounded_descriptors second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h /\
arena_pointers second(heap_next h(n2w(w2n cnt*16)))fp sp /\ordered_arenas(heap_next h(n2w(w2n cnt*16)))fp sp /\
w2n h+w2n cnt*16<=w2n(heap_next h(n2w(w2n cnt*16))) /\
(forall w,has_word second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room E.
assert(Arenas:guest_arenas s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er & ea & shb & eb & Sh);pose proof E as E0;rewrite Sh in E0.
destruct(after_raise_guard _ _ _ _ _ _ _ E0)as(G0 & _);intro Z;subst n.
cbn[eval]in G0;unfold has_word in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as (First & Second & Third & Heap2 & Heap3).
destruct(checked_prefix_path _ _ _ _ tx_alloc_keys _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & Slots1 & Bind1).
destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path1 First M Arenas) as (tx & fp & sp & P & O).
pose proof(prefix_heap_slot _ _ _ _ _ Path1 (proj1 M) tx_alloc_heap) as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P) as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx)) in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx)) in H;rewrite(proj1 P0) in H;injection H;auto. }
subst tx.
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
assert(Pa:has_word a(strlit "p")src)by(unfold has_word;rewrite(Slots1 _ (or_introl eq_refl));exact Ps).
assert(La:has_word a(strlit "len")n)by(unfold has_word;rewrite(Slots1 _ (or_intror(or_introl eq_refl)));exact Ls).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated hp0 fp sp v (proj1 Ma) P O L Alloc) as (-> & RoomT & P1 & O1 & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first(strlit "tx")hp0) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:has_word first(strlit "p")src) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:has_word first(strlit "len")n) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
assert(Zero:forall off,off=208 \/off=216 ->gas_cell b hp0 off=panSem.Word(n2w 0)).
{ refine(envelope_access_fields first b hp0 (heap_next hp0(n2w 400)) fp sp src n M1 P1 O1 T1
(proj1(proj2(proj2(proj2(proj2(proj2 O)))))) _ P1p L1p Path2).
exact RoomT. }
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path2 Second M1 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P1 O1))))) as (h & f & sp' & Pb & Ob).
pose proof(prefix_heap_slot _ _ _ _ _ Path2 (proj1 M1) Heap2) as H1.
assert(Hh:h=heap_next hp0(n2w 400)).
{ pose proof(proj1 Pb) as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h)) in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h)) in H;rewrite(proj1 P1) in H;injection H;auto. }
assert(Tb:has_word b(strlit "tx")hp0) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact T1).
pose proof(pvrange_sound(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in *;lia))as NFb.
(* the decoded top item at the slices binding *)
destruct after_tx_alloc_shape as(mr & ma & s1a & s1b & s2a & s2b & e1 & sh1 & sh2 & e2 & sh3 & e3 & g1 & rest1 & g2 & er & ea & st3a & st3b & eg & ega & Sh2 & Fp & Fl & Fr & _).
pose proof Path2 as Q;rewrite Sh2 in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1 & Mz & Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2 & St1 & Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3 & St2 & Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1 & _ & Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2 & _ & Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3 & _ & Q6).
destruct(path_seq _ _ _ _ _ _ Q6 eq_refl)as(y & Disp & Q7).
destruct(path_seq _ _ _ _ _ _ Q7 eq_refl)as(y2 & St3 & Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3 & Gd & Q9).
pose proof(path_at _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:has_word u1(strlit "p")src)by(unfold has_word;rewrite(Qz8e.framed_sound _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:has_word u1(strlit "len")n)by(unfold has_word;rewrite(Qz8e.framed_sound _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(store_keeps_bindings _ _ _ _ St1)as(K1 & _);destruct(store_keeps_bindings _ _ _ _ St2)as(K2 & _).
destruct(store_keeps_bindings _ _ _ _ St3)as(K3 & _).
assert(Mu3:mapped u3)by exact(mapped_preserved _ _ _ _ St2(mapped_preserved _ _ _ _ St1(mapped_preserved _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:has_word x(strlit "p")src)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:has_word x(strlit "len")n)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(dispatch_top x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st & rm & tv & Ty & Fs & Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n /\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite frame_slot_offset by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(full_slice_endpoint st rm tv Fs ltac:(lia))as(flag & ta & tm & -> & Lo & Sum).
(* the field table *)
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as <-.
pose proof Look as Look';change slices_name with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_ && _)%bool in Look';[injection Look' as <- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:has_word c(strlit "p")ta)by(unfold c,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c(strlit "len")tm)by(unfold c,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(returned_slice_descriptors c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia) Slices)as(cnt & -> & D).
destruct(bounded_slices_frame c mid _ f sp' _ Mb Pb Ob Slices) as (cnt' & Eq & _ & SliceRoom & P2 & O2 & (_ & _ & Old) & _).
injection Eq as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ c _ _ Slices Mb).
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (ex2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
cbn[extra.OPT_MMAP eval]in A';rewrite Tb2 in A';cbn in A';injection A' as <-.
rewrite(proj1 Mb)in L',Look;rewrite Look in L';injection L' as <- <- <-.
pose proof(eq_trans(eq_sym Call')Slices)as Same;injection Same as -> ->;fold second in End';rewrite Body in End';injection End' as <-.
exists second,z3,hp0,(heap_next hp0(n2w 400)),cnt,f,sp';split.
{ intros off Qoff;change(memory mid(hp0+n2w off)%w=panSem.Word(n2w 0)).
rewrite Old;[exact(Zero off Qoff)|rewrite frame_slot_offset by(pose proof(w2n_lt(heap_next hp0(n2w 400)));lia);lia]. }
split;[exact R3|split;[exact Body|split;[exact(eq_trans Mem1 MG2)|split;[exact M2|]]]].
split;[unfold second,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(descriptors_widen second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,has_word in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
Qed.
End Qz2d4d.

Module Qz2d4e.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qz3c3 Qz3c4 Qz3c7.

Lemma record_cells_distinct p i:w2n p+w2n i*24+24<=dimword 64 ->
(indexed_word p i 24+n2w 8)%w<>(indexed_word p i 24+n2w 0)%w /\(indexed_word p i 24+n2w 16)%w<>(indexed_word p i 24+n2w 0)%w.
Proof.
intros Room;pose proof(record_after_base p i 0 Room ltac:(lia))as A0;pose proof(record_after_base p i 8 Room ltac:(lia))as A8;
pose proof(record_after_base p i 16 Room ltac:(lia))as A16.
split;intro Eq;[rewrite Eq in A8|rewrite Eq in A16];lia.
Qed.

(* finish_record stores the address local in the offset-0 cell of row i *)
Lemma finish_record_address {F} (s t:state 64 F) p i addr keys count:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
has_word s(strlit "keys")keys ->eval s slot_count=Some(ValWord count) ->w2n p+w2n i*24+24<=dimword 64 ->
evaluate(finish_record,s)=(None,t) ->memory t(indexed_word p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros P I Address Keys Count Room E;destruct(normal_decl _ _ _ _ _ _ E) as (base & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base) in A;rewrite(indexed_eval _ _ _ _ _ _ P I) in A;injection A as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Rest) as (u & First & T);destruct(seq_done _ _ _ _ T) as (v & Second & Remaining).
destruct(seq_done _ _ _ _ Remaining) as (z & Third & End).
assert(R:has_word start(strlit "rec")(indexed_word p i 24)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:has_word start(strlit "addr")addr) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu;pose proof(proj1(store_keeps_bindings _ _ _ _ Second)) as Lv.
assert(Ru:has_word u(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lu;exact R).
assert(Rv:has_word v(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lv;exact Ru).
assert(K:has_word u(strlit "keys")keys) by (unfold has_word;rewrite Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v slot_count=Some(ValWord count)) by (rewrite(same_count_field v s ltac:(rewrite Lv,Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(stored_word _ _ _ (loc "addr") _ addr (increment_eval _ _ _ (n2w 0) R) Addr First) as (_ & W0 & _).
destruct(stored_word _ _ _ (loc "keys") _ keys (increment_eval _ _ _ (n2w 8) Ru) K Second) as (_ & _ & F8).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) Rv) Ct Third) as (_ & _ & F16).
destruct(assignment_state _ _ _ _ End) as (new & _ & ->).
destruct(record_cells_distinct p i Room)as(D8 & D16).
change(memory z(indexed_word p i 24+n2w 0)%w=panSem.Word addr).
rewrite F16 by(intro Eq;apply D16;symmetry;exact Eq);rewrite F8 by(intro Eq;apply D8;symmetry;exact Eq);exact W0.
Qed.

Theorem keys_bind_address {F} (s t:state 64 F) p i addr:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
w2n p+w2n i*24+24<=dimword 64 ->
evaluate(keys_bind,s)=(None,t) ->memory t(indexed_word p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros M P I Address Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[slot_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args.
destruct(eval s slot_count) as [[[count]| |]|] eqn:Count;try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(count*n2w 32)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child mid _ _ (proj1 M) Size Call) as (base & _ & _ & _ & -> & _ & _).
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (v & u & [= <-] & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Both) as (z & Loop & Finish).
assert(K:has_word start(strlit "keys")base) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start slot_count=Some(ValWord count)) by (rewrite(same_count_field start s ltac:(unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
assert(Kept:forall k,Qz8e.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k) by (intros k Ok;exact(Qz8e.framed_sound k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u(indexed_word p i 24+n2w 0)%w=panSem.Word addr);apply(finish_record_address z u p i addr base count);try assumption.
- unfold has_word;rewrite(Kept (strlit "recs") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold has_word;rewrite(Kept (strlit "i") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold has_word;rewrite(Kept (strlit "addr") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold has_word;rewrite(Kept (strlit "keys") eq_refl);exact K.
- rewrite(same_count_field z start (Kept slot_key eq_refl));exact Ns.
Qed.

Import Qzb7 Qzb5 Qzc4e Qz1ded Qzaf.

Lemma raise_guard_none {F} g eid arg tail (s t:state 64 F):
evaluate(Seq (If g (Raise eid arg) panLang.Skip) tail,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(None,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|] eqn:G;try discriminate E.
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite (evaluate_eqn panLang.Skip) in E;auto.
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
Qed.

Definition lst_slice_cell (off:N):exp 64:=
if off=?0 then Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]
else Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w off)].
Definition lst_item_args:list(exp 64):=[panLang.Load One(lst_slice_cell 0);panLang.Load One(lst_slice_cell 8)].
Example outer_shape:exists sh1 e1 a1 sh2 e2 a2 sh4 sla sh5 soa,access_outer=
DecCall(strlit "it")sh1(strlit "rlp_item")lst_item_args
(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip)
(DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip)
(DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)]
(DecCall(strlit "sl")sh4(strlit "tx_list_item")sla
(DecCall(strlit "slots")sh5(strlit "rlp_list_to_slices")soa keys_bind)))))).
Proof. do 10 eexists;reflexivity. Qed.

Lemma slices_lookup:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

(* the address stored at row i of decode_access_list lies inside the list item's descriptor range *)
Theorem outer_row_address {F}(s t:state 64 F) hp fp sp p i arr cnt lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
bounded_descriptors s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->w2n p+w2n i*24+24<=dimword 64 ->
evaluate(access_outer,s)=(None,t) ->
exists k,memory t(indexed_word p i 24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi.
Proof.
intros M Ptr O P I Lst Desc Ic Hi Room E.
destruct outer_shape as(sh1 & e1 & a1 & sh2 & e2 & a2 & sh4 & sla & sh5 & soa & Shape);rewrite Shape in E.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & Look & Call & Body & ->).
destruct(Desc(w2n i)Ic)as(src & bytes & (Ps & Ls) & Low & _ & Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(lst_slice_cell 0)=Some(ValWord(slice_address arr i))).
{ cbn[lst_slice_cell N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(lst_slice_cell 8)=Some(ValWord(slice_address arr i+n2w 8)%w)).
{ cbn[lst_slice_cell N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold lst_item_args in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(lst_slice_cell 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(lst_slice_cell 8)))as[vb|]eqn:S in Args;[injection Args as <-|discriminate].
destruct(scalar_load_word _ _ _ R)as(a0 & ->);destruct(scalar_load_word _ _ _ S)as(b0 & ->).
pose proof(read_cell_word _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as <-.
rewrite(proj1 M)in Look.
destruct(item_slice_contained src bytes val hi(guest_item_slice src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))
as(tag & payload & size & total & -> & Above & _ & _ & _ & Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(protected_callee(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _ (n2w 0) ltac:(vm_compute;reflexivity) Look M Call _ _ _ Ptr O Low0)as(n1 & P1 & O1 & G1 & _).
pose proof(mapped_preserved _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body end.
destruct(raise_guard_none _ _ _ _ _ _ Body)as(_ & Body1).
destruct(normal_bind _ _ _ _ _ _ _ Body1)as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & u2 & Args2 & Look2 & Call2 & Body2 & ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))
by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as <-.
assert(C1:code st1=guest_table)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:has_word c2(strlit "p")payload)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:has_word c2(strlit "len")size)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returned_slice_descriptors c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2 & -> & D2).
pose proof(mapped_preserved _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2 end.
destruct(raise_guard_none _ _ _ _ _ _ Body2)as(G2 & Body3).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))
by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 0 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p0 & n0 & Dz & L0 & _ & S0).
destruct(normal_bind _ _ _ _ _ _ _ Body3)as(vs3 & pc3 & ls3 & rt3 & val3 & z3 & u3 & Args3 & Look3 & Call3 & Body4 & ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as <-.
assert(C2:code st2=guest_table)by exact(proj1 M2).
unfold lookup_code in Look3;rewrite C2,fixed_bytes_lookup in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3 end.
assert(Ar:has_word c3(strlit "arr")n1)by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:has_word c3(strlit "i")(n2w 0))by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Wd:has_word c3(strlit "width")(n2w 20))by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c3 n1(n2w 0)p0 n0)by exact Dz.
destruct(fixed_address_slice c3 z3 n1(n2w 0)p0 n0(n2w 20)(w2n payload+w2n size)val3 M2 Ar Ix Wd Dc S0 ltac:(lia)Call3)as(key & -> & K0 & K20).
pose proof(mapped_preserved _ _ _ _ Call3 M2)as M3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in Body4 end.
destruct(normal_bind _ _ _ _ _ _ _ Body4)as(vs4 & pc4 & ls4 & rt4 & val4 & z4 & u4 & _ & Look4 & Call4 & Body5 & ->).
assert(M4:mapped z4).
{ rewrite(proj1 M3:code st3=guest_table)in Look4;unfold lookup_code in Look4;destruct(FLOOKUP guest_table _)as[[? [? ?]]|]in Look4;[|discriminate].
destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate];exact(mapped_preserved _ _ _ _ Call4 M3). }
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in Body5 end.
destruct(normal_bind _ _ _ _ _ _ _ Body5)as(vs5 & pc5 & ls5 & rt5 & val5 & z5 & u5 & _ & Look5 & Call5 & Keys & ->).
assert(M5:mapped z5).
{ rewrite(proj1 M4:code st4=guest_table)in Look5;unfold lookup_code in Look5;destruct(FLOOKUP guest_table _)as[[? [? ?]]|]in Look5;[|discriminate].
destruct(_ && _)%bool in Look5;[injection Look5 as <- _ _|discriminate];exact(mapped_preserved _ _ _ _ Call5 M4). }
lazymatch type of Keys with evaluate(_,?st)=_=>set(st5:=st)in Keys end.
assert(P5:has_word st5(strlit "recs")p)by(unfold st5,st4,st3,st2,st1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(I5:has_word st5(strlit "i")i)by(unfold st5,st4,st3,st2,st1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
assert(A5:has_word st5(strlit "addr")key)by(unfold st5,st4,st3,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(keys_bind_address st5 u5 p i key M5 P5 I5 A5 Room Keys)as Wk.
change(w2n(n2w 20:word 64))with 20 in K20;exists key;split;[exact Wk|split;lia].
Qed.
End Qz2d4e.

Module Qz2d4f.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qz3c3 Qz3c4 Qz3c7.
Import Qzb7 Qzb5 Qzc4e Qz1ded Qzaf Qz2d4e.

Lemma descriptors_frame {F}(s t:state 64 F) arr cnt lo hi:
bounded_descriptors s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->bounded_descriptors t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0 & n0 & (Pd & Nd) & R);exists p0,n0;split;[|exact R].
destruct(descriptor_offset arr j 8)as(A0 & A8).
assert(W0:w2n(slice_address arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply frame_slot_offset;lia).
assert(W8:w2n(slice_address arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply frame_slot_offset;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.

Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(indexed_word p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(record_after_base p(n2w j)0 ltac:(rewrite Jw;lia) ltac:(lia))as B;rewrite Jw in B;lia.
Qed.

Theorem decoded_rows_keys {F} p(s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
bounded_descriptors s arr(w2n cnt)lo hi ->hi<=w2n hp ->
w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=window_budget 16 ->w2n p+limit*24<=w2n hp ->
w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(indexed_word p(n2w j)24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(indexed_word p(n2w j)24+n2w 0)%w=memory s(indexed_word p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn [list.LENGTH] in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:window_budget 16<dimword 64) by (vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(outer_row_address(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key & Wk & Kl & Kh).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))
by(rewrite(Qz8e.framed_sound (strlit "lst") access_outer eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as [<-|[<-|[<-|[]]]];lia).
pose proof(record_after_base p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:bounded_descriptors u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(mapped_preserved _ (dec_clock s) _ _ H M) Pu Next Lu At Ord Du ltac:(lia) ltac:(lia) Lc Cap ltac:(lia) Below)
as(Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i) ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+ intros j J;rewrite(Earlier j ltac:(lia)).
apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.

Import Qz221b Qz3c2 Qzd7 Qzd6 Qzb6 Qzbf Qzbc Qzaa Qzc7 Qzc6 Qzc8 Qz1d6.

(* decode_access_list: every decoded row address lies inside the list payload (p,len) it was decoded from *)
Theorem decoded_access_keys {F} (s t:state 64 F) ret hp fp sp src len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")src ->has_word s(strlit "len")len ->w2n src+w2n len<=w2n hp ->
evaluate(access_decoder,s)=(Some(panSem.Return ret),t) ->
exists p count,ret=panSem.RStruct[ValWord p;ValWord count] /\
keyed_rows t p(w2n count)(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n len).
Proof.
intros M P0 O0 Ps Ls Lim E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ps,Ls;rewrite Ps,Ls in A;injection A as <-.
pose proof L as L';unfold lookup_code in L';rewrite(proj1 M),slices_lookup in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st) in Call end.
assert(Pc:has_word c0(strlit "p")src)by(unfold c0,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c0(strlit "len")len)by(unfold c0,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returned_slice_descriptors c0 mid hp fp sp src len slices M P0 O0 Pc Lc Lim Call)as(n' & Sl & D0).
destruct(bounded_slices_frame c0 mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
injection Sl as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(extra.OPT_MMAP(eval bound)[Panop Mul[list_count_expr;panLang.Const(n2w 24)]]=Some args) in Args;cbn [extra.OPT_MMAP eval] in Args;destruct(eval bound list_count_expr) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound list_count_expr=Some(ValWord n)) by (unfold bound,list_count_expr;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq access_loop decoder_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) access_loop) by (intros st fin val Q;exact(ordinary_or_raise_sound access_loop eq_refl _ _ _ Q)).
destruct(seq_return_after access_loop decoder_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "recs")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Lst:FLOOKUP(locals entry)(strlit "lst")=Some(panSem.RStruct[ValWord hp;ValWord count]))
by (unfold entry,bound;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(heap_next p(count*n2w 24)%w)) by (split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound) by exact(mapped_preserved _ c0 _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry list_count_expr=Some(ValWord count)) by (unfold list_count_expr in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(decoded_keys_budget entry finish _ _ _ Map P I Hp count Ne (N.le_0_l _) Loop) as (ws & q & Rows & _ & _ & Length).
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room.
assert(De:bounded_descriptors entry hp(w2n count)(w2n src)(w2n src+w2n len)).
{ unfold bounded_descriptors,descriptor in *;change(memory entry)with(memory allocated);rewrite AllocMem;exact D0. }
pose proof(w2n_lt(heap_next p(count*n2w 24)%w))as Fit.
destruct(decoded_rows_keys _ _ _ _ _ Rows _ _ _ hp count(w2n src)(w2n src+w2n len)(w2n count) Map P I Lst Ptr Ok De ltac:(lia)
ltac:(rewrite Length;cbn;lia) ltac:(lia) Bnd ltac:(lia) ltac:(lia))as(Keys & _).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [decoder_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
pose proof(returned_expression _ _ _ _ Done) as V.
assert(Pf:has_word finish(strlit "recs")p) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "recs") access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish list_count_expr=Some(ValWord count)).
{ unfold list_count_expr in *;cbn [eval] in Cnt |- *;rewrite(Qz8e.framed_sound (strlit "lst") access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
cbn [decoder_return eval extra.OPT_MMAP] in V;fold(eval finish list_count_expr) in V;rewrite Pf,Nf in V;injection V as <-.
exists p,count;split;[reflexivity|].
change(w2n(n2w 0:word 64))with 0 in Keys,Length.
intros j J;destruct(Keys j ltac:(lia) ltac:(lia))as(k & W & K).
exists k;split;[|exact K].
change(memory end_(indexed_word p(n2w j)24)=panSem.Word k);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite<-(proj1 WORD_ADD_0(indexed_word p(n2w j)24));exact W.
Qed.
End Qz2d4f.

Module Qz2d50.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qz3c3 Qz3c4 Qz3c7.
Import Qzb7 Qzb5 Qzc4e Qz1ded Qzaf Qz2d4e.

Lemma descriptors_frame {F}(s t:state 64 F) arr cnt lo hi:
bounded_descriptors s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->bounded_descriptors t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0 & n0 & (Pd & Nd) & R);exists p0,n0;split;[|exact R].
destruct(descriptor_offset arr j 8)as(A0 & A8).
assert(W0:w2n(slice_address arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply frame_slot_offset;lia).
assert(W8:w2n(slice_address arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply frame_slot_offset;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.

Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(indexed_word p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(record_after_base p(n2w j)0 ltac:(rewrite Jw;lia) ltac:(lia))as B;rewrite Jw in B;lia.
Qed.

Theorem decoded_rows_keys {F} p(s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
bounded_descriptors s arr(w2n cnt)lo hi ->hi<=w2n hp ->
w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=window_budget 16 ->w2n p+limit*24<=w2n hp ->
w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(indexed_word p(n2w j)24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(indexed_word p(n2w j)24+n2w 0)%w=memory s(indexed_word p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn [list.LENGTH] in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:window_budget 16<dimword 64) by (vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(outer_row_address(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key & Wk & Kl & Kh).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))
by(rewrite(Qz8e.framed_sound (strlit "lst") access_outer eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as [<-|[<-|[<-|[]]]];lia).
pose proof(record_after_base p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:bounded_descriptors u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(mapped_preserved _ (dec_clock s) _ _ H M) Pu Next Lu At Ord Du ltac:(lia) ltac:(lia) Lc Cap ltac:(lia) Below)
as(Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i) ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+ intros j J;rewrite(Earlier j ltac:(lia)).
apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.

Import Qz221b Qz3c2 Qzd7 Qzd6 Qzb6 Qzbf Qzbc Qzaa Qzc7 Qzc6 Qzc8 Qz1d6.
Import Qz2d4f Qz1ded Qz3ca Qz221e.

(* tx_list_item returns a payload inside its descriptor *)
Lemma list_item_slice {F}(s t:state 64 F) arr idx p n hi ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(function_body guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->
exists a m,ret=panSem.RStruct[ValWord a;ValWord m] /\w2n p<=w2n a /\w2n a+w2n m<=hi.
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
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as(_ & Done).
lazymatch type of Done with evaluate(_,?st)=_ =>set(en:=st) in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(returned_expression _ _ _ _ Done) as V;cbn [eval extra.OPT_MMAP] in V;rewrite It in V;cbn in V;injection V as <-.
exists addr,size;split;[reflexivity|split;lia].
Qed.

Lemma list_item_lookup:FLOOKUP guest_table(strlit "tx_list_item")=Some([(strlit "arr",One);(strlit "i",One)],(function_body guestFn_tx_list_item,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma access_decoder_lookup:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

(* the access-list arm: the installed rows' addresses lie inside the transaction field descriptor range [lo,hi] *)
Theorem access_arm_keys {F}(s t:state 64 F) hp fp sp tx arr kk cnt lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->w2n tx+400<=w2n hp ->
has_word s(strlit "arr")arr ->has_word s(strlit "k")kk ->bounded_descriptors s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->
evaluate(access_list_arm,s)=(None,t) ->
exists p count,gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word count /\
keyed_rows t p(w2n count)(fun k=>lo<=w2n k /\w2n k+20<=hi).
Proof.
intros M Ptr O Tx Before A K Desc Kc Hi E.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & Args & L & Call & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A,K;rewrite A,K in Args;injection Args as <-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite list_item_lookup in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:has_word c1(strlit "arr")arr)by(unfold c1,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:has_word c1(strlit "i")kk)by(unfold c1,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0 & n0 & Dd & L0 & _ & S0);rewrite n2w_w2n in Dd.
destruct(list_item_slice c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a & m & -> & Pa & Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp) by (change(8<=w2n hp);pose proof(proj1 O) as H;unfold sourceBase in H;lia).
destruct(protected_callee(strlit "tx_list_item")_ _ _ _ c1 mid _ (n2w 0) ltac:(vm_compute;reflexivity) L M Call _ _ _ Ptr O Low0)as(n1 & P1 & O1 & G1 & _).
pose proof(mapped_preserved _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in Body end.
destruct(normal_bind _ _ _ _ _ _ _ Body) as (vs2 & pc2 & ls2 & sh2 & ret2 & mid2 & last2 & Args2 & L2 & Call2 & Body2 & ->).
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))
by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as <-.
rewrite(proj1 M1:code bound=guest_table)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite access_decoder_lookup in L2';destruct(_ && _)%bool in L2';[injection L2' as <- <- <-|discriminate L2'].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pc:has_word c2(strlit "p")a)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c2(strlit "len")m)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(decoded_access_keys c2 mid2 ret2 n1 fp sp a m M1 P1 O1 Pc Lc ltac:(lia)Call2)as(p & count & -> & Keys).
destruct(decoded_access_layout c2 mid2 _ n1 fp sp M1 P1 O1 Call2)as(p' & count' & ws & Eq & _ & _ & _ & (next & _ & _ & (Hp1 & _) & Rows)).
injection Eq as <- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(bound2:=st)in Body2 end.
assert(Tb:has_word bound2(strlit "tx")tx)by(unfold bound2,bound,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound2)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]))
by(unfold bound2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result bound2 last2 tx p count Tb Pair Body2)as(Base & Count & _ & Clean).
exists p,count;split;[exact Base|split;[exact Count|]].
intros j J;destruct(Keys j J)as(k & W & Kb);exists k;split;[|lia].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Rows _ Jw)as(Rl & Rh).
pose proof(row_start_before_width p(n2w j) ltac:(pose proof(proj1 O1)as H;unfold sourceBase in H;lia))as RS.
assert(T208:w2n(tx+n2w 208)%w=w2n tx+208)by(apply frame_slot_offset;lia).
assert(T216:w2n(tx+n2w 216)%w=w2n tx+216)by(apply frame_slot_offset;lia).
change(memory last2(indexed_word p(n2w j)24)=panSem.Word k).
rewrite Clean;[exact W|intro X;rewrite X in RS;lia|intro X;rewrite X in RS;lia].
Qed.
End Qz2d50.

Module Qz2d51.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz9b Qzb0 Qz1d4 Qz3bb Qz258 Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7.
Import Qz3ca.
Import Qz1ce Qz1b8 Qz19d Qz13b Qzd5 Qz8b ProtectedGlobal Qz8e Qzb Qz76.
Import Qzc9f Qz3cc Qz3c9 Qz255.
Import Qzca1 Qzca0.
Import Qzca2 Qz221b Qz221f Qz2d50 Qz221e Qzb5.

(* the decoder suffix after the access arm keeps every cell below the arena outside the blob, authorization and signature fields *)
Lemma after_access_keeps {F}(post last:state 64 F) ret tx tag next fp sp cell:
mapped post ->has_word post(strlit "tx")tx ->has_word post(strlit "t")tag ->arena_pointers post next fp sp ->ordered_arenas next fp sp ->
w2n cell+8<=w2n next ->(forall d,224<=d<384 ->cell<>(tx+n2w d)%w) ->
evaluate(after_access,post)=(Some(panSem.Return ret),last) ->memory last cell=memory post cell.
Proof.
intros M Tx Tag Ptr O Low Out Run.
rewrite following_access in Run;destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run) as (b & Blob & Tail).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tx).
assert(Tagb:has_word b(strlit "t")tag) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tag).
assert(Kb:exists q,arena_pointers b q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory b cell=memory post cell).
{ destruct(classical_dec(tag=n2w 3)) as [->|Other].
- exact(blob_arm_preserves post b cell tx M Tx Tag ltac:(intros d D;apply Out;lia) Blob next fp sp Ptr O Low).
- assert(SkipB:evaluate(blob_arm,post)=(None,post)) by (apply(other_tag_skips post tag (n2w 3));assumption);rewrite SkipB in Blob;injection Blob as <-.
exists next;split;[exact Ptr|split;[exact O|split;[lia|reflexivity]]]. }
destruct Kb as(q & Q & Oq & Gq & Mb).
pose proof(mapped_preserved _ _ _ _ Blob M) as Mb'.
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail) as (z & Auth & Done).
assert(Tz:has_word z(strlit "tx")tx) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mz:memory z cell=memory b cell).
{ destruct(classical_dec(tag=n2w 4)) as [->|Other].
- destruct(authorizations_preserve_cell b z cell tx Mb' Tb Tagb ltac:(apply Out;lia) ltac:(apply Out;lia) Auth q fp sp Q Oq ltac:(lia))as(_ & _ & _ & _ & E);exact E.
- assert(SkipA:evaluate(tagged_arm,b)=(None,b)) by (apply(other_tag_skips b tag (n2w 4));assumption);rewrite SkipA in Auth;injection Auth as <-;reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb')) as Cz.
destruct(signature_record_outside z last tx ret cell ltac:(intros d D;apply Out;lia) Cz Tz Done)as(_ & Ml).
rewrite Ml,Mz,Mb;reflexivity.
Qed.

(* the typed decoder exit with the access-list row keys inside the tx field descriptor range *)
Theorem typed_exit_keys {F}(pre post last:state 64 F) ret hp fp sp tx tag arr kk cnt lo hi:
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->
has_word pre(strlit "arr")arr ->has_word pre(strlit "k")kk ->bounded_descriptors pre arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->
ret=ValWord tx /\located_keys last tx(fun k=>lo<=w2n k /\w2n k+20<=hi).
Proof.
intros M P O Tx Tag Typed Size A K Desc Kc Hi Arm Run.
destruct(typed_exit_located pre post last ret hp fp sp tx tag M P O Tx Tag Typed Size Arm Run)as(Val & Widths).
split;[exact Val|split;[exact Widths|]].
pose proof(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm) as Table.
pose proof Arm as Arm';unfold optional_access in Arm';rewrite evaluate_eqn in Arm';cbn [evaluate_body eval] in Arm';rewrite Tag in Arm'.
cbn [ValWord asm.word_cmp] in Arm';rewrite (bool_decide_eq_false_2 _ Typed) in Arm'.
change(evaluate(access_list_arm,pre)=(None,post)) in Arm'.
destruct(access_arm_keys pre post hp fp sp tx arr kk cnt lo hi M P O Tx Size A K Desc Kc Hi Arm')as(p & count & B & C & Keys).
destruct Table as(p0 & n0 & ws0 & B0 & N0 & _ & _ & _ & (next & Ptr & Ord & (Start & Pn) & Region)).
rewrite B in B0;injection B0 as <-;rewrite C in N0;injection N0 as <-.
pose proof(mapped_preserved _ _ _ _ Arm M) as Mp.
assert(Tp:has_word post(strlit "tx")tx) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by (unfold has_word;rewrite(Qz8e.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
pose proof(w2n_lt next)as Nfit;pose proof(w2n_lt hp)as Hfit.
assert(Keep:forall cell,w2n tx+384<=w2n cell ->w2n cell+8<=w2n next ->memory last cell=memory post cell).
{ intros cell L1 L2;apply(after_access_keeps post last ret tx tag next fp sp cell Mp Tp Tagp Ptr Ord L2);[|exact Run].
intros d D Eq;rewrite Eq in L1;rewrite frame_slot_offset in L1 by lia;lia. }
assert(Hd:forall d,d=208 \/ d=216 ->gas_cell last tx d=gas_cell post tx d).
{ intros d D;unfold gas_cell;assert(Dd:d<224)by lia.
apply(after_access_keeps post last ret tx tag next fp sp _ Mp Tp Tagp Ptr Ord);[rewrite frame_slot_offset by lia;lia| |exact Run].
intros d' D' Eq;assert(X:w2n(tx+n2w d)%w=w2n(tx+n2w d')%w)by(rewrite Eq;reflexivity).
rewrite !frame_slot_offset in X by lia;lia. }
intros p' n' Bp Bn;rewrite Hd in Bp,Bn by auto;rewrite B in Bp;injection Bp as <-;rewrite C in Bn;injection Bn as <-.
intros j J;destruct(Keys j J)as(k & W & Kb);exists k;split;[|exact Kb].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Region _ Jw)as(Rl & Rh).
pose proof(row_start_before_width p(n2w j) ltac:(pose proof(proj1 O)as H;unfold sourceBase in H;lia))as RS.
rewrite Keep by lia;exact W.
Qed.
End Qz2d51.

Module Qz2d52.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz9b Qzb0 Qz1d4 Qz3bb Qz258 Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7.
Import Qz3ca.
Import Qz1ce Qz1b8 Qz19d Qz13b Qzd5 Qz8b ProtectedGlobal Qz8e Qzb Qz76.
Import Qzc9f Qz3cc Qz3c9 Qz255.
Import Qzca1 Qzca0 Qzca2 Qz3ce.
Import Qzca3.

Import Qz221f Qzbfe Qz3d5 Qz351 Qz3d0 Qzbfc Qzbfd Qzb5.
Local Opaque guest_table.

Import Qz221b Qzc9f.
Theorem legacy_exit_keys {F}(pre post last:state 64 F) rv tx hp fp sp (P:word 64->Prop):
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")(n2w 0) ->
gas_cell pre tx 208=panSem.Word(n2w 0) ->gas_cell pre tx 216=panSem.Word(n2w 0) ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return rv),last) ->
rv=ValWord tx /\located_keys last tx P.
Proof.
intros M A O Room Tx Tag Base Count Arm Run.
assert(Skip:evaluate(optional_access,pre)=(None,pre)).
{ unfold optional_access;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Tag.
change(evaluate(panLang.Skip,pre)=(None,pre));rewrite evaluate_eqn;reflexivity. }
rewrite Skip in Arm;injection Arm as <-;rewrite following_access in Run.
destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run)as(b & Blob & Tail).
assert(S3:evaluate(blob_arm,pre)=(None,pre))by(apply(other_tag_skips pre (n2w 0)(n2w 3));[exact Tag|discriminate]);rewrite S3 in Blob;injection Blob as <-.
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail)as(z & Auth & Done).
assert(S4:evaluate(tagged_arm,pre)=(None,pre))by(apply(other_tag_skips pre (n2w 0)(n2w 4));[exact Tag|discriminate]);rewrite S4 in Auth;injection Auth as <-.
assert(Keep:forall k,k<288 ->rv=ValWord tx /\gas_cell last tx k=gas_cell pre tx k).
{ intros k K;refine(signature_record_outside pre last tx rv (tx+n2w k)%w _ (proj1 M) Tx Done).
Unshelve. intros d D E;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia)))in E;lia. }
destruct(Keep 208 ltac:(lia))as(R & B);destruct(Keep 216 ltac:(lia))as(_ & Nn);rewrite Base in B;rewrite Count in Nn.
split;[exact R|split].
- exists (n2w 0),(n2w 0),[];split;[exact B|split;[exact Nn|split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|]]]]].
split;[|intros j J;change(w2n j<0)in J;lia].
exists hp,fp,sp;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ (proj1 M) Tx Done);exact A|].
split;[exact O|split;[exact Room|intros j J;change(w2n j<0)in J;lia]].
- intros p n _ C;rewrite Nn in C;injection C as <-;intros j J;change(j<0)in J;lia.
Qed.
End Qz2d52.

Module Qz2d53.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qzb8 Qzb5 Qzc4e Qz1252 Qz8e Qz18d8 Qz1cbf.
Import Qz2d4d Qz18d9 Qz2d4f Qz2d51 Qz221f Qz2d50 Qz958 Qz2e3 Qzca0 Qzca2 Qzca3.

Example after_slices_shape:exists sh er ea rest2,after_slices=
Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst")))
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\
spine_framed(strlit "arr")mark_access(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")mark_access after_slices 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
Example after_slices_keys:prefix_target mark_access[strlit "tx"]after_slices=Some(Seq optional_access after_access).
Proof. reflexivity. Qed.
Example decoder_small:decls_good small rlp_decoder=true.
Proof. vm_compute;reflexivity. Qed.

Lemma guard_zero {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|];try discriminate E;destruct (bool_decide (w=n2w 0)) eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst;reflexivity.
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
Qed.

(* the access arm reads a word index k *)
Lemma arm_index {F}(pre post:state 64 F) tag:mapped pre ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->
evaluate(optional_access,pre)=(None,post) ->exists kk,has_word pre(strlit "k")kk.
Proof.
intros M Tag Nz Arm;unfold optional_access in Arm;rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Tag in Arm.
cbn [ValWord asm.word_cmp] in Arm;rewrite (bool_decide_eq_false_2 _ Nz) in Arm.
change(evaluate(access_list_arm,pre)=(None,post)) in Arm.
destruct(normal_bind _ _ _ _ _ _ _ Arm) as (vs & pc & ls & sh & ret & mid & last & Args & L & _).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),list_item_lookup in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_ & B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(shaped_one vk(eq_sym Sk))as(kk & ->);exists kk;exact K.
Qed.

(* the access-list field descriptor at the actual optional_access state of a returning decoder *)
Import Qz2d52 Qz1dfb.
Theorem decoder_access_field_cleared {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->good_locals small s ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists(pre post last:state 64 F) tx hp fp sp,(forall off,off=208 \/off=216 ->gas_cell pre tx off=panSem.Word(n2w 0)) /\reached rlp_decoder s optional_access pre /\mapped pre /\
has_word pre(strlit "tx")tx /\arena_pointers pre hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
evaluate(optional_access,pre)=(None,post) /\evaluate(after_access,post)=(Some(panSem.Return rv),last) /\
memory_globals t=memory_globals last /\
exists arr(cnt:word 64),has_word pre(strlit "arr")arr /\bounded_descriptors pre arr(w2n cnt)(w2n src)(w2n src+w2n n) /\
w2n src+w2n n<=w2n hp /\9<=w2n cnt /\(forall kk,has_word pre(strlit "k")kk ->w2n kk<w2n cnt).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(decoder_list_fields_cleared s t rv hp0 fp0 sp0 src n M P0 O0 Ps Ls Room E)
as(second & last & tx & h & cnt & fp & sp & Zero & R3 & Body & Mem & M2 & Tx & TxRoom & Lst & D & SrcH & P2 & O2 & SliceRoom & NF).
set(hp:=heap_next h(n2w(w2n cnt*16)))in *.
pose proof(w2n_lt hp)as Hfit.
destruct(checked_prefix_path _ _ _ _ after_slices_keys _ _ _ _ _ R3 Body) as (pre & last' & Path3 & R & Slots3 & End).
destruct(reached_good_locals small guest_small rlp_decoder s after_slices second(proj1 M)decoder_small W0 R3)as(W2 & _).
destruct(before_mark_state _ _ _ _ _ Path3)as(z & Run & Same).
destruct(checked_field_region second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia) Run)as(Pz & Keep).
assert(Pp:arena_pointers pre hp fp sp)by(unfold arena_pointers in *;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)
by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Tp:has_word pre(strlit "tx")tx) by (unfold has_word;rewrite(Slots3 _ (or_introl eq_refl));exact Tx).
(* arr, the field-count guard, and k *)
destruct after_slices_shape as(sh & er & ea & rest2 & Sh & Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va & Eva & Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as <-.
pose proof(path_framed _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:has_word pre(strlit "arr")h)by(unfold has_word;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2 & G & _).
pose proof(guard_zero _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(pvrange_sound(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in *;lia))as Kr.
(* the descriptors survive the field prefix *)
assert(Dp:bounded_descriptors pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
destruct(returning_sequence optional_access after_access pre last' rv eq_refl End) as (post & Arm & Rest).
exists pre,post,last',tx,hp,fp,sp;split.
{ intros off Qoff;unfold gas_cell;rewrite<-(f_equal fst Same:memory z=memory pre).
destruct(checked_access_header_cells second z tx hp fp sp M2 P2 O2 Tx ltac:(intros xx shape0 Bad;discriminate) ltac:(lia) Run)as(_ & W).
rewrite(W (tx+n2w off)%w);[exact(Zero off Qoff)| |];rewrite frame_slot_offset by lia;lia. }
split;[eapply reached_child;[exact R|apply seq_left_run]|].
split;[exact Mp|split;[exact Tp|split;[exact Pp|split;[exact O2|split;[lia|split;[exact Arm|split;[exact Rest|split;[exact(eq_trans Mem MG3)|]]]]]]]].
exists h,cnt;split;[exact Arr|split;[exact Dp|split;[lia|split;[lia|]]]].
intros kk K;pose proof(Kr kk K);lia.
Qed.




(* a returning typed decode_transaction_rlp installs row keys inside the decoded input (p,len) *)


Theorem rlp_all_keys {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->good_locals small s ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists tx,rv=ValWord tx /\located_keys t tx(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n n).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(decoder_access_field_cleared s t rv hp0 fp0 sp0 src n M P0 O0 W0 Ps Ls Room E)
as(pre & post & last & tx & hp & fp & sp & Zero & R & Mp & Tx & P & O & Before & Arm & Tail & Mem & arr & cnt & Ar & D & Hi & _ & Kc).
destruct(access_dispatch_word _ _ Arm)as(tag & Tag);exists tx.
assert(K:rv=ValWord tx /\located_keys last tx(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n n)).
{ destruct(classical_dec(tag=n2w 0))as[->|Nonzero].
- exact(legacy_exit_keys pre post last rv tx hp fp sp _ Mp P O Before Tx Tag (Zero 208(or_introl eq_refl))(Zero 216(or_intror eq_refl)) Arm Tail).
- destruct(arm_index pre post tag Mp Tag Nonzero Arm)as(kk & Id).
exact(typed_exit_keys pre post last rv hp fp sp tx tag arr kk(w2n cnt)(w2n src)(w2n src+w2n n) Mp P O Tx Tag Nonzero Before Ar Id D(Kc kk Id)Hi Arm Tail). }
split;[exact(proj1 K)|exact(same_located_keys _ _ _ _ Mem(proj2 K))].
Qed.
End Qz2d53.

Module Qz2d54.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qzb8 Qzb5 Qzc4e Qz1252 Qz8e Qz18d8 Qz1cbf.
Import Qz2d4d Qz18d9 Qz2d4f Qz2d51 Qz221f Qz2d50 Qz958 Qz2e3 Qzca0 Qzca2 Qzca3.
Import Qz2d53 Qz208.

(* decode_transaction forwards its (p,len) to decode_transaction_rlp *)
Theorem transaction_decoder_entry {F}(s t:state 64 F) rv src n:
mapped s ->has_word s(strlit "p")src ->has_word s(strlit "len")n ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists(entry finish:state 64 F),evaluate(rlp_decoder,entry)=(Some(panSem.Return rv),finish) /\
mapped entry /\memory_globals entry=memory_globals s /\memory_globals t=memory_globals finish /\
has_word entry(strlit "p")src /\has_word entry(strlit "len")n /\good_locals small entry.
Proof.
intros M Ps Ls Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st) in * end.
rewrite evaluate_eqn in T;cbn [evaluate_body] in T;rewrite fix_clock_evaluate in T.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in T;cbn [evaluate_body] in T.
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate T].
assert(C:code caller=guest_table) by apply M.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
pose proof(entry_good_locals small guest_small caller _ _ _ _ _ C L)as(Gl & _).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,has_word in *;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as <-;reflexivity. }
subst vs.
destruct(evaluate(rlp_decoder,set_locals _(dec_clock caller))) as [[res|] child] eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _) in T;[discriminate T|];destruct(is_valid_value _ _ _ _) in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn [evaluate_body eval set_kvar set_var set_locals locals] in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _) in T;[injection T as <- <-|discriminate T].
eexists _,child;split;[exact Call|split;[exact M|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
- destruct(bool_decide _) in T;[destruct(FLOOKUP _ _) in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn (Raise _ _)) in T;cbn [evaluate_body] in T;destruct(FLOOKUP _ _) in T;[|discriminate T];destruct(eval _ _) in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.

(* the keyed row table of a returning typed decode_transaction over the input (p,len) *)



(* at the transaction iteration's decode_transaction call, with the decoded slice read from the transaction table *)
End Qz2d54.

Module Qz2d55.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz30c Qz2d46 Qz2d44 Qzc91 Qz2d47 Qz2d48 Qz45e.

Import Qz2d49 Qz2d45 Qz2d43 Qz2d54 Qz2d53 Qz221f Qz221b Qz19a3 Qza1 Qz3c4.
Import Qz1866 Qz150d Qzca8 Qze0d.
Theorem process_decoder_boundary_range {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz15.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->
(exists iter,reached Qz15.entry_call start tx_iteration iter /\lower<=clock iter /\
forall bo arr pl rows n bs c,prior_withdrawal_catalog iter bo arr pl rows n bs c ->represented_rows en bs(segments_below tx)) /\
located_keys en tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx).
Proof.
intros M R Cut Input Name.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
destruct(decoder_before_dispatch_binding start u M At)as(iter & ls & rv & last & Site & Path & Enter & Run & Tx & Gu & Mu & _).
assert(Time:lower<=clock iter)by(pose proof(path_clock_bound _ _ _ _ Path);pose proof(child_clock_bound _ _ _ _ Edge);lia).
pose proof(Input iter Time Site)as Bd;pose proof Bd as(arr & n & j & pl & hp & Arr & Id & J & Rows & (old & fp & sp & Ap & O) & H & Fit).
pose proof(proj1 Ap)as Hp;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mi.
destruct Enter as(vs & Args & Look & Tick);destruct(iteration_span_arguments iter arr n j pl vs Arr Id J Rows Args)as(src & len & -> & End).
pose proof(bounded_iteration_pointer iter src len Bd Args)as Floor.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in Look.
destruct(Qz2d43.transaction_input_locals (dec_clock iter) _ _ _ _ _ src len Fn Look)as(Ps & Ls).
destruct(transaction_decoder_entry (set_locals ls(dec_clock iter)) last rv src len Mi Ps Ls Run)
as(rlp & finish & Dec & Mr & MG0 & MG1 & P & L & Good).
assert(A:arena_pointers rlp old fp sp)by(unfold arena_pointers;rewrite(f_equal snd MG0:globals rlp=globals iter);exact Ap).
destruct(rlp_all_keys rlp finish rv old fp sp src len Mr A O Good P L ltac:(lia) Dec)as(out & -> & K).
pose proof(process_call_transaction u en out (proj1(path_mapped _ _ _ _ M At)) Tx Edge)as Etx.
unfold has_word in Name,Etx;rewrite Etx in Name;injection Name as <-.
assert(EndMG:memory_globals en=memory_globals last)by(unfold memory_globals;rewrite G,Mem,Gu,Mu;reflexivity).
destruct(same_located_keys finish en out _ (eq_trans EndMG MG1) K)as(Widths & Keys).
assert(Ar:guest_arenas(set_locals ls(dec_clock iter)))by(exists old,fp,sp;exact(conj Ap O)).
destruct(transaction_recipient_in_input (set_locals ls(dec_clock iter)) last (ValWord out) src len old Mi Ar Ps Ls (proj1 Ap) ltac:(lia) Run)
as(_ & Eq & _);injection Eq as ->.
split.
{ exists iter;split;[exact Site|split;[exact Time|]];intros bo array payload rows count bs c Catalog.
apply(decoder_block_floor iter en bs payload rows count bo array c old Catalog (proj1 Ap)).
- rewrite(proj2(path_mapped _ _ _ _ M R)),(proj2 Mi);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros a Lo Hi;rewrite Mem,Mu.
destruct(decoder_prior_word (set_locals ls(dec_clock iter)) last old fp sp (ValWord old) a Mi Ap O Hi Run)
as(next & _ & _ & _ & Keep);exact Keep. }
split;[exact Widths|intros p count Pn Cn i Bound].
destruct(Keys p count Pn Cn i Bound)as(key & Word & Bnd);exists key;split;[exact Word|split;lia].
Qed.
End Qz2d55.

Module Qz2d56.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz30c Qz2d46 Qz2d44 Qzc91 Qz2d47 Qz2d48 Qz45e.

Import Qz2d49 Qz2d45 Qz2d43 Qz2d54 Qz2d53 Qz221f Qz221b Qz19a3 Qza1 Qz3c4.
Import Qz1866 Qz150d Qzca8 Qze0d.
Import Qz2d55.
Theorem process_decoder_boundary {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz15.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->
(exists iter,reached Qz15.entry_call start tx_iteration iter /\lower<=clock iter /\
forall bo arr pl rows n bs c,prior_withdrawal_catalog iter bo arr pl rows n bs c ->represented_rows en bs(segments_below tx)) /\
located_keys en tx(fun key=>w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Input Name.
destruct(process_decoder_boundary_range start en lower tx M R Cut Input Name)as(Origin & Width & Keys).
split;[exact Origin|split;[exact Width|]];intros p n Pn Cn j Bound.
destruct(Keys p n Pn Cn j Bound)as(key & Word & Low & High);exists key;auto.
Qed.
Theorem process_access_row_keys {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz15.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->located_keys en tx(fun key=>w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Input Name;exact(proj2(process_decoder_boundary start en lower tx M R Cut Input Name)).
Qed.
End Qz2d56.

Module Qz2d57.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qzd14 Qz9ca Qzd7e Qz1459 Qz1448 Qz150d Qz9ab.
Import Qz1865 Qz1866.
Definition decoded_region (base top b:word 64)(bytes:N):=b=base /\bytes=w2n top-w2n base.
Theorem fresh_decoded_layout {F}(start pre m:state 64 F) lower bs pl rows n bo arr c base tx log buf:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock pre ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->represented_rows pre bs (segments_below base) ->
88<=w2n base ->(forall hp,heap_ptr_at pre hp ->w2n base+400<=w2n hp) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(decoded_region base tx)m.
Proof.
intros M B U P Cut At Run C Sep Floor Room Group.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_ & Part).
pose proof Group as(h & os & fs & Hp & _ & _ & _ & TxEnd & _ & _ & Bl & Tr & _ & G & _).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old & _ & _);pose proof(Room tx Old)as Fit.
split;[exact Group|split].
- intros hp H b bytes [-> ->];unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len [-> ->] Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_ & _ & Bind & Ready & New).
apply in_app_or in I as[I|I];unfold segment_apart.
+ right;exact(Sep tx old Bind Ready r I addr len Seg).
+ left;pose proof(New r I addr len Seg);lia.
Qed.
End Qz2d57.

Module Qz2d58.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import alignment.
Import Qz19ba Qzd6a Qzd39 Qz432 Qz2d49 Qz2d47 Qz19a3 Qz45e.
Import Qz2d4a Qz1864 Qzb4d Qz17f3 Qz50a Qzbfd Qz2223.
Import Qz2d4b Qz2d56 Qz221f Qz16e4 Qz16e3 Qzbfc.
Import Qz2d57 Qz9ab Qz174d Qzd7f Qzd77 Qz3c4.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz15.entry_call start lower.
Hypothesis P:saved_pair_words Qz15.entry_call start lower.
Hypothesis Seed:forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem guarded_fresh_decoded en m decoded ts log buf:
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->has_word en(strlit "tx")decoded ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
active_block_transaction_tables m bs pl rows n bo arr ts log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_region decoded ts)m.
Proof.
intros Input At Cut Name Fresh Group.
destruct(guarded_decoder_origin start first lower bo arr pl rows n bs ws M B U P Seed Body en At Cut Input)
as(obj & key & End & (Tx & Cell & K & Floor & h & fp & sp & Ap & Ord & Room) & _).
unfold has_word in Name,Tx;rewrite Name in Tx;injection Tx as <-.
destruct(process_decoder_boundary start en lower decoded M At Cut Input Name)as((it & Seen & Time & Blocks) & _).
destruct(guarded_iteration start first lower bo arr pl rows n bs ws M B U P Seed Body it Seen Time)as(_ & [_ Catalog] & _).
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Seed Body At Cut)as(_ & [_ Current] & _).
assert(Site:reached Qz15.entry_call start Qz9ab.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
apply(fresh_decoded_layout start en m lower bs pl rows n bo arr ws decoded ts log buf M B U P Cut Site Fresh (Current ws eq_refl)
(Blocks bo arr pl rows n bs ws (Catalog ws eq_refl))).
- change (2701132496<=w2n decoded) in Floor;lia.
- intros hp H;unfold heap_ptr_at in H;rewrite(proj1 Ap)in H;injection H as <-;exact Room.
- exact Group.
Qed.
End Guarded.
End Qz2d58.

Module Qz2d59.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qzd14 Qz9ca Qzd7e Qz1459 Qz1448 Qz150d Qz9ab.
Import Qz1865 Qz188c.
Lemma active_gap_block_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->block_receipt_rows s bs bo arr.
Proof.
intros(top & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & ND & Gr & Range) Sep h items Bind Ready.
assert(Eq:items=old).
{ apply(bound_instance_list_unique s h top bs _ items old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
subst items;intros item I b len Seg;exact(Sep top old fresh Bl Tr Gr item(in_or_app _ _ _ (or_introl I)) b len Seg).
Qed.
Definition include_receipt (extra:word 64->N->Prop) (bo arr b:word 64)(len:N):=
extra b len \/ (b=bo /\len=receipt_region_size bo arr).
Lemma include_receipt_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
w2n bo<=w2n arr ->active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (include_receipt extra bo arr) s.
Proof.
intros(G & Bounds & Apart) Order Gap.
destruct(receipt_gap_layout s bs pl rows n bo arr tx log buf G Order Gap)as(_ & Fits & Sep).
split;[exact G|split].
- intros h H b len [I|I];[exact(Bounds h H b len I)|exact(Fits h H b len I)].
- intros h old fresh H Bl Tr Gr item I b len c k [Q|Q] Seg;
[exact(Apart h old fresh H Bl Tr Gr item I b len c k Q Seg)|exact(Sep h old fresh H Bl Tr Gr item I b len c k Q Seg)].
Qed.
End Qz2d59.

Module Qz2d5a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Local Abbreviation price := (binding_name "price").

Import Qz1890 Qz2d58 Qz2d57 Qz19ba Qz1865 Qz9ab Qz19a3 Qz208 Qz3ce Qzc8f Qz150d Qzd83.
Definition decoded_account_regions bs pl rows n bo arr ts log buf decoded b len :=
high_account_regions bs pl rows n bo arr ts log buf b len \/decoded_region decoded ts b len.

Lemma decoded_account_layout {F}(s:state 64 F)bs pl rows n bo arr ts log buf decoded:
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_region decoded ts)s ->
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_account_regions bs pl rows n bo arr ts log buf decoded)s.
Proof.
intros(G & Range & Sep).
destruct(high_account_layout s bs pl rows n bo arr ts log buf G)as(_ & RangeH & SepH).
split;[exact G|split].
- intros h H b len [I|I];[exact(RangeH h H b len I)|exact(Range h H b len I)].
- intros h os fs H Bl Tr Gr item I b len x k [A|A];
[exact(SepH h os fs H Bl Tr Gr item I b len x k A)|exact(Sep h os fs H Bl Tr Gr item I b len x k A)].
Qed.

Import Qz2d1a Qz188a Qzff3 Qz257 Qzd6e Qz9af Qzd14 Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Definition receipt_decoded_regions bs pl rows n bo arr ts log buf decoded :=
include_receipt(decoded_account_regions bs pl rows n bo arr ts log buf decoded)bo arr.
End Qz2d5a.

Module Qz2d5b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Import Qz18a4 Qz2226 Qz188a.
Import Qz2d14 Qz2d3d Qz2d5a Qz2d57 Qz2d0d.
Import Qz2d59 Qz1839.
Theorem price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key decoded storage:
let reg:=sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key in
let small:=sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=w2n decoded ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->has_word p(strlit "sender")key ->
query_owned reg key ->ordinary_mark_layout bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->ordinary_mark_layout bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->storage_root_cells ts storage p ->
ordinary_mark_layout bs pl rows n bo arr ts log buf reg e /\
forall b len a,reg b len ->contained_word b len a ->w2n bo<=w2n a ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros reg small D start U P Out Site Path Cut Bo J SB Bs Arr Dec Code Fl Ts Low Buf Fit Sender Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(High:forall b len,reg b len ->w2n bs<=w2n b)by(intros b len [[[[_ H]|[-> _]]|[-> _]]|[-> _]];lia).
assert(Own:w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64).
{ intro H;left;left;left;split;[apply Qze0e.active_key_region|exact H]. }
destruct(price_check_path input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound & en & z & rv & Edge & Tail & Visit & Run & Time & InFrame & OutFrame & Name & BoundName).
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Name;exact Sender).
assert(Le:ordinary_mark_layout bs pl rows n bo arr ts log buf reg en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame en));rewrite InFrame;exact L).
assert(Lse:ordinary_mark_layout bs pl rows n bo arr ts log buf small en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf small(state_frame en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(returning_check_regions input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia) Low Buf Code Ts High Own Q Le Ce)as(Lz & Cz & CheckWords).
assert(Ee:storage_root_cells ts storage en)by(change(storage_root_cells ts storage(state_frame en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia) Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_ & _ & Ez).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr ts log buf reg bound)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame bound));rewrite OutFrame;exact Lz).
assert(Eb:storage_root_cells ts storage bound)by(change(storage_root_cells ts storage(state_frame bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:has_word bound(strlit "sender")key)by(unfold has_word;rewrite BoundName;exact Sender).
destruct(second_account_regions input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q & Seen & End & Sq & Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia) Low Buf ltac:(lia) High Q Lb Cb)as(Lq & Cq & LookupWords & Saved).
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge) Seen)as Rq.
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)as(sk & log0 & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite J in J0;injection J0 as <-.
destruct(ordinary_edits_preserve_region input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo (proj1(Names _ _ Rq)) SB ltac:(lia) Arr Fl Ts Low Buf ltac:(lia) Fit Q Sq Order High
(conj Lq(conj Cq(Saved storage ltac:(lia) Order Eb))))as((LeNd & _ & _) & EditWords).
split;[exact LeNd|].
intros b len a R A Lo Hi.
rewrite(EditWords _ _ a R A ltac:(lia)),(LookupWords _ _ a R A).
change(memory(state_frame bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia) ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End Qz2d5b.

Module Qz2d5c.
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
Import Qz15 Qz1d0 Qz157b Qz1e3 Qzb Qz1e2 Qz102e Qzb4d Qz1837 Qz17f3 Qz1d1 Qz351 Qz50a Qz16e4 Qzbfd Qz2217 Qzd44 Qz45e Qz30c Qz7ca Qzaf Qzca2 Qz221b Qz221f Qz8b Qz1e Qzf Qzd Qz45f Qz12c Qz3cc Qz26 Qz2ef Qz1a0 Qz96 Qzbfe Qzbfc.
Open Scope N_scope.
Local Opaque guestAst guest_table.


(* The row addresses come from the decoder. Keep their original heap ceiling
   even when transaction setup advances the heap pointer. *)
Definition decoded_key_band {F}(s:state 64 F) (tx top:word 64) :=
w2n tx+400<=w2n top /\
forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->
forall j,j<w2n n ->w2n(indexed_word p(n2w j)24)+8<=w2n top.

Lemma entry_key_band {F}(s:state 64 F) tx top P :
heap_ptr_at s top ->w2n tx+400<=w2n top ->located_keys s tx P ->decoded_key_band s tx top.
Proof.
intros Hp Fit (L & _);split;[exact Fit|].
intros p n B C j J;destruct(row_key_cell_bounds s tx p n j L B C J)as(h & fp & sp & (H & _) & _ & _ & End).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;exact End.
Qed.

Lemma key_band_headers {F}(s t:state 64 F) tx top :
decoded_key_band s tx top ->
(forall d,d=208 \/ d=216 ->gas_cell t tx d=gas_cell s tx d) ->decoded_key_band t tx top.
Proof.
intros(Fit & Bound) Same;split;[exact Fit|].
intros p n B C;rewrite(Same 208 (or_introl eq_refl))in B;rewrite(Same 216 (or_intror eq_refl))in C;exact(Bound p n B C).
Qed.
End Qz2d5c.

Module Qz2d5d.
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
Import Qz15 Qz1d0 Qz157b Qz1e3 Qzb Qz1e2 Qz102e Qzb4d Qz1837 Qz17f3 Qz1d1 Qz351 Qz50a Qz16e4 Qzbfd Qz2217 Qzd44 Qz45e Qz30c Qz7ca Qzaf Qzca2 Qz221b Qz221f Qz8b Qz1e Qzf Qzd Qz45f Qz12c Qz3cc Qz26 Qz2ef Qz1a0 Qz96 Qzbfe Qzbfc.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2d5c Qz3ca Qz3c3 Qz3bc.
Lemma relocated_decoder_keys {F}(s t:state 64 F) decoded top next fp sp P:
located_keys s decoded P ->heap_ptr_at s top ->arena_pointers t next fp sp ->ordered_arenas next fp sp ->
w2n top<=w2n next ->(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->
located_keys t decoded P /\decoded_key_band t decoded top.
Proof.
intros(L & Keys) Hp At Ord Grow Words.
pose proof L as(p & n & widths & B & Count & Len & Sum & Stored & (h & f & st & Ap & _ & Fit & Bound) & Above).
unfold heap_ptr_at in Hp;rewrite(proj1 Ap)in Hp;injection Hp as <-.
assert(Header:forall d,d<=216 ->gas_cell t decoded d=gas_cell s decoded d).
{ intros d H;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Width:forall j,j<w2n n ->memory t(row_field p(n2w j))=memory s(row_field p(n2w j))).
{ intros j J;assert(N:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Above _ N);lia|exact(Bound _ N)]. }
split;[split|].
- exists p,n,widths;split;[rewrite Header by lia;exact B|split;[rewrite Header by lia;exact Count|]].
split;[exact Len|split;[exact Sum|split]].
+ eapply transport_widths;[exact Stored|intros j J;apply Width;lia].
+ split;[|exact Above];exists next,fp,sp;split;[exact At|split;[exact Ord|split;[lia|intros j J;specialize(Bound j J);lia]]].
- intros q count Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q count Q N j J)as(key & Cell & K);exists key;split;[|exact K].
destruct(row_key_cell_bounds s decoded q count j L Q N J)as(h' & _ & _ & (H & _) & _ & Lo & Hi).
rewrite(proj1 Ap)in H;injection H as <-;rewrite Words by lia;exact Cell.
- apply(key_band_headers s t decoded h (entry_key_band s decoded h P (proj1 Ap) Fit (conj L Keys))).
intros d [->| ->];apply Header;lia.
Qed.
End Qz2d5d.

Module Qz2d5e.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz87a Qz87e Qz1e2.
Import Qz1a0 Qz2be Qzc93 Qz208 Qzc96 Qz2ef Qz351 Qz509 Qzc92 Qz9c Qz9d Qzb Qzc4 Qz258 Qz12c Qz1d5 Qzd7.
Import Qzc97.
Import Qz157b Qz3d5.
Import Qz5f6.
Local Example transaction_environment_observer:
forallb(excluded_entry environment_mark arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem environment_allocation_arenas {F}(start e:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start environment_allocation e ->
lower<=clock e ->guest_arenas e.
Proof.
intros M B U P At Cut.
refine(paired_source_arena environment_mark start e environment_allocation lower transaction_environment_observer env_init_exclusion
eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz2d5e.

Module Qz2d5f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Import Qz18a4 Qz2226 Qz188a.
Import Qz2d14 Qz2d3d Qz2d5a Qz2d57 Qz2d0d.
Import Qz2d5b Qz2d4a Qz2d47 Qz19ba Qz208 Qz3ce Qzc8f Qz19a3 Qz9ab Qz18b1 Qzc7 Qz2d04 Qzff3 Qz342 Qz248 Qz157f Qz9b0.
Import Qz2d5d Qz2d5e Qz2d56 Qz221f Qz2d5c.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1e33 Qz2d59 Qz1839 Qz1865 Qz188c Qz183a Qz1830.
Import Qz145a.
Definition environment_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr:=
forall tx log buf,active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).

Lemma environment_receipt_gap_intro {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
environment_receipt_gap s bs pl rows n bo arr.
Proof.
intros (h & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tr & _ & Gr & _) Gap
tx' log' buf' (h' & os & fs & _ & _ & _ & _ & _ & _ & Ts' & _) top xs ys B T G.
rewrite Ts in Ts';injection Ts' as <-.
destruct(record_groups_agree s h top bs tx _ _ old fresh xs ys _ _ Bl Tr Gr B T G)as(<- & <-).
exact(Gap h old fresh Bl Tr Gr).
Qed.
End Qz2d5f.

Module Qz2d60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import Qz5f6 Qz17f4 Qz186a Qz1800 Qz1dd Qz17ff Qz180f Qz2e3 Qz30f Qz17f5 Qz1758 Qz186e Qz489 Qz505 Qz1d1 Qz157f Qz17f3 Qz1810 Qze0d Qz143a Qz24e.
Import alignment.
Import Qz186f Qz96.
Import Qz1029 Qz953 Qz5d6 Qz5d4 Qz7b4 Qz248 Qzc0 Qz1df Qz9b Qzb0 Qz2e9 Qze82 Qz5dc Qz489 Qz78e Qz785 Qz257 Qz10b3 Qz14b3 Qz3c6 Qz422 Qz424 Qz647 Qz428 Qz180b Qz13b Qzd5 Qz45e Qz11.
Import Qz180c Qz1870 Qz17fe Qz150d.
Import Qz1873 Qz1871 Qz1872 Qza1 Qze0d Qz17ff Qz17f3 Qz17f4 Qz186e.
Import Qz505 Qz24e Qz1758 Qz17f5 Qz1800 Qz1810 Qz180f Qz2e3 Qz1d1 Qz7d2 Qz5d5 Qz5f6.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Import asm.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qzc7 Qz19f Qz51e Qz5c2 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz51c Qz51f Qz524 Qz1bd.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Import Qz5cc Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3 Qz5f4 Qz1029 Qz5cd Qz1036 Qz102a Qz1033 Qz342 Qz174f Qz180c Qz1800 Qz157f Qz180d Qz180e Qzffe Qz8e Qz197.
Import Qz157b Qz1db Qz180f Qz1758 Qz15 Qz150d Qz7d2 Qz1a0 Qz10e2 Qzc93 Qz1810 Qz489.
Import Qz1811 Qz186f Qz1870 Qz1871 Qz1872 Qz186a Qz5f6.
Import Qz17fe Qz1756 Qz1755 Qz17f4 Qz17ff Qz17f3 Qze0d.
Import extra.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz30f Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz157b Qz16e6 Qz45e Qz428 Qz45d.
Import Qz5f6 Qz1875 Qz187e Qz187d Qz186a Qz1a0 Qz819 Qz1880 Qz174e Qz1755 Qze0d Qz1db Qz1810 Qz1758 Qz1837 Qz1d1 Qz24e Qz197 Qz1874 Qzaf Qz7ca.
Import Qz174d Qz1830 Qz189c Qz189d Qz189a Qzb1b Qzb4d Qz1897 Qz18a4 Qz257 Qz17f3.
Import Qz1e2 Qz18a6 Qz18a9 Qz9ee Qz18a7 Qz17f5 Qz17ff Qz5b4 Qz847 Qz125f Qz96.
Import Qz1882 Qz1871 Qz1873 Qz1870 Qz186f Qz18b0 Qz18b2 Qz1029 Qz5e9 Qz1038 Qz953 Qz958 Qz9c Qz18d9.

(* the al_addrs slots are older words from the al_keys binding to msg_new: the suffix stores only te+96..te+192, and its memcpy/keccak/allocator writes land above the heap at al_keys *)
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition listed_cut:=Eval vm_compute in before_mark mark_msg after_listed_rows.
Definition listed_sites:=Eval vm_compute in spine_sites prefix_leaf mark_msg listed_cut.
Definition word_local(x:varname):bool:=existsb(fun n=>bool_decide(n=x))(map strlit ["al_addrs";"nal";"al_keys";"nkeys";"index";"txh"]).
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition pair_head(sh:shape):bool:=match sh with Comb(One::One::_)=>true|_=>false end.
Definition store_good(x:varname)(sh:shape):bool:=(negb(word_local x) || is_one sh) && (negb(bool_decide(x=strlit "intrinsic")) || pair_head sh).
Example guest_store_good:forallb(function_good store_good)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition value_one(v:exp 64):bool:=match v with
|Var Local x=>word_local x
|Op _ _ |panLang.Const _=>true
|panLang.Load One _=>true
|RField i(Var Local x)=>bool_decide(x=strlit "intrinsic") &&(i<?2)
|_=>false end.
Definition te_store(q:prog 64):=match q with
|panLang.Store(Op asm.Add[Var Local k;panLang.Const c])v=>bool_decide(k=strlit "te") &&(w2n c<?193) &&value_one v
|_=>false end.
Example listed_checks:
forallb(piece_ok prefix_leaf(fun f=>prefix_reader f || environment_writer f))(spine_pieces mark_msg listed_cut)=true /\
forallb(fun q=>negb(residual_leaf q) || te_store q)listed_sites=true /\
forallb site_shape listed_sites=true /\
excludes_site no_mark call_clean listed_cut=true /\fw [] listed_cut=true /\output_tail_floor_check listed_cut=true /\
excludes_site no_mark clean listed_cut=true /\
forallb(excluded_entry te_store clean)(functions guestAst)=true /\
forallb(fun k=>forallb(Qz257.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow listed_cut)(map strlit ["keccak_st";"keccak_pad"])=true /\
keeps_local(strlit "te")listed_cut && nobind(strlit "te")listed_cut=true /\
filter memcpy_site listed_sites=[copy_site false;copy_site true] /\
first_mark mark_msg after_listed_rows=Some msg_node /\
forallb tracked_allocator_site listed_sites=true /\decls_good store_good listed_cut=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example listed_binding:exists args,listed_cut=DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail.
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma one_val(v:panSem.v 64):is_one(shape_of v)=true ->exists w,v=Val w.
Proof. destruct v;cbn;[eauto|discriminate|discriminate]. Qed.

Lemma pair_head_vals(vs:list(panSem.v 64)):pair_head(shape_of(RStruct vs))=true ->exists w0 w1 rest,vs=Val w0::Val w1::rest.
Proof.
destruct vs as[|v0[|v1 rest]];cbn;try discriminate.
- destruct v0;cbn;discriminate.
- destruct v0,v1;cbn;try discriminate;eauto.
Qed.

Lemma value_one_len {F}(u:state 64 F) v val:good_locals store_good u ->value_one v=true ->eval u v=Some val ->list.LENGTH(flatten val)<=1.
Proof.
intros G Vo E.
destruct v as[w|k x|es|i e|nm fl|fld e|sh ad|ad|ad|op es|op es|cmp e1 e2|sh e1 e2| | |];cbn[value_one]in Vo;try discriminate Vo.
- cbn[eval]in E;injection E as <-;cbn;lia.
- destruct k;[|discriminate Vo].
cbn[eval]in E;pose proof(G _ _ E)as Gx;unfold store_good in Gx;rewrite Vo in Gx;cbn[negb orb andb]in Gx.
apply andb_true_iff in Gx as(One & _);destruct(one_val _ One)as(w & ->);cbn;lia.
- destruct e as[w|k y|es|j e'|nm fl|fld e'|sh' ad|ad|ad|op es|op es|cmp e1 e2|sh' e1 e2| | |];try discriminate Vo.
destruct k;[|discriminate Vo].
apply andb_true_iff in Vo as(Nm & Lt);apply bool_decide_spec in Nm;subst y;apply N.ltb_lt in Lt.
cbn[eval]in E;destruct(FLOOKUP(locals u)(strlit "intrinsic"))as[val0|]eqn:L;[|discriminate E].
pose proof(G _ _ L)as Gx;unfold store_good in Gx;rewrite(proj2(bool_decide_spec _)eq_refl)in Gx.
apply andb_true_iff in Gx as(_ & Ph);cbn[negb orb]in Ph.
destruct val0 as[w|vs|nm fl];try discriminate E.
destruct(pair_head_vals vs Ph)as(w0 & w1 & rest & ->).
destruct(_ <? _)%N in E;[|discriminate E];injection E as <-.
assert(I:i=0 \/i=1)by lia;destruct I as[->| ->];cbn;lia.
- destruct sh;try discriminate Vo;cbn[eval]in E.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval u ad)as[vv|];[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _);[injection E as <-;cbn;lia|discriminate E].
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate E].
destruct(wordLang.word_op _ _);cbn in E;[injection E as <-;cbn;lia|discriminate E].
Qed.

Lemma te_store_shape q:te_store q=true ->exists c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v /\w2n c<193 /\value_one v=true.
Proof.
intros T;unfold te_store in T.
repeat match type of T with context[match ?z with _=>_ end]=>destruct z;try discriminate T end.
repeat rewrite andb_true_iff in T;destruct T as((Nm & Lt) & Vo).
apply bool_decide_spec in Nm;subst;apply N.ltb_lt in Lt;eexists _,_;split;[reflexivity|auto].
Qed.

Import Qz186b.
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad x:word 64).
Hypothesis Mt:mapped t.
Hypothesis Ht:heap_ptr_at t h.
Hypothesis Lt:w2n h<=w2n heap_limit.
Hypothesis Layout:keccak_scratch_layout t st pad sponge_frontier.
Hypothesis Te:has_word t(strlit "te")te0.
Hypothesis Above:w2n sponge_frontier<=w2n x.
Hypothesis TeBelow:w2n te0+200<=w2n x.
Hypothesis Below:w2n x+8<=w2n h.
Hypothesis Good:good_locals store_good t.
Local Abbreviation body:=listed_cut.
Local Abbreviation P:=(fun u:state 64 F=>memory u x=memory t x).

Lemma slot_same(u v:state 64 F):memory_globals v=memory_globals u ->P u ->P v.
Proof. clear TeBelow. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.

Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & Root & _).
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma listed_dest_fresh q f args u y:reached body t q u ->calls_here q f args ->dest_base f args=Some y ->memb y call_names=true ->
exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n heap_limit.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & Fw & Fl & _).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h<=w2n hp<=w2n heap_limit).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body t(w2n h)(proj1 Mt)HA [] q u Fw(fun z I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.

Lemma listed_sponge q u:reached body t q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & K & _).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body t q u(proj1 Mt)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body t q u(proj1 Mt)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* the memcpy destinations into al_keys, which is the allocation at t *)
Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof. clear TeBelow.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args & B).
rewrite B in Lex.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Lex)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high);
[exact(mapped_preserved _ _ _ _ Run Mt)|apply bind_same|exact Lt|exact Tail].
Qed.

Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->te_store(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & Root & TeClean & _).
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(excluded_body te_store clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach te_store clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
congruence.
Qed.

Lemma slot_store_apart q:te_store q=true ->
(forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->
w2n c<193 ->w2n te0+w2n c<dimword 64 /\
(w2n te0+w2n c+8<=w2n x \/ w2n x<w2n te0+w2n c)) ->
preserves_phrase body t P q.
Proof. clear Ht Lt Layout Above Below TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Keep & _ & _ & _ & Decls).
intros Ts Apart;destruct(te_store_shape q Ts)as(c & v & -> & Lc & Vo).
destruct(Apart c v eq_refl Lc)as(Fit & Where).
intros u r w At Pu Run _.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(lreach_lkeep _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:has_word u(strlit "te")te0)by(unfold has_word in *;rewrite Lte;exact Te).
assert(Off:fixed_offset(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))
by(cbn[fixed_offset];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(fixed_address _ _ _ u te0 Off Tu)as A.
destruct(reached_good_locals store_good guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu & _).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _ <-;exact Pu].
pose proof(value_one_len u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- rewrite(stores_below _ _ _ _ W x ltac:(rewrite Ad;lia));exact Pu.
- rewrite(mapped_stores_before _ _ _ _ x W ltac:(rewrite Ad;lia));exact Pu.
Qed.

Lemma slot_store q:te_store q=true ->preserves_phrase body t P q.
Proof.
intros Site;apply(slot_store_apart q Site);intros c v Eq LtC.
pose proof(w2n_lt x);split;[lia|left;lia].
Qed.

Lemma slot_memcpy q args:List.In q listed_sites ->site_shape q=true ->calls_here q(strlit "memcpy")args ->
preserves_invocation body t P q(strlit "memcpy")args.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Copies & _).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site listed_sites))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high & ->).
assert(Ea:args=Qz1811.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(writer_returns u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
destruct(listed_copy_cursor u high At)as(keys & k & Keys & K & Room).
pose proof(proj1(writer_site_shape _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some y)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p & Ly & Lo & Hi).
pose proof(memcpy_keep u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room Av D0 N2)as(Base & Room' & Fit);
split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
cbv beta;rewrite(Keep x Below);exact Pu.
Qed.

Lemma slot_keccak q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body t P q(strlit "keccak256")args.
Proof. clear TeBelow.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(writer_returns u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p & Ly & Lo & Hi).
pose proof(listed_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u v _ b ls rt ret st pad(fun a=>a=x)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a ->;change(w2n sponge_frontier)with 2701132496 in Above;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u y a1 a2 p vs o Ly Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])
Run)as Keep.
cbv beta;rewrite(Keep x eq_refl);exact Pu.
Qed.

Theorem listed_slot_spine:
(forall q,List.In q listed_sites ->te_store q=true ->preserves_phrase body t P q) ->
spine_ok body t P mark_msg body.
Proof. clear TeBelow.
intros Stores.
destruct listed_checks as(Check & Only & Shapes & _ & _ & Fl & _ & _ & _ & _ & _ & _ & Tracked & _).
apply(spine_check_sound body t P slot_same prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mt)_ _ A)E).
+ apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
assert(Tr:tracked_observer q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
cbn[tracked_allocator_site]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(observed_output_floor tracked_observer body t u q(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|lia]) Rloc Tr)as(hu & Hu & Low & High).
destruct(allocator_effect u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_ & Keep & _).
cbv beta;rewrite(Keep x ltac:(lia));exact Pu.
* pose proof Shapes as Shq;apply List.forallb_forall with(x:=q) in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem listed_slot_frame_at a:
(forall q,List.In q listed_sites ->te_store q=true ->preserves_phrase body t P q) ->
caller_path mark_msg msg_node a after_listed_rows t ->memory a x=memory t x.
Proof.
intros Stores Path;pose proof(listed_slot_spine Stores)as Ok.
apply(cut_path_preserves_head body t P mark_msg
ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ t Path (reached_root _ _) Ok);reflexivity.
Qed.
Theorem listed_slot_frame a:caller_path mark_msg msg_node a after_listed_rows t ->memory a x=memory t x.
Proof. apply listed_slot_frame_at;intros q _;apply slot_store. Qed.
End Slots.
End Qz2d60.

Module Qz2d61.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz2c0 Qzc.
Import Qz3b7 Qz1d4 Qz9c Qz12c Qz1e4 Qz2c1 Qz171 Qzb0 Qz8b Qz1c Qz209.
Definition copy_count:prog 64:=Store(increment (strlit "te")(n2w 152))(tx_field 280).
Definition copy_array:prog 64:=Store(increment (strlit "te")(n2w 144))(tx_field 272).
Definition enable_copy:exp 64:=Cmp asm.NotEqual (Var Local(strlit "issc"))(Const(n2w 0)).
Definition install_auth:=If enable_copy (Seq copy_array copy_count) Skip.
Definition after_install:=match find_binding(strlit "issc") tx_body with Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.




Local Opaque guest_table evaluate after_install.
Lemma setcode_tag {F} (s t:state 64 F) ret:
evaluate(function_body guestFn_tx_is_setcode,s)=(Some(panSem.Return ret),t) ->
exists tag,eval s (tx_field 0)=Some(ValWord tag) /\ret=ValWord(if decide(tag=n2w 4) then n2w 1 else n2w 0).
Proof.
intro E;
change(evaluate(Seq(If(Cmp asm.Equal(tx_field 0)(Const(n2w 4))) (panLang.Return(Const(n2w 1))) Skip)(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body eval] in E.
fold(eval s (tx_field 0)) in E;destruct(eval s (tx_field 0)) as [[[tag]| |]|] eqn:Tag;try discriminate E.
exists tag;split;[reflexivity|];cbn [asm.word_cmp ValWord] in E;destruct(decide(tag=n2w 4)) as [->|Neq].
- change(evaluate(panLang.Return(Const(n2w 1)),s)) with (evaluate(panLang.Return(Const(n2w 1)),s)) in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;injection E as <- _;reflexivity.
- assert(Off:bool_decide(tag=n2w 4)=false) by (destruct(bool_decide(tag=n2w 4)) eqn:O;[apply bool_decide_spec in O;contradiction|reflexivity]).
rewrite Off in E;rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E;rewrite (evaluate_eqn (panLang.Return _)) in E;injection E as <- _;reflexivity.
Qed.

Import Qz22 Qz128.
End Qz2d61.

Module Qz2d62.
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
Import Qz1d0 Qz15 Qzf Qzd Qz1dd Qz24e Qz8a Qzb.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1837.
Import Qz186b Qz1e Qz96 Qz22 Qz1d1 Qz1e3.
Import alist.
Import Qz2d61 Qz3b7 Qz12c Qza1 Qz22 Qz1098 Qz3cc.

Lemma creation_setcode_test {F}(s t:state 64 F) tx pc ls rt v:
code s=guest_table ->has_word s(strlit "tx")tx ->gas_cell s tx 0<>panSem.Word(n2w 4) ->
Qz1d0.entry_call s(strlit "tx_is_setcode")[Var Local(strlit "tx")]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord(n2w 0) /\memory t=memory s.
Proof.
intros C Tx Diff (vs & Args & L & _) Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tx in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(function_body guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ C Fn L)as(-> & -> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(T:has_word en(strlit "tx")tx)by(unfold has_word,en;cbn [set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(setcode_tag en t v Run)as(tag & Read & ->).
assert(Tag:gas_cell s tx 0=panSem.Word tag)by(exact(table_field_read en tx 0 tag T Read)).
split;[destruct(decide(tag=n2w 4))as[->|];[contradiction|reflexivity]|].
exact(f_equal fst(read_only_sound (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_tx_is_setcode) eq_refl en t _ C Run)).
Qed.
End Qz2d62.

Module Qz2d63.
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
Import Qzb Qz2d60 Qz2d61 Qz2d62 Qz125c Qz24e Qz1e2 Qz174f Qz1029 Qz102a Qz17f3 Qz1d1 Qz1e Qz1e3 Qz1d0 Qz1dd Qz12c Qzf Qz1df Qz186a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition auth_cut_tail:=before_mark mark_msg after_install.
Definition listed_auth_test:=DecCall(strlit "issc")One(strlit "tx_is_setcode")[Var Local(strlit "tx")]
(Seq install_auth auth_cut_tail).
Definition count_write(q:prog 64):bool:=match q with
|panLang.Store dst _=>match fixed_offset(strlit "te")dst with Some n=>n=?152|None=>false end
|_=>false end.
Example listed_guard_sites:
binding_before_sites(binding_name "issc")count_write listed_cut=Some listed_auth_test /\
forallb(fun q=>negb(count_write q))(subs auth_cut_tail)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem creation_copy_unreachable {F}(t:state 64 F):
mapped t ->
(forall s,caller_path(binding_name "issc")listed_auth_test s listed_cut t ->
exists tx,has_word s(strlit "tx")tx /\gas_cell s tx 0<>panSem.Word(n2w 4)) ->
forall u,~reached listed_cut t copy_count u.
Proof.
intros M NonType u At.
assert(Lex:lreach listed_cut t copy_count u)by(exact(slot_te_in_root t M _ _ u At eq_refl)).
destruct listed_guard_sites as(Find & NoLater).
destruct(binding_before_sites_sound _ _ _ _ t u _ Find Lex eq_refl)as(s & Path & Tail).
destruct(NonType s Path)as(tx & Name & Diff).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Tail)as[(Bad & _)|(pc & ls & rt & val & z & Ent & Run & _ & Way)];[discriminate Bad|].
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ Path))as C.
destruct(creation_setcode_test s z tx pc ls rt val C Name Diff Ent Run)as(-> & _).
destruct(lreach_seq _ _ _ _ _ Way)as[(Bad & _)|[Inside|(last & _ & Later)]];[discriminate Bad| |].
- destruct(lreach_if _ _ _ _ _ _ Inside)as[(Bad & _)|(w & Guard & Child)];[discriminate Bad|].
assert(Off:w=n2w 0).
{ unfold enable_copy in Guard;cbn [eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;injection Guard;auto. }
subst w;change(lreach panLang.Skip (set_var (strlit "issc")(ValWord(n2w 0))(set_locals(locals s)z)) copy_count u)in Child.
pose proof(lreach_sub _ _ _ _ Child)as Bad;destruct Bad as[Bad|[]];discriminate Bad.
- pose proof(lreach_sub _ _ _ _ Later)as Member.
apply List.forallb_forall with(x:=copy_count)in NoLater;[discriminate NoLater|exact Member].
Qed.
End Qz2d63.

Module Qz2d64.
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
Import Qzb Qz2d60 Qz2d61 Qz1d1 Qz45e Qz428 Qz1e Qz1a0 Qz9b Qz96 Qz5e9 Qz186a Qz958 Qz12c Qz1d0 Qz1dd Qzf Qz1df.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition count_neighbor q:=match q with
|panLang.Store dst _=>match fixed_offset(strlit "te")dst with
|Some off=> (off+8<=?152) || (152<?off)|None=>true end
|_=>true end.
Example listed_count_writers:filter(fun q=>te_store q && negb(count_neighbor q))listed_sites=[copy_count].
Proof. vm_compute;reflexivity. Qed.

Theorem listed_authorization_count {F}(t a:state 64 F)h te st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
has_word t(strlit "te")te ->w2n sponge_frontier<=w2n te ->w2n te+200<=w2n h ->
good_locals store_good t ->(forall u,~reached listed_cut t copy_count u) ->
caller_path mark_msg msg_node a after_listed_rows t ->gas_cell a te 152=gas_cell t te 152.
Proof.
intros M H Lim Layout Te Low Room Good No Path;set(x:=(te+n2w 152)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply frame_slot_offset;pose proof(w2n_lt h);lia).
change(memory a x=memory t x).
apply(listed_slot_frame_at t h st pad x M H Lim Layout ltac:(lia) ltac:(lia) a);[|exact Path].
intros q InQ Site;destruct(count_neighbor q)eqn:Other.
- apply(slot_store_apart t te x M Te Good q Site);intros c v -> Size.
cbn[count_neighbor fixed_offset]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];
pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>te_store q && negb(count_neighbor q))listed_sites)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
intros u r z At _ _ _;exact(False_rect _ (No u At)).
Qed.
End Qz2d64.

Module Qz2d65.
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
Import Qz1758 Qz1837 Qz489 Qz45e Qz428 Qz1a0 Qz9b Qz96 Qz958 Qzb4d Qzb Qz2d60 Qz2d61 Qz2d62 Qz125c Qz24e Qz1e2 Qz174f Qz1029 Qz102a Qz17f3 Qz1d1 Qz1e Qz1e3 Qz1d0 Qz1dd Qz12c Qzf Qz1df Qz186a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2d63 Qz2d64 Qz5e9.
Lemma earlier_spine_ok {F} root(start:state 64 F) P early late p q:
first_before early late p=Some q ->spine_ok root start P late p ->spine_ok root start P early p.
Proof.
induction p;cbn[first_before spine_ok];intros Found Ok;
lazymatch type of Found with context[if early ?node then _ else _]=>destruct(early node)eqn:Hit end;try exact I;
lazymatch type of Found with context[if late ?node then _ else _]=>destruct(late node)eqn:Stop end;try discriminate Found.
all:try solve[apply IHp;assumption].
all:destruct Ok as[Head Tail];split;[exact Head|first[eapply IHp2|eapply IHp];eassumption].
Qed.
Example listed_tag_prefix:
first_before(binding_name "issc")mark_msg listed_cut=Some listed_auth_test /\
spine_slot(binding_name "issc")(strlit "tx")listed_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem listed_creation_tag {F}(t s:state 64 F) h te tx st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
good_locals store_good t ->has_word t(strlit "te")te ->has_word t(strlit "tx")tx ->
w2n sponge_frontier<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->
caller_path(binding_name "issc")listed_auth_test s listed_cut t ->
has_word s(strlit "tx")tx /\gas_cell s tx 0=gas_cell t tx 0.
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Path.
destruct listed_tag_prefix as(Find & Slots).
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path Slots);exact Tx|].
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
set(P:=fun u:state 64 F=>memory u tx=memory t tx).
assert(Ok:spine_ok listed_cut t P mark_msg listed_cut).
{ apply(listed_slot_spine t h st pad tx M H Lim Lay Low ltac:(lia)).
intros q Member Site;apply(slot_store_apart t te tx M Te Good q Site);intros c v Eq Size.
pose proof(w2n_lt h);split;[lia|right;lia]. }
apply(path_preserves listed_cut t P ltac:(intros u v Eq Pu;unfold P in *;rewrite(f_equal(@memory _ _)Eq:memory v=memory u);exact Pu)
_ _ _ _ _ Path (reached_root _ _)(earlier_spine_ok _ _ P _ _ _ _ Find Ok));reflexivity.
Qed.
Theorem creation_count_at_message {F}(t a:state 64 F) h te tx st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
good_locals store_good t ->has_word t(strlit "te")te ->has_word t(strlit "tx")tx ->
w2n sponge_frontier<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->
gas_cell t tx 0<>panSem.Word(n2w 4) ->gas_cell t te 152=panSem.Word(n2w 0) ->
caller_path mark_msg msg_node a after_listed_rows t ->gas_cell a te 152=panSem.Word(n2w 0).
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Different Zero Path.
transitivity(gas_cell t te 152);[apply(listed_authorization_count t a h te st pad M H Lim Lay Te ltac:(lia) Room Good);[|exact Path]|exact Zero].
apply(creation_copy_unreachable t M);intros s Way.
destruct(listed_creation_tag t s h te tx st pad M H Lim Lay Good Te Tx Low Older Room Way)as(Name & Same).
exists tx;rewrite Same;auto.
Qed.
End Qz2d65.

Module Qz2d66.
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
Import Qz1d0 Qz15 Qzf Qzd Qz1dd Qz24e Qz8a Qzb.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1837.
Import Qz186b Qz1e Qz96 Qz22 Qz1d1 Qz1e3.
Import Qz18a7 Qz1257 Qzef9 Qz18d9 Qz958 Qz9d Qz2222 Qz5f6 Qz1e2 Qz2224 Qz5f5 Qz1def Qz2e3 Qz2210 Qz7f7 Qz9f3 Qz257 Qza1.
Definition stored_words(e:exp 64):option N:=
match vsize [] e with Some n=>Some n | None=>value_bound e end.
Lemma stored_words_bound {F}(s:state 64 F)e v n:good_locals size_good s ->
stored_words e=Some n ->eval s e=Some v ->list.LENGTH(flatten v)<=n.
Proof.
intros Good Bound E;unfold stored_words in Bound;destruct(vsize [] e)eqn:Static.
- injection Bound as <-;rewrite(vsize_sound [] s e v n0 ltac:(intros x sh Bad;discriminate Bad) E Static);lia.
- rewrite Qzef9.LENGTH_length;exact(value_bound_length s e n v Good Bound E).
Qed.
Fixpoint bounded_record_prefix(n:nat)(key:mlstring)(limit:N)(mark:prog 64->bool)(p:prog 64)
:option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>
if mark p then None else match record_store_offset key put with Some(off,e)=>
match stored_words e with Some count=>if w2n off+8*count<=?limit then bounded_record_prefix rest key limit mark tail else None
|None=>None end|None=>None end|_=>None end end.
Theorem bounded_record_prefix_frame {F} n key limit mark p tail:
bounded_record_prefix n key limit mark p=Some tail ->forall(s cut:state 64 F)base a,
mapped s ->good_locals size_good s ->has_word s key base ->
w2n base+limit<=w2n a ->evaluate(before_mark mark p,s)=(None,cut) ->
exists u,reached p s tail u /\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s /\globals u=globals s /\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn [bounded_record_prefix];intros Found s cut base a M Good K High Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(record_store_offset key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(stored_words rhs)as[count|]eqn:Width in Found;[|discriminate Found].
destruct(w2n w+8*count<=?limit)eqn:Bound in Found;[apply N.leb_le in Bound|discriminate Found].
cbn [before_mark]in Run;rewrite Off in Run;destruct(seq_done _ _ _ _ Run)as(mid & Put & Rest).
pose proof(record_store_offset_sound _ _ _ _ Id)as ->.
destruct(store_value _ _ _ _ Put)as(v & Val).
pose proof(stored_words_bound s rhs v count Good Width Val)as Len.
destruct(store_region s mid _ rhs (base+w)%w v M (increment_eval s _ _ w K) Val Put)as(G & W).
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply frame_slot_offset;pose proof(w2n_lt a);lia).
specialize(W a ltac:(rewrite D;lia)).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as L.
assert(Km:has_word mid key base)by(unfold has_word;rewrite L;exact K).
assert(Gm:good_locals size_good mid)by(unfold good_locals;rewrite L;exact Good).
destruct(IH _ Found mid cut base a (mapped_preserved _ _ _ _ Put M) Gm Km High Rest)as(u & Site & E & Lu & Gu & Wu).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
Example environment_authorization_fields:
bounded_record_prefix 6(strlit "te")152 array_mark environment_tail=Some access_count_binding.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_count_at_address_array {F}(s u:state 64 F)te:
mapped s ->good_locals size_good s ->has_word s(strlit "te")te ->w2n te+152<dimword 64 ->
caller_path array_mark address_array_allocation u environment_tail s ->
memory u(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Fit Path;set(a:=(te+n2w 152)%w).
assert(Pos:w2n a=w2n te+152)by(unfold a;apply frame_slot_offset;lia).
destruct(before_mark_state _ _ _ _ _ Path)as(cut & Run & Same).
destruct(bounded_record_prefix_frame _ _ _ _ _ _ environment_authorization_fields s cut te a M Good Te ltac:(lia) Run)
as(mid & Visit & Tail & _ & _ & Words).
destruct array_cut_shapes as(_ & _ & _ & Find & _ & _ & Mark).
destruct(normal_cut_prefix _ _ _ _ Find mid cut Tail)as(at_array & last & Way & Rem & Mem & _).
rewrite(before_target _ _ Mark),evaluate_eqn in Rem;injection Rem as <-.
assert(C:code mid=guest_table)by(exact(path_code _ _ (proj1 M) _ _ Visit)).
destruct environment_count_cut as(_ & _ & Check).
assert(No:returning_cell_calls access_count_binding mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(normal_prefix_word _ _ _ mid a _ _ _ _ C (returning_tree_sound _ _ mid a C No 8) Way (reached_root _ _) Check)as Word.
change(memory u a=memory s a);rewrite <-(f_equal fst Same:memory cut=memory u),Mem,Word;exact Words.
Qed.
Import Qz186c Qz5e9 Qz351 Qz2ef Qz17f3 Qz1a0 Qz9b.
Theorem environment_count_after_addresses {F}(s u t:state 64 F)te array n:
mapped s ->good_locals size_good s ->has_word s(strlit "te")te ->
w2n te+200<=w2n array ->
caller_path array_mark address_array_allocation u environment_tail s ->
heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
memory t(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Gap Path Hu Limit Nal Fit (q & b & [= <-] & Edge & Build).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))as Mu.
destruct(address_array_reserved u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr & _ & _ & Mem & _).
assert(Off:w2n(te+n2w 152)%w=w2n te+152)by(apply frame_slot_offset;pose proof(w2n_lt array);lia).
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))).
rewrite(mapped_address_builder b t array (te+n2w 152)%w Mb Arr ltac:(lia) Build),Mem.
exact(environment_count_at_address_array s u te M Good Te ltac:(pose proof(w2n_lt array);lia) Path).
Qed.
Import Qz9da Qz12c.
Example environment_allocation_sizes:decls_good size_good environment_allocation=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_count_after_addresses {F}(e u t:state 64 F)te array n:
mapped e ->good_locals size_good e ->heap_ptr_at e te ->aligned 3 te ->
w2n te+200<=w2n array ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
gas_cell t te 152=Word(n2w 0).
Proof.
intros M Good Hp Al Room Path Hu Limit Nal Fit Route.
pose proof(proj2 after_edit_shape)as Shape;rewrite Shape in Path.
destruct(cut_binding_edge array_mark address_array_allocation u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)as(pc & ls & rt & val & z & Ent & Run & Edge & Tail).
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
destruct(fresh_environment_authorizations (set_locals ls(dec_clock e)) z te val(proj1 M)Hp Al
ltac:(pose proof(w2n_lt array);lia) Run)as(-> & Zero).
lazymatch type of Tail with caller_path _ _ _ _ ?state=>set(b:=state)in * end.
rewrite <-Shape in Edge.
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) Edge)as At.
pose proof(proj1(reached_good_locals size_good guest_sizes_good _ _ _ _ (proj1 M) environment_allocation_sizes Good At))as Gb.
assert(Tb:has_word b(strlit "te")te)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold gas_cell;rewrite(environment_count_after_addresses b u t te array n(path_mapped _ _ _ _ M At)Gb Tb Room Tail Hu Limit Nal Fit Route);exact Zero.
Qed.
End Qz2d66.

Module Qz2d67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz197 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz5e5 Qz3c4 Qz3bc Qz3ca Qz2f5.
Local Opaque evaluate guest_table.
Lemma counted_address_row {F}(s t:state 64 F) tx records array tab n j total width tail:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nkeys")(n2w total) ->decoded_address_inputs s tx records array tab n ->
bounded_address_array s tab array(j+1) ->j<n ->w2n array+(n+1)*8<=w2n tab ->
stored_widths(memory s)records j(width::tail) ->
(forall i,j<=i<j+1+list.LENGTH tail ->w2n(row_field records(n2w i))+8<=w2n array) ->
evaluate(address_row_body,s)=(None,t) ->
has_word t(strlit "nkeys")(n2w(total+width)) /\stored_widths(memory t)records(j+1)tail.
Proof.
intros T A I Count Rows Old J Room [(wordwidth & WordCell & <-) Widths] Region Run.
rewrite address_row_code in Run;destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & Sum & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
pose proof(All j J) as(_ & key & Cell & KeyLow).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(_ & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }

assert(WidthCell:memory u(indexed_word records(n2w j)24+n2w 16)%w=panSem.Word wordwidth).
{ unfold indexed_word;rewrite <-WORD_ADD_ASSOC;change(memory u(row_field records(n2w j))=panSem.Word wordwidth);rewrite Below by(apply Region;lia);exact WordCell. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
assert(Acc:has_word u(strlit "acc")(indexed_word records(n2w j)24)) by(unfold has_word;rewrite Lu;exact Re).
assert(Nu:has_word u(strlit "nkeys")(n2w total)) by(unfold has_word;rewrite Lu;apply bind_other;[discriminate|exact Count]).
destruct(addition_inputs _ _ _ _ Sum) as(p & q & Left & Right & ->).
change(FLOOKUP(locals u)(strlit "nkeys")=Some(ValWord p)) in Left;rewrite Nu in Left;injection Left as <-.
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 16) Acc) Right) as Observed;rewrite WidthCell in Observed;injection Observed as <-.
split.
- unfold has_word;rewrite leave_other_local by discriminate;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite <-word_add_n2w,n2w_w2n;reflexivity.
- apply(transport_widths(memory s));[exact Widths|intros i B;apply Below,Region;lia].
Qed.
End Qz2d67.

Module Qz2d68.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz8e.
Import Qz5e5 Qz2d67 Qz3c4 Qz3bc.
Local Opaque evaluate guest_table.
Theorem counted_address_loop {F} tx records array tab n:forall ws j total(s t:state 64 F),
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nal")(n2w n) ->has_word s(strlit "nkeys")(n2w total) ->
j+list.LENGTH ws=n ->w2n array+(n+1)*8<=w2n tab ->
decoded_address_inputs s tx records array tab n ->bounded_address_array s tab array(j+1) ->
stored_widths(memory s)records j ws ->(forall i,j<=i<n ->w2n(row_field records(n2w i))+8<=w2n array) ->
evaluate(listed_address_loop,s)=(None,t) ->has_word t(strlit "nkeys")(n2w(total+slots ws)).
Proof.
induction ws as[|width tail IH];intros j total s t T A I Nl Count Len Room Rows Old Widths Region Run;
assert(J:j<=n) by lia;
assert(Fit:w2n tab<18446744073709551616) by exact(w2n_lt tab);
assert(Small:n<INT_MIN 64) by(change(INT_MIN 64) with 9223372036854775808;lia);
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i) by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia);
change(evaluate(While listed_address_guard address_row_body,s)=(None,t)) in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (listed_address_test s j n (Cast _ J)(Cast n ltac:(lia)) J Small I Nl) in Run;
[assert(Nj:j=n) by(cbn [list.LENGTH] in Len;lia);rewrite Nj,N.ltb_irrefl in Run;cbn in Run;injection Run as <-;cbn [slots fold_right];rewrite N.add_0_r;exact Count|].
cbn [list.LENGTH] in Len;assert(Lt:j<n) by lia;rewrite(proj2(N.ltb_lt _ _) Lt) in Run.
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(address_row_body,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row) as Ex;destruct r;try discriminate;contradiction. }
destruct(counted_address_row (dec_clock s) u tx records array tab n j total width tail T A I Count Rows Old Lt Room Widths ltac:(intros;apply Region;lia) Row) as(Nk & Wr).
destruct(address_row_copies (dec_clock s) u tx records array tab n j T A I Rows Old Lt Room Row) as(Ru & Bu & Iu).
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "tx") address_row_body eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:has_word u(strlit "al_addrs")array) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:has_word u(strlit "nal")(n2w n)) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "nal") address_row_body eq_refl _ _ _ Row Logic.I);exact Nl).

replace(total+slots(width::tail)) with((total+width)+slots tail) by(unfold slots;cbn [fold_right];lia).
apply(IH (j+1)(total+width) u t Tu Au Iu Nu Nk ltac:(lia) Room Ru);[replace(j+1+1) with(j+2) by lia;exact Bu|exact Wr|intros i B;apply Region;lia|exact Run].
Qed.
End Qz2d68.

Module Qz2d69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz197 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz5e5 Qz351 Qz1d0 Qz197.
Import Qz5e9 Qz2d68 Qz3c4 Qz3bc Qz3ca.
Theorem count_before_key_allocation {F}(s t:state 64 F) tx records array tab n be key ws:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s(strlit "nal")(n2w n) ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->
w2n key+27<=w2n tab ->w2n array+(n+1)*8<=w2n tab ->decoded_address_inputs s tx records array tab n ->
list.LENGTH ws=n ->stored_widths(memory s)records 0 ws ->
(forall i,i<n ->w2n(row_field records(n2w i))+8<=w2n array) ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->has_word t(strlit "nkeys")(n2w(slots ws)).
Proof.
intros T A Nl Be Cell Low Room Rows Len Widths Region Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
assert(Nwidth:list.LENGTH ws<=n) by lia;revert Len;inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(first_address_initialized s u tab array be key A Be Cell ltac:(lia) Low Put) as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Put) as(_ & Keep).
assert(Ru:decoded_address_inputs u tx records array tab n) by(apply(decoded_address_frame s u tx records array tab n Rows);intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Wu:stored_widths(memory u)records 0 ws).
{ apply(transport_widths(memory s));[exact Widths|intros j Bound;apply Keep;intro Eq;specialize(Region j ltac:(lia));rewrite Eq in Region;lia]. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst;intro Len.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
apply(counted_address_loop tx records array tab n ws 0 0 st last);[apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact T]]|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]|apply bind_same|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]|
apply bind_other;[discriminate|apply bind_same]|exact Len|exact Room|exact Ru|exact First|exact Wu|intros;apply Region;lia|exact E] end.
Qed.

Import Qz5f5 Qzca2 Qzaf Qz9b Qz1a0.
Theorem reservation_key_count {F}(s t:state 64 F) tx records array n be key:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->(n+1)*8<dimword 64 ->
has_word s(strlit "tx")tx ->has_word s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->
decoded_address_inputs s tx records array array n ->
(n=0 \/(located_widths s tx /\gas_cell s tx 216=panSem.Word(n2w n))) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
exists k,has_word t(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source (q & u & [= <-] & Edge & Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n /\slots ws<=92274688 /\stored_widths(memory s)records 0 ws /\
forall i,i<n ->w2n(row_field records(n2w i))+8<=w2n array).
{ destruct Source as[->|[(p & count & ws & P & Q & Len & Bound & Stored & (h & fp & sp & (Heap & _) & _ & _ & Range) & _) Slot]].
- exists [];split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|intros;lia]]].
- unfold gas_cell in P;rewrite(proj1 Rows) in P;injection P as <-.
rewrite Slot in Q;injection Q as <-;unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
assert(Cast:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws & Len & Max & Widths & Region).
destruct(address_array_reserved s u array n C Hp Fit Nl Small Edge) as(A & Room & Limit & Mem & G & L).
exists(slots ws);split;[|exact Max].
apply(count_before_key_allocation u t tx records array (heap_next array(n2w((n+1)*8))) n be key ws);try assumption.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold decoded_address_inputs in *;rewrite Mem;destruct Rows as(H & R & All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I) as(B & k & Cell & K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End Qz2d69.

Module Qz2d6a.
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
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5.
Import Qz5f3.
Import Qz5f4 Qza8.
Import Qz5e4 Qz5f5.
Import Qz5e5 Qz5db.
Import Qz2218.
Lemma empty_key_count {F}(s t:state 64 F):
has_word s(strlit "nal")(n2w 0) ->follows_route address_copy_path address_output_builder s after_listed_rows t ->
has_word t(strlit "nkeys")(n2w 0).
Proof.
intros Nl Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst;match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _=>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _=>cbn [eval] in E;injection E as <- end.
inversion Loop;subst;lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last)|-_=>assert(N:has_word st(strlit "nal")(n2w 0)) by(apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]);rewrite(no_list_iterations st last (bind_same _ _ _) N E);apply bind_other;[discriminate|apply bind_same] end.
Qed.
Lemma empty_reservation_count {F}(s t:state 64 F) array:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->has_word s(strlit "nal")(n2w 0) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
has_word t(strlit "nkeys")(n2w 0).
Proof.
intros C Hp Fit Nl (q & u & [= <-] & Edge & Path).
destruct(address_array_reserved s u array 0 C Hp Fit Nl eq_refl Edge) as(_ & _ & _ & _ & _ & Lu).
apply(empty_key_count u t);[unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact Nl|exact Path].
Qed.
End Qz2d6a.

Module Qz2d6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import Qz5f6 Qz17f4 Qz186a Qz1800 Qz1dd Qz17ff Qz180f Qz2e3 Qz30f Qz17f5 Qz1758 Qz186e Qz489 Qz505 Qz1d1 Qz157f Qz17f3 Qz1810 Qze0d Qz143a Qz24e.
Import alignment.
Import Qz186f Qz96.
Import Qz1029 Qz953 Qz5d6 Qz5d4 Qz7b4 Qz248 Qzc0 Qz1df Qz9b Qzb0 Qz2e9 Qze82 Qz5dc Qz489 Qz78e Qz785 Qz257 Qz10b3 Qz14b3 Qz3c6 Qz422 Qz424 Qz647 Qz428 Qz180b Qz13b Qzd5 Qz45e Qz11.
Import Qz180c Qz1870 Qz17fe Qz150d.
Import Qz1873 Qz1871 Qz1872 Qza1 Qze0d Qz17ff Qz17f3 Qz17f4 Qz186e.
Import Qz505 Qz24e Qz1758 Qz17f5 Qz1800 Qz1810 Qz180f Qz2e3 Qz1d1 Qz7d2 Qz5d5 Qz5f6.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Import asm.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qzc7 Qz19f Qz51e Qz5c2 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz51c Qz51f Qz524 Qz1bd.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Import Qz5cc Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3 Qz5f4 Qz1029 Qz5cd Qz1036 Qz102a Qz1033 Qz342 Qz174f Qz180c Qz1800 Qz157f Qz180d Qz180e Qzffe Qz8e Qz197.
Import Qz157b Qz1db Qz180f Qz1758 Qz15 Qz150d Qz7d2 Qz1a0 Qz10e2 Qzc93 Qz1810 Qz489.
Import Qz1811 Qz186f Qz1870 Qz1871 Qz1872 Qz186a Qz5f6.
Import Qz17fe Qz1756 Qz1755 Qz17f4 Qz17ff Qz17f3 Qze0d.
Import extra.
Import Qz15 Qz1d0 Qz459 Qz1e Qz5ef Qz462 Qz45a Qz16e4 Qz102e Qz16e5 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz30f Qz5d6 Qz26 Qz45f Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz157b Qz16e6 Qz45e Qz428 Qz45d.
Import Qz187e Qz187d Qz1a0 Qz1880 Qz174e Qz1755 Qze0d Qz1db Qz1810 Qz1758 Qz1d1 Qz24e Qz197 Qz1874 Qz7ca.
Import Qz174d Qz1830 Qz189c Qz189d Qz189a Qzb1b Qz1897 Qz18a4 Qz17f3.
Import Qz18a9 Qz9ee Qz18a7 Qz17f5 Qz17ff Qz5b4 Qz847.
Import Qz1882 Qz1871 Qz1873 Qz1870 Qz186f Qz18b2 Qz1029 Qz1038 Qz953 Qz9c Qz18d9.

Import Qz2d69 Qz2d6a Qz2d60 Qz2224 Qz2223 Qz2225 Qz221b Qz5db Qz5d0 Qz221a Qz2219 Qz1875 Qz5d8 Qz5d1 Qz306 Qz30a Qz5d7 Qz257 Qz5f5 Qz5e9 Qz5f6 Qz351 Qz1837 Qzb4d Qz248 Qz5d5 Qz958 Qz1e2 Qz186a Qz8b Qz18b0 Qz18a6 Qz7cd Qz125f Qz633 Qz819 Qz188e Qz182f Qz469 Qz464 Qz7aa Qz7ad Qz45c Qz87e Qz221f Qzca2 Qz3cc Qzaf Qz12c Qz96.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true
|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&
match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:
first_before array_mark mark_msg environment_allocation=Some address_array_allocation /\
first_before(binding_name "al_keys")mark_msg address_array_allocation=Some after_listed_rows /\
route_marks_off(binding_tail::address_copy_path)(binding_name "al_keys")address_array_allocation=true /\
spine_slot mark_msg(strlit "al_addrs")after_listed_rows=true /\spine_slot mark_msg(strlit "nal")after_listed_rows=true /\
spine_slot(binding_name "al_keys")(strlit "te")address_array_allocation=true /\
check_marks [] after_listed_rows=true /\writes_other_heap after_listed_rows=true /\
excludes_site mem_init_mark after_fork_routine after_listed_rows=true /\
forallb(excluded_entry(binding_name "m")Qz5d5.writer_family)(functions guestAst)=true /\
binding_name "m" msg_node=true /\
keeps_key(strlit "heap_ptr")(fun _=>false)listed_address_loop=true /\
decls_good store_good Qz15.entry_call=true /\
spine_slot mark_msg(strlit "nkeys")after_listed_rows=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma after_dec_path {F} mark target(u s:state 64 F) k sh e b:mark(Dec k sh e b)=false ->
caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

Lemma caller_route {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->
caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[-> Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm & Kd) & Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as <-.
+ destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(mid & E & P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+ destruct(after_dec_path _ _ _ _ _ _ _ _ Nm Path)as(v & Ev & Sh & P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+ destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ Nm Path)as(pc & ls & rt & val & z & _ & _ & Edge & P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.

Definition array_alloc_mark(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example array_alloc_closed:
forallb(excluded_entry array_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry array_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem array_allocation_heap {F}(start u:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start address_array_allocation u ->
lower<=clock u ->heap_ptr_at u hp ->aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C & I).
assert(A:guest_arenas u).
{ refine(paired_source_arena array_alloc_mark start u address_array_allocation lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.

Lemma warm_binding_locals {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(reached_address_table a sn(proj1 M)At)as(cont & bound & [= <-] & Binds & Tail).
change(follows_route (List.repeat seq_second 7)msg_cont bound aa_node sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]msg_cont)a msg_cont bound)in Binds.
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~Qz1d0.entry_call a(strlit "msg_new")[]msg_cont ls rt).
{ intros ls rt(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(constructor_tail_effect a bound (strlit "m")(strlit "msg_new")[]msg_cont mv M H Lim eq_refl Diff Binds)
as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Run & -> & Older & top & Top & Grow & Max).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt & ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in *.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_stores_keep_older_cells 7 (strlit "m")176(fun _=>false) msg_cont aa_node message_stores_checked b sn mv Tail Mb
ltac:(apply bind_same) ltac:(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))
as(Lsn & Gsn & _ & _ & Low).
unfold heap_ptr_at in Htab;rewrite Gsn in Htab;change(heap_ptr_at z tab)in Htab.
unfold heap_ptr_at in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(heap_next_ge mv (n2w 176));change(w2n(n2w 176:word 64))with 176;
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(heap_ptr_at z top)in Top;unfold heap_ptr_at in Top;rewrite Htab in Top;injection Top as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~Qz1d0.entry_call sn(strlit "htab_new")(constructor_operands 20 32)aa_cont ls rt).
{ intros ll rr(vv & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(constructor_tail_effect sn s1 (strlit "aa")(strlit "htab_new")(constructor_operands 20 32)aa_cont tab Ms ltac:(unfold heap_ptr_at;rewrite Gsn;exact Htab) Max eq_refl Daa Edge)
as(pc2 & ls2 & rt2 & ret2 & z2 & _ & _ & E2 & Old2 & _).
split;[intros k Ka Km;rewrite E2,set_var_key by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite set_var_key by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.

Example loop_keeps:
Qz953.keeps_local(strlit "al_addrs")listed_address_loop=true /\Qz953.keeps_local(strlit "nal")listed_address_loop=true /\
forallb(Qz257.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* the al_keys binding state: heap at the end of the address array, al_addrs and nal unchanged *)
Lemma listed_entry_state {F}(u t:state 64 F) array n:
code u=guest_table ->heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
heap_ptr_at t(heap_next array(n2w((n+1)*8))) /\has_word t(strlit "al_addrs")array /\has_word t(strlit "nal")(n2w n) /\
w2n array+(n+1)*8<=w2n(heap_next array(n2w((n+1)*8))) /\w2n(heap_next array(n2w((n+1)*8)))<=w2n heap_limit.
Proof.
intros C H Fit Nl Small(q & u1 & [= <-] & Edge & Path).
destruct(address_array_reserved u u1 array n C H Fit Nl Small Edge)as(A & Room & Limit & _ & G & L).
destruct loop_keeps as(Ka & Kn & Closed).
assert(Kloop:Qz257.keeps_key(strlit "heap_ptr")(fun _=>false)listed_address_loop=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2 & w1 & [= <-] & E1 & q3 & w2 & [= <-] & E2 & q4 & w3 & [= <-] & E3 & q5 & w4 & [= <-] & E4 & _ & ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[first_address_store]=>
destruct(store_keeps_bindings _ _ _ _ S)as(L1 & G1) end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root address_array_allocation u)Edge)E1)E2)E3)as Rst.
pose proof(path_code _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(listed_address_loop,?st)=(None,?fin)|- _=>
pose proof(run_keeps_key(strlit "heap_ptr")(fun _=>false)Closed(listed_address_loop,st)Cst Kloop _ _ R)as Kh;
pose proof(keeps_local_sound(strlit "al_addrs")(listed_address_loop,st)Ka _ _ R(or_introl eq_refl))as La;
pose proof(keeps_local_sound(strlit "nal")(listed_address_loop,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold heap_ptr_at;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(heap_next array(n2w((n+1)*8)))));
rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold has_word;rewrite La,!set_var_key by(unfold warm_index;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold has_word;rewrite Ln,!set_var_key by(unfold warm_index;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.


Lemma slot_offset(array:word 64) j:w2n array+8*j+8<dimword 64 ->w2n(indexed_word array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset;lia. Qed.

(* what the reached address-array allocation must supply: the count, the beneficiary key (above the sponge
   frontier, below the array) and, for a positive count, the decoded rows and the tx+216 count cell *)
Definition allocation_inputs {F}(u:state 64 F)(array:word 64):=exists n be key,
has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key /\
w2n key+27<=w2n array /\w2n sponge_frontier<=w2n key /\
(0<n ->exists tx records,has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array array n /\
gas_cell u tx 216=panSem.Word(n2w n) /\located_widths u tx).

(* warming_listed_rows at the msg_new binding, from the located decoded keys at the te_new binding *)
Theorem environment_listed_rows {F}(start e a:state 64 F) lower mv tx:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
good_locals store_good start ->
reached Qz15.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
has_word e(strlit "tx")tx ->located_keys e tx(fun k=>w2n sponge_frontier<=w2n k) ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
allocation_inputs u array) ->
warming_listed_rows a /\exists k,has_word a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n sponge_frontier<=w2n k).
destruct lr_checks as(F1 & F2 & Off & SlA & SlN & SlTe & Marks & Pure & NoMem & ExM & ObsM & _ & Decls & SlK).
destruct output_floor_checks as(_ & Closed & _).
destruct(split_caller_path _ _ _ _ _ _ _ Path F1)as(u & PE & PU).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(path_code _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & ArrLo & _).
assert(Hu:heap_ptr_at u array)by exact H.
destruct(array_allocation_heap start u lower array M B U Sv Ru Tu Hu)as(Al & Lim).
destruct(Inputs u array PE Hu)as(n & be & key & Nl & Small & Be & Cell & Low & BeneK & Rows).
(* keyed rows at al_addrs *)
pose proof K as(L & _).
pose proof L as(p' & n' & ws & _ & _ & _ & _ & _ & (hp & fp & sp & Ptr & Ok & Room & Region) & _).
assert(Band:row_key_band e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(row_key_cell_bounds e tx q nn j L Bq Bn J)as(hp' & fp' & sp' & Ptr' & _ & _ & Hi).
destruct Ptr as(Hp & _);destruct Ptr' as(Hp' & _);rewrite Hp in Hp';injection Hp' as <-;exact Hi. }
assert(He:exists h,heap_ptr_at e h /\w2n hp<=w2n h /\w2n h<=w2n heap_limit).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_ & Up & _);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(environment_array_keys start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu & Ku).
set(stop:=heap_next array(n2w((n+1)*8))).
(* through the copy loop to the al_keys binding *)
destruct(split_caller_path _ _ _ _ _ _ _ PU F2)as(t & PUT & PTA).
pose proof(caller_route _ _ _ t address_array_allocation u Off address_array_route PUT)as Route.
destruct(listed_entry_state u t array n Cu Hu Lim Nl Small Route)as(Ht & Aat & Nat & RoomS & LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array stop n /\keyed_rows u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' & records & Tx' & Ins & G216 & _).
unfold has_word in Tx',Txu;rewrite Txu in Tx';injection Tx' as <-.
exists records;split;[exact Txu|split;[exact(decoded_inputs_mono u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208 & _ & _).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in *;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(heap_next array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:bounded_address_array t stop array(n+1) /\keyed_slots t array(n+1)P0).
{ destruct Rows' as[Z|(records & Txr & Ins & Kr)].
- exact(keyed_reserved_addresses u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(keyed_reserved_addresses u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded & Keyed).
(* te, sponge layout and local shapes at the al_keys binding *)
destruct(transaction_environment_precedes_addresses start u array M B Ru Hu)as(te0 & Teu & TeR).
assert(Tet:has_word t(strlit "te")te0)by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(initialized_environment_sponge_after start e after_listed_rows t M B Re
(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(reached_good_locals store_good guest_store_good Qz15.entry_call start after_listed_rows t(proj1 M)Decls Gs Rt)as(Gt & _).
(* the heap at msg_new is above the array *)
assert(NoInit:forall q st args,reached after_listed_rows t q st ->calls_here q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(excluded_reach _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
assert(Ft:pointer_property(above_floor(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(runtime_heap_floor after_listed_rows t(w2n stop)(proj1 Mt)NoInit(binding_name "m")ExM Marks Pure Ft msg_node a
(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha & Hha & Lha & _).
unfold heap_ptr_at in Ha;rewrite Ha in Hha;injection Hha as <-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:has_word a(strlit "al_addrs")array)by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:has_word a(strlit "nal")(n2w n))by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlN);exact Nat).
(* the nkeys count *)
assert(Nk:exists k,has_word t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(empty_reservation_count u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' & records & Tx' & Ins & G216 & Lw).
exact(reservation_key_count u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k & Nkt & Kb);exists k;split;[unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
(* the listed rows *)
intros sn s1 tab Rsn Edge Htab.
destruct(warm_binding_locals a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc & Room2 & Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in *;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in *;lia).
destruct(Bounded j J)as(SlotRoom & key0 & Mt0 & K27).
destruct(Keyed j J)as(k0 & Mk & Pk).
rewrite Mt0 in Mk;injection Mk as <-.
set(slot:=indexed_word array(n2w j)8)in *.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply slot_offset;change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in LimS;lia. }
assert(As:has_word s(strlit "al_addrs")array).
{ unfold has_word;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n sponge_frontier)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(indexed_eval s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,indexed_word;rewrite word_mul_n2w.
apply(fresh_word_domain array(j*8));[change(w2n sponge_frontier)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|
change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(listed_slot_frame t stop te0 sponge_state_address sponge_pad_address slot Mt Ht LimS Lay Tet ltac:(lia) ltac:(lia) ltac:(lia) Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End Qz2d6b.

Module Qz2d6c.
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
Import Qz1758 Qz1837 Qz489 Qz45e Qz428 Qz1a0 Qz9b Qz96 Qz958 Qzb4d Qzb Qz2d60 Qz2d61 Qz2d62 Qz125c Qz24e Qz1e2 Qz174f Qz1029 Qz102a Qz17f3 Qz1d1 Qz1e Qz1e3 Qz1d0 Qz1dd Qz12c Qzf Qz1df Qz186a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2d65 Qz2d66 Qz5f6 Qz2d6b Qz2225 Qz2224 Qz186c Qz5f5 Qz351 Qz2219 Qz5f7 Qz1875 Qz633 Qz15 Qz7ca Qz2ef Qz186a Qz5e9 Qzef9 Qz30f Qz5d7 Qz5d6 Qz1029 Qz248 Qz5d4 Qz5d8 Qz221b Qz5d5 Qz30c Qzd Qz309 Qz1ee Qze82.
Example count_pointer_slots:
spine_slot array_mark(strlit "te")environment_tail=true /\
spine_slot(binding_name "al_keys")(strlit "tx")address_array_allocation=true /\
spine_slot mark_msg(strlit "te")after_listed_rows=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma environment_pointer_at_array {F}(e u:state 64 F)te:
mapped e ->heap_ptr_at e te ->
caller_path array_mark address_array_allocation u environment_allocation e ->has_word u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(cut_binding_edge array_mark address_array_allocation u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)
as(pc & ls & rt & val & z & (vs & _ & L & _) & Run & _ & Tail).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
destruct(Qze82.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h & Name & -> & _).
change(heap_ptr_at e h)in Name;unfold heap_ptr_at in H,Name;rewrite H in Name;injection Name as <-.
unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem ordinary_environment_creation_count {F}(start e a:state 64 F)lower tx te:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
good_locals size_good e ->good_locals store_good start ->
reached Qz15.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
lower<=clock a ->has_word e(strlit "tx")tx ->heap_ptr_at e te ->w2n sponge_frontier<=w2n tx ->
w2n tx+8<=w2n te ->gas_cell e tx 0<>panSem.Word(n2w 4) ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
exists n,has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->
has_word a(strlit "te")te /\(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1 & F2 & Off & _ & _ & SlTe & Marks & Pure & NoMem & ExM & ObsM & _ & Decls & _).
destruct(split_caller_path _ _ _ _ _ _ _ Path F1)as(u & PE & PU).
destruct(split_caller_path _ _ _ _ _ _ _ PU F2)as(t & PT & PA).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(caller_route _ _ _ t address_array_allocation u Off address_array_route PT)as Route.
destruct(transaction_permanent_floor start u address_array_allocation M Base eq_refl Ru)as(array & Hu & _).
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(array_allocation_heap start u lower array M Base U P Ru Tu Hu)as(_ & Limit).
destruct(Count u array PE Hu)as(n & Nal & Fit).
pose proof(environment_pointer_at_array e u te Me Hte PE)as Teu.
destruct(transaction_environment_precedes_addresses start u array M Base Ru Hu)as(te' & Te' & Room).
unfold has_word in Te';rewrite Teu in Te';injection Te' as <-.
destruct(transaction_environment_heap start e environment_allocation M Base eq_refl Re)as(h0 & H0 & _ & Limit0 & Al).
unfold heap_ptr_at in Hte;rewrite Hte in H0;injection H0 as <-.
assert(Hlim:w2n te<=w2n heap_limit)by exact Limit0.
pose proof(initialized_count_after_addresses e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(listed_entry_state u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht & _ & _ & End & EndLim).
assert(Tet:has_word t(strlit "te")te)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_ & TxS & TeS).
assert(Txt:has_word t(strlit "tx")tx).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PT TxS),(spine_slot_sound _ _ _ _ _ _ PE Qz2225.environment_tx_slot);exact Tx. }
assert(Head:gas_cell t tx 0=gas_cell e tx 0).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0).
destruct Route as(q & b & [= <-] & Edge & Build).
destruct(address_array_reserved u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr & _ & _ & Mem & _).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Mb.
rewrite(mapped_address_builder b t array tx Mb Arr ltac:(lia) Build),Mem.
exact(environment_to_array_cell start e u tx te M Re PE Hte Old Hlim). }
pose proof(initialized_environment_sponge_after start e after_listed_rows t M Base Re
(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(reached_good_locals store_good guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_ & Closed & _).
assert(NoInit:forall q st args,reached after_listed_rows t q st ->calls_here q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(excluded_reach _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
set(stop:=heap_next array(n2w((n+1)*8)))in *.
assert(Ft:pointer_property(above_floor(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(runtime_heap_floor after_listed_rows t(w2n stop)(proj1 Mt)NoInit(binding_name "m")ExM Marks Pure Ft msg_node a
(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h & Hha & Lha & _).
unfold heap_ptr_at in Ha;rewrite Ha in Hha;injection Hha as <-;lia. }
exact(creation_count_at_message t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia) ltac:(rewrite Head;exact Tag) Zero PA).
Qed.
End Qz2d6c.

Module Qz2d6d.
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
Import Qz15 Qz1d0 Qz157b Qz1e3 Qzb Qz1e2 Qz102e Qzb4d Qz1837 Qz17f3 Qz1d1 Qz351 Qz50a Qz16e4 Qzbfd Qz2217 Qzd44 Qz45e Qz30c Qz7ca Qzaf Qzca2 Qz221b Qz221f Qz8b Qz1e Qzf Qzd Qz45f Qz12c Qz3cc Qz26 Qz2ef Qz1a0 Qz96 Qzbfe Qzbfc.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2d5c Qz3ca Qz3c3 Qz3bc.
Import Qz2d5d Qz2225 Qz2d55 Qz221d Qz221e Qz5e4 Qz5f5 Qz5f6 Qz2219 Qz2224 Qz5f7 Qz5f0 Qz221b Qz2223 Qz2d5e Qz7cd Qz248 Qz1db Qz30c Qz19a3 Qz208 Qz2d53 Qz1d5.
Import Qz469 Qz464 Qz197 Qz1dd Qz9b.
Local Example array_arena_exclusions:
forallb(excluded_entry array_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry array_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma environment_array_heap_order {F}(start e u:state 64 F)hp array:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at e hp ->heap_ptr_at u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(reached_trans _ _ _ _ _ _ Re (cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(transaction_environment_precedes_addresses start u array M B Ru A)as(te & Named & Order).
pose proof(path_code _ _ (proj1 M) _ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(cut_binding_edge array_mark _ u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)as(pc & ls & rt & rv & z & Ent & Run & Edge & Tail).
destruct Ent as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(new_transaction_environment (set_locals ls(dec_clock e))z rv Ce Run)as(ptr & G & -> & _).
change(heap_ptr_at e ptr)in G;unfold heap_ptr_at in G;rewrite H in G;injection G as <-.
assert(Keep:spine_slot array_mark(strlit "te")environment_tail=true)by(vm_compute;reflexivity).
unfold has_word in Named;rewrite(spine_slot_sound _ _ _ _ _ _ Tail Keep)in Named.
rewrite(bind_same _ _ _)in Named;injection Named as <-;exact Order.
Qed.

Lemma reached_array_ordered {F}(start u:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start address_array_allocation u ->
lower<=clock u ->guest_arenas u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A & I).
refine(paired_source_arena array_mark start u address_array_allocation lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem allocation_listed_rows {F}(start pre e u:state 64 F) lower tx ts array:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz15.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_widths e tx ->decoded_key_band e tx ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->
caller_path array_mark address_array_allocation u environment_allocation e ->lower<=clock u ->heap_ptr_at u array ->
has_word u(strlit "tx")tx /\located_keys u tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx) /\
exists n,has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
(0<n ->exists records,gas_cell u tx 216=Word(n2w n) /\decoded_address_inputs u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(process_decoder_boundary_range start pre lower tx M R Cut Input Named)as(_ & Pre & Keys).
assert(Header:forall off,off<=216 ->gas_cell e tx off=gas_cell pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:located_keys e tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key & K & Span);exists key;split;[|exact Span].
destruct(row_key_cell_bounds pre tx q n j Pre Q N J)as(h & f & st & (Hh & _) & _ & Lo & Hi).
unfold heap_ptr_at in Hh;rewrite H in Hh;injection Hh as <-;rewrite Words by lia;exact K. }
pose proof(reached_trans _ _ _ _ _ _ Re (cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(reached_array_ordered start u lower M B U P Ru Time)as(h & fp & sp & Ap & Ord).
unfold heap_ptr_at in A;rewrite(proj1 Ap)in A;injection A as <-.
pose proof Width as(q & count & widths & _ & _ & _ & _ & _ & (old & f & stack & Ptr & OrdE & Fit & _) & _).
assert(Old:w2n old<=w2n heap_limit)by exact(proj1(proj2 OrdE)).
pose proof(environment_array_heap_order start e u old h M B Re Path (proj1 Ptr)(proj1 Ap))as Before.
destruct(relocated_decoder_keys e u tx old h fp sp _ Ke (proj1 Ptr) Ap Ord ltac:(lia)
(fun a _ End=>environment_to_array_cell start e u a old M Re Path (proj1 Ptr) End Old))as(Ku & _).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(reached_access_count start u (proj1 M) Ru)as[Zero|(other & n & Name & Nal & Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold has_word in Name;rewrite Tu in Name;injection Name as <-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(located_access_geometry u tx n h (proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records & Rows & Addr & Max & Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key & K & Low & High).
exists key;split;[exact K|lia].
Qed.
End Qz2d6d.

Module Qz2d6e.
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
Import Qz15 Qz1d0 Qz157b Qz1e3 Qzb Qz1e2 Qz102e Qzb4d Qz1837 Qz17f3 Qz1d1 Qz351 Qz50a Qz16e4 Qzbfd Qz2217 Qzd44 Qz45e Qz30c Qz7ca Qzaf Qzca2 Qz221b Qz221f Qz8b Qz1e Qzf Qzd Qz45f Qz12c Qz3cc Qz26 Qz2ef Qz1a0 Qz96 Qzbfe Qzbfc.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2d5c Qz3ca Qz3c3 Qz3bc.
Import Qz2d5d Qz2225 Qz2d55 Qz221d Qz221e Qz5e4 Qz5f5 Qz5f6 Qz2219 Qz2224 Qz5f7 Qz5f0 Qz221b Qz2223 Qz2d5e Qz7cd Qz248 Qz1db Qz30c Qz19a3 Qz208 Qz2d53 Qz1d5.
Import Qz469 Qz464 Qz197 Qz1dd Qz9b.
Import Qz2d6d Qz2d6b Qz2d60 Qz18b2 Qz186a Qz15cb Qz958 Qz256.

Lemma declaration_preserves_locals {F} ds(s t:state 64 F):
evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
Lemma initialized_store_locals input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->good_locals store_good(set_clock k s0).
Proof.
intros D;change(gl_map store_good(locals s0));rewrite(declaration_preserves_locals _ _ _ D);apply gl_empty.
Qed.

Definition reservation_beneficiary {F}(s:state 64 F)(array:word 64):=exists be key,
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key /\
w2n sponge_frontier<=w2n key /\w2n key+27<=w2n array.

Theorem guarded_allocation_inputs {F}(start pre e a:state 64 F) lower tx ts:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz15.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_widths e tx ->decoded_key_band e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
reservation_beneficiary u array ->allocation_inputs u array /\located_widths u tx /\has_word u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp (be & key & Be & Key & Low & High).
destruct(split_caller_path _ _ _ _ _ _ _ Path (proj1 lr_checks))as(other & Early & Tail).
pose proof(caller_path_deterministic _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(allocation_listed_rows start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)
as(Name & K & n & Nal & Size & Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.

Theorem initialized_warming_anchor input ctxt s0 k pre e a lower tx ts mv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz15.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_keys e tx(fun key=>w2n sponge_frontier<=w2n key) ->decoded_key_band e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->reservation_beneficiary u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
assert(Inputs:forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->allocation_inputs u array).
{ intros u array Ou Hp;exact(proj1(guarded_allocation_inputs start pre e a lower tx ts M B U P Input
At Cut Named H Re Te (proj1 Keys) Band Words Path Time u array Ou Hp (Beneficiary u array Ou Hp))). }
destruct(environment_listed_rows start e a lower mv tx M B U P (initialized_store_locals input ctxt s0 k D)
Re Path Time Ha Limit Te Keys Inputs)as(Rows & Count);exact(conj Count Rows).
Qed.
End Qz2d6e.

Module Qz2d6f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz2d58 Qz2d57 Qz19ba Qz1865 Qz9ab Qz19a3 Qz208 Qz3ce Qzc8f Qz150d Qzd83.
Import Qz2d1a Qz188a Qzff3 Qz257 Qzd6e Qz9af Qzd14 Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz157a Qz1564 Qzd7f Qzd77 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qza14 Qzb1 Qz1a0.

Import Qz2d1b Qz1756.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2d5a Qz2d25 Qz2d24 Qz1e33.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* The fresh-record call strictly consumes clock. *)
Lemma fresh_call_strict_clock {F}(en mid:state 64 F):
evaluate(Qz9ab.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(returned_discard_has_clock _ _ _ _ Fresh)as Positive.
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & val & z & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.

(* guarded_price_layout without the current transaction's return. *)
Theorem guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->has_word en(strlit "tx")decoded ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
caller_path price admission_binding p(transaction_after_fresh false)m ->lower<=clock p ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
exists key ts log buf dir floor,
let regions:=sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
ordinary_mark_layout bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)key /\
ordinary_mark_layout bs pl rows n bo arr ts log buf (sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)p /\
heap_ptr_at en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\storage_root_cells ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_transaction_entry start first (lower+1) bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity) ltac:(intros c ->;exact Low) Inv)as(Im & Tabs).
assert(Seen:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached Qz15.entry_call start Qz9ab.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) Rows)as(Old & Gap).
destruct(fresh_transaction_catalog_with_journal start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm (proj2 Inv ws eq_refl) Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(guarded_fresh_decoded start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia) Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word) Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _ (include_receipt_layout m bs pl rows n bo arr ts log buf _ (decoded_account_layout m bs pl rows n bo arr ts log buf decoded Region) ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G))) Ca)as(Fit & Q & L & C & RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo (eq_trans Old Word) Gap Site Fresh)
as(other & storage & Sender2 & _ & Qsmall & Lsmall & _ & Sl & Rt & Order).
unfold has_word in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj & recip & Dlo & (Obj & _) & _).
unfold has_word in Name,Obj;rewrite Name in Obj;injection Obj as <-.
destruct(fresh_call_block_frame start en m lower M B Site U P Te Fresh)as(top & Htop & Tsm & _ & _ & _ & FreshWords).
pose proof G as(h & _ & _ & H & _ & _ & _ & Th & _ & Gt & _);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah & _ & _ & Ha & _ & _ & _ & AF & _).
unfold heap_ptr_at in Heap,Ha;rewrite Heap in Ha;injection Ha as <-.
destruct Inv as((oh & sk & block & ref & _ & _ & _ & _ & (Ob & _) & _) & _).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Ob|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End Qz2d6f.

Module Qz2d70.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.

Import Qz2d14 Qz2d3d Qz2d5a Qz2d0d.
Import Qz2d5b Qz18b1 Qzc7.
Import Qz2d5d Qz2d5e Qz2d56 Qz221f Qz2d5c.
Import Qz1839 Qz188c Qz183a Qz1830.
Import Qz145a.
Import Qz1890 Qz2d58 Qz2d57 Qz19ba Qz1865 Qz19a3 Qzc8f.
Import Qzd14 Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz157a Qz1564 Qzd7f Qzd77 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qza14 Qzb1 Qz1a0.

Import Qz2d1b Qz1756.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2d5a Qz2d25 Qz2d24 Qz1e33.
Import Qz2d5f Qz2d6f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

(* The guarded environment layout and band without the current transaction's return. *)
Theorem guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_receipt_gap e bs pl rows n bo arr /\block_receipt_rows e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory en a) /\
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path (proj1 environment_path_slots))as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia) Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached Qz15.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct Qz2d04.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia) Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=receipt_region_size bo arr) ->
sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:active_receipt_gap e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout) hh Ph b0 len (Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout) hh old fresh Ph Bl Tr Gr item I b0 len x l (Range _ _ Own) Sg). }
split;[exact(environment_receipt_gap_intro e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(active_gap_block_rows e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo (receipt_region_size bo arr) a (Range _ _ (conj eq_refl eq_refl))
ltac:(unfold contained_word,receipt_region_size;lia) Lo After).
apply PriceWords;lia. }
unfold heap_ptr_at in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:has_word e(strlit "tx")decoded).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path (proj2 environment_path_slots)).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded (w2n hp-w2n decoded) a (or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold contained_word;lia) ltac:(lia) ltac:(lia))(PriceWords a ltac:(lia) ltac:(right;lia) Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold gas_cell;rewrite Keep;[exact Rc| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(environment_allocation_arenas start e lower M B U P (reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Path)) Time)
as(next & ef & esp & Ep & Eo).
unfold heap_ptr_at in H;rewrite(proj1 Ep)in H;injection H as <-.
exact(relocated_decoder_keys en e decoded hp next ef esp _ (process_access_row_keys start en lower decoded M At Te Input Named)
(proj1 Ap) Ep Eo ltac:(lia) Keep).
Qed.

Theorem guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
Qed.
End Qz2d70.

Module Qz2d71.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.
Import Qz1757 Qz185c Qz1756 Qz1db Qz10be Qz34b Qz348 Qz250 Qz7b0 Qz2c1.
Import Qz185d.
Import Qz185e.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).


End Pipeline.
End Qz2d71.

Module Qz2d72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.
Import Qz1757 Qz185c Qz1756 Qz1db Qz10be Qz34b Qz348 Qz250 Qz7b0 Qz2c1.
Import Qz185d.
Import Qz185f Qz185e.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz2d72.

Module Qz2d73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.
Import Qz1757 Qz185c Qz1756 Qz1db Qz10be Qz34b Qz348 Qz250 Qz7b0 Qz2c1.
Import Qz185d.
Import Qz185e.
Import Qz2d72 Qz1862 Qz180e Qz10b0 Qz10b4 Qz185f.
Import Qz1860.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz2d73.

Module Qz2d74.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qzdaa Qz2e3 Qz24e Qz7ce.
Import Qz1757 Qz1865.
Import Qz18cf.
Import Qz19c0.






Section Stages.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation tables:=(ordinary_fresh_tables bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s /\block_receipt_rows s bs bo arr).

Variables guard entry_facts entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(gas_cell s bo 24).










End Stages.
End Qz2d74.

Module Qz2d75.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz70 Qz34e Qzc94 Qzc8e Qzc95 Qzc9c Qz76 Qz1e3.
Import Qzca8 Qz6a7 Qzc07 Qz96.
Theorem decoder_preserves_input_spans {F}(s t:state 64 F)arr n pl hp fp sp rv:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n arr+16*n<=w2n hp ->descriptors_below_payload s arr n pl ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
descriptors_below_payload t arr n pl /\exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(decoder_prior_word s t hp fp sp rv a M Ptr Ord Low Run)as(endp & _ & _ & _ & Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p & l & P & L & R);exists p,l;unfold tx_length_cell in *;
rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(decoder_prior_word s t hp fp sp rv (n2w 0) M Ptr Ord ltac:(change(8<=w2n hp);lia) Run)
as(next & P & O & Fit & _);exists next;auto.
Qed.
End Qz2d75.

Module Qz2d76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz70 Qz34e Qzc94 Qzc8e Qzc95 Qzc9c Qz76 Qz1e3.
Import Qzca8 Qz6a7 Qzc07 Qz96.
Import Qz2d75 Qz19a3 Qza1 Qzeb Qz6f.
Lemma iterator_table_data {F}(s t:state 64 F) arr n pl:memory_globals t=memory_globals s ->
iterator_table s arr n pl ->iterator_table t arr n pl.
Proof.
intros E (Rows & hp & H & (h & fp & sp & Ptr & Ord) & Pl & Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold descriptors_below_payload in *;rewrite Mem;exact Rows|exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End Qz2d76.

Module Qz2d77.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Import Qzce8 Qzce6 Qz3c6 Qzce7 Qz9d Qzc0 Qz197.
Import Qzd14 Qz9ca Qzd35 Qz199e Qz9ab Qz1dd Qzc81 Qz1e3 Qz3d0.
Import Qzff3 Qzcf9 Qzcf0 Qzcfa Qzcfb Qz50f.
Import Qzc8e Qz10d5 Qz10d7 Qz7cd.
Import Qz9b0 Qz248 Qz5d5 Qz5d6 Qz306 Qz33b Qz459 Qza14.
Local Example loop_after_output:
(forallb(cut_entry alloc_output_mark installed_tx_loop before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark installed_tx_loop before_block_output Qz15.entry_call=true /\
before_cut alloc_output_mark installed_tx_loop before_block_output tx_loop=false /\
forallb(excluded_entry installed_tx_loop Qz5d5.writer_family)(functions guestAst)=true /\
excludes_site installed_tx_loop Qz5d5.writer_family allocate_output=true /\
forallb(excluded_entry installed_tx_loop clear_family)(functions guestAst)=true /\excludes_site installed_tx_loop clear_family clear_output=true /\
installed_tx_loop output_init=false /\installed_tx_loop(Seq clear_output output_tail)=false /\installed_tx_loop tx_loop=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem loop_descriptor_arenas input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_loop head ->lower<=clock head ->
exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\
w2n bs+80<=w2n bo /\w2n bo+88<=w2n hp /\heap_ptr_at head hp /\guest_arenas head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(observed_block_allocation _ _ start head lower loop_after_output M B U P At Cut)as(bo & out & Bo & Out & H & Path).
destruct(initialized_state_record_before_output input ctxt s0 k out bo D M Out H)as(bs & Before & Stable).
destruct(block_record_at_observer _ _ start head lower loop_after_output M B U P At Cut)as(bo' & hp & E & Hp & Gap & Limit).
rewrite Bo in E;injection E as <-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(paired_source_arena installed_tx_loop start head tx_loop lower);try eassumption;try reflexivity.
Qed.
End Qz2d77.

Module Qz2d78.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Import Qzce8 Qzce6 Qz3c6 Qzce7 Qz9d Qzc0 Qz197.
Import Qz50f Qzd14 Qz9ca Qzd35 Qz199e Qzcfb Qz9ab Qz1dd Qzc81 Qz1e3 Qz3d0.
Import Qz199f Qz184e Qz19a0 Qzcf9 Qzcf0 Qzcfa Qzd60 Qzcef.
Import Qz19a2 Qz19a3 Qz19a4.
Import Qz19a5.
Theorem transaction_pointer_ordered_bounds input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start payload_pointer_decl t ->system_call_input_frame start lower ->
exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\installed_input_array start arr(w2n count)pl /\has_word t(strlit "pl")pl /\
gas_cell t pl 32=Word arr /\has_word t(strlit "ntx")count /\iterator_table t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ transaction_pointer_from_history (proj1 M) Root)as(s & Visit & Path).
destruct(initialized_history_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) Visit Calls)as(pl & bs & n & Pl & Ntx & Front & Small & Block & Floor & Count & Rows).
destruct(after_history_transaction_spans start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' & N' & C' & R & hp & Ptr & Low & High).
pose proof R as(Room & arr & cnt & A & L & Bound & Order & Size & Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzcac.block_pointer_after_init) after_history s _ t (path_code _ _ (proj1 M) _ _ Visit) eq_refl (route_reaches _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.Qz19a5.transaction_pointer_arenas start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End Qz2d78.

Module Qz2d79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz70 Qz34e Qzc94 Qzc8e Qzc95 Qzc9c Qz76 Qz1e3.
Import Qzca8 Qz6a7 Qzc07 Qz96.
Import Qz2d75 Qz19a3 Qza1 Qzeb Qz6f.
Import Qz2d76.
Theorem iteration_rows_from_process {F}(start s t:state 64 F)arr n pl:
mapped start ->reached Qz15.entry_call start tx_iteration s ->evaluate(tx_iteration,s)=(None,t) ->
iterator_table s arr n pl ->
(forall en z ret,reached tx_iteration s tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return ret),z) ->
iterator_table en arr n pl ->descriptors_below_payload z arr n pl) ->descriptors_below_payload t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(source_work_total statement_steps tx_iteration s)as(k & Work).
destruct(completed_tx_iteration s t k (proj1 Ms) Run Work)as(d & dz & en & z & tx & ret & dc & pc & D & _ & _ & Dom & Code & Begin & Mid & End & Exec & _ & _ & Visit & _).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold descriptors_below_payload;rewrite Same;fold(descriptors_below_payload z arr n pl).
apply (Process en z ret Visit Exec), (iterator_table_data dz en _ _ _ Mid).
destruct(iterator_table_data s d arr n pl Begin Inp)as(Rows & h & Hp & (hp & fp & sp & Ptr & Ord) & Below & Fit).
unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(decoder_preserves_input_spans d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After & next & P & O & Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End Qz2d79.

Module Qz2d7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz70 Qz34e Qzc94 Qzc8e Qzc95 Qzc9c Qz76 Qz1e3.
Import Qz19a3 Qz30c Qz19a5 Qz19a2 Qz2d76 Qza14 Qz19a4 Qz50f Qz45f Qz7ca Qz26 Qzbac.
Import SourceSemantics.
Import Qz2d77 Qz2d78 Qz2d79 Qz257 Qzcac ProtectedGlobal.
Import Qz199f Qz2be Qz96 Qz3c6 Qz45e Qzff3 Qz19a7 Qzd44 Qz1847.
Local Lemma timed_pointer_block input ctxt s0 k init lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->lower<=clock init ->system_call_input_frame start lower ->
exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\digit_workspace_before start pl /\input_nibble_order start pl /\installed_input_array start arr(w2n count)pl /\has_word init(strlit "ptxs")arr /\has_word init(strlit "ntx")count /\iterator_table init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ transaction_pointer_path C Visit)as(s & At & Path).
destruct(transaction_pointer_ordered_bounds input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) At Calls)as(pl & arr & count & bs & Bs & PlFit & Size & Order & Track & Pl & Cell & Num & Table).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia).
pose proof(pointer_after_digit_workspace input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(pointer_nibble_before_payload input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p & mid & [= <-] & E1 & q & last & [= <-] & E2 & _ & <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v |- _=>
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);
pose proof(successful_descriptor_load s _ _ _ _ Addr Cell Read)as -> end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Import Qz2d44.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=
forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len+8<=w2n bs.
End Qz2d7a.

Module Qz2d7b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import extra.
Import Qzc07 Qzbac Qz6a7 Qz8b Qz1d5.
Import asm.
Import lemmas.
Import Qz30c Qz2d46 Qz2d44 Qz19a3 Qzc91 Qz2d47 Qz2d48 Qz45e.

Import Qz2d49.

Theorem process_recipient_input_range {F}(start en:state 64 F) lower (bs tx:word 64):
mapped start ->reached Qz15.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\
forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs) ->
has_word en(strlit "tx")tx ->
exists key,gas_cell en tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs) /\
forall hp,heap_ptr_at en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & _).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
destruct(dispatch_decoder_recipient_span_on_path start u M At
(fun iter Site To=>proj1(Input iter ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Site)))
as(iter & p & len & base & key & To & Site & Args & Hp & Tx & Cell & K & Low & top & fp & sp & Ptr & Ord & Fit).
pose proof(process_call_transaction u en base (proj1(path_mapped _ _ _ _ M At)) Tx Edge)as Local.
unfold has_word in Named,Local;rewrite Named in Local;injection Local as <-.
destruct(Input iter ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Site)as(Bd & Hi).
pose proof(bounded_iteration_pointer iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold gas_cell in *;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold heap_ptr_at in H;rewrite G,(proj1 Ptr)in H;injection H as <-;exact Fit.
Qed.
End Qz2d7b.

Module Qz2d7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import alignment.
Import Qz19ba Qzd6a Qzd39 Qz432 Qz2d49 Qz2d47 Qz19a3 Qz45e.
Import Qz2d4a Qz2d7a Qz2d7b Qz2d44 Qzc07 Qz96.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz15.entry_call start lower.
Hypothesis P:saved_pair_words Qz15.entry_call start lower.
Hypothesis Seed:forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem guarded_environment_recipient_range en (e:state 64 F) tx ts:
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
has_word en(strlit "tx")tx ->heap_ptr_at en ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->
exists key,gas_cell e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd & Ceiling);split;[exact Bd|].
destruct(guarded_iteration start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_ & [_ Catalog] & _).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(process_recipient_input_range start en lower bs tx M At Cut Span Named)as(key & Cell & Range & Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold gas_cell in *;rewrite Keep;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End Qz2d7c.

Module Qz2d7d.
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
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import Qz2c1 Qz222b Qz2208 Qzff3 Qz257 Qz50f Qz45f Qz222d Qz19c3 Qz220f Qz45e Qz26 Qz30c Qz9af Qzd6c Qz2229 Qz1e Qz2ef Qz7ca Qz1d0 Qz10f8 Qz1e3 Qz15 Qz84f Qz1a0 Qz1e2.
Open Scope N_scope.
Import Qzf.
Local Opaque evaluate guest_table guestAst.

Import Qzc94 Qz19bf.
Theorem entry_beneficiary_geometry input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,(returning_environment_word start lower ->system_environment_word start lower ->memory en(be+n2w 32)%w=Word key) /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_transaction_history_path start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Te.
destruct(systems_loop_word input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(route_reaches _ _ _ _ _ Route)as ToInit;pose proof(path_clock_bound _ _ _ _ ToInit)as Ti.
destruct(block_entry_word start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tb.
destruct(environment_locations_cut input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qz257.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed exec_call=true ->reached first_system_site b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(reached_keeps_key _ _ Cl _ _ _ _ (proj1(path_mapped _ _ _ _ M Rbefore)) K (reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "be")outside_block_callers first_system_site=true) R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact BoB. }
assert(ToEnF:reached first_system_site b tx_body en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).

destruct(execute_block_beneficiary_range_cut input ctxt s0 k before lower D U Pv ltac:(lia) Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(reached_entry_word input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(unique_transaction_loop_entry start earlier initial M Init2 Init));subst earlier.
(* the word, from the allocation back to the execute_block call *)
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru (KeepBe _ _ R) Run Cv).
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc)))) bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit) Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk (eq_refl:keeps_key sk_key after_init_name exec_call=true) R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ (eq_refl:keeps_key(strlit "journal")after_init_name exec_call=true) R)in N;exact(Jr log N).
Qed.
End Qz2d7d.

Module Qz2d7e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1577 Qz1564 Qz1567 Qzd80 Qzd8c Qza12 Qz9a8 Qz9a9 Qzd7b Qzd79 Qzd78 Qzc45 Qz848 Qz84d Qza01 Qz12c Qzb Qza0 Qz1bd Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz80b Qz819.
Import Qz158d Qz9cc Qzd0f Qz2c1 Qz84b Qz9a7 Qz849 Qzd8b Qz145a Qzd7a Qzd8a Qzd97 Qz89e Qz3c6 Qz1578 Qz1576 Qzd7f Qzd75 Qza0c Qzc42 Qz9b Qz96.
Import Qzd77.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd7f Qzd78 Qzd79 Qzd7b Qza12 Qzd81 Qz89e Qzc45 Qz84d Qz1a0 Qza0f Qza0c Qz819 Qzd75 Qz987 Qz988 Qzd69 Qzd71 Qzd Qzb Qz1d0 Qzf12 Qz1e Qz12c Qz848 Qz26 Qz2ef Qz1db Qzc4 Qz9b.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd76.
Import Qzd77.
Import Qzd78 Qzc45 Qza12 Qza01 Qzd81 Qz81b Qza11 Qz819 Qz80b Qz9b.
Import alignment.
Import Qz174d Qz19bb Qz1df3 Qz988 Qzd81 Qzd7f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the geometric companion: every grouped table at s avoids the block-key/output gap *)
Definition tables_avoid_gap {F}(s:state 64 F) bs pl rows count bo arr tx log buf:=
forall hp old fresh,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from(environment_gap bs bo)item.

(* seed at the price binding: the layout over regions extends to regions plus the gap *)
Theorem layout_add_gap {F}(s:state 64 F) bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):
ordinary_mark_layout bs pl rows count bo arr tx log buf regions s ->tables_avoid_gap s bs pl rows count bo arr tx log buf ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
ordinary_mark_layout bs pl rows count bo arr tx log buf(fun b n=>regions b n \/environment_gap bs bo b n)s.
Proof.
intros(Active & Ext & Apart) Gap Lo Room.
pose proof Active as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)
by(unfold plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.

(* the reader at an actual admission setter entry: its field table is away from the environment record *)
End Qz2d7e.

Module Qz2d7f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz2d58 Qz2d57 Qz19ba Qz1865 Qz9ab Qz19a3 Qz208 Qz3ce Qzc8f Qz150d Qzd83.
Import Qz2d1a Qz188a Qzff3 Qz257 Qzd6e Qz9af Qzd14 Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz9b Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qzf Qzd.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1577 Qz1564 Qz1567 Qzd80 Qzd8c Qza12 Qz9a8 Qz9a9 Qzd7b Qzd79 Qzd78 Qzc45 Qz848 Qz84d Qza01 Qz12c Qzb Qza0 Qz1bd Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz80b Qz819.
Import Qz158d Qz9cc Qzd0f Qz2c1 Qz84b Qz9a7 Qz849 Qzd8b Qz145a Qzd7a Qzd8a Qzd97 Qz89e Qz3c6 Qz1578 Qz1576 Qzd7f Qzd75 Qza0c Qzc42 Qz9b Qz96.
Import Qzd77.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd7f Qzd78 Qzd79 Qzd7b Qza12 Qzd81 Qz89e Qzc45 Qz84d Qz1a0 Qza0f Qza0c Qz819 Qzd75 Qz987 Qz988 Qzd69 Qzd71 Qzd Qzb Qz1d0 Qzf12 Qz1e Qz12c Qz848 Qz26 Qz2ef Qz1db Qzc4 Qz9b.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd76.
Import Qzd77.
Import Qzd78 Qzc45 Qza12 Qza01 Qzd81 Qz81b Qza11 Qz819 Qz80b Qz9b.
Import alignment.
Import Qz174d Qz1df3 Qz988 Qzd81 Qzd7f.
Import Qz2d5a Qz19c0 Qz2d7e Qz19bb Qz1865 Qz1866.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* the fresh-call step: block rows avoid the gap before state_fresh_tx (block_environment_rows), and
   the new transaction rows are built at or above ts, past bo *)
Theorem fresh_tables_avoid_gap {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock pre ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->block_environment_rows pre bs bo ->
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
tables_avoid_gap m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_ & Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold segment_apart;left;lia.
Qed.

(* guarded_price_layout with the gap added to the seeded region set: the mark layout at the price
   binding is over the receipt regions plus environment_gap, which the admission traversal carries
   to every setter entry, where layout_field_away applies *)
End Qz2d7f.
