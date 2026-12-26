From Candidate Require Import ProofBatch0053 ProofBatch0006 ProofBatch0000 ProofBatch0002 ProofBatch0054 ProofBatch0062 ProofBatch0023 ProofBatch0057 ProofBatch0003 ProofBatch0039 ProofBatch0011 ProofBatch0051 ProofBatch0040 ProofBatch0044 ProofBatch0046 ProofBatch0056 ProofBatch0086 ProofBatch0074 ProofBatch0075 ProofBatch0021 ProofBatch0073 ProofBatch0055 ProofBatch0034 ProofBatch0043 ProofBatch0063 ProofBatch0058 ProofBatch0070 ProofBatch0047 ProofBatch0049 ProofBatch0012 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0035 ProofBatch0004 ProofBatch0013 ProofBatch0037 ProofBatch0024 ProofBatch0001 ProofBatch0033 ProofBatch0045 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0052 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0007 ProofBatch0080 ProofBatch0071 ProofBatch0059 ProofBatch0008 ProofBatch0010 ProofBatch0005 ProofBatch0031 ProofBatch0068 ProofBatch0009 ProofBatch0025 ProofBatch0026 ProofBatch0048 ProofBatch0030 ProofBatch0069 ProofBatch0061 ProofBatch0067 ProofBatch0072 ProofBatch0027 ProofBatch0041 ProofBatch0066 ProofBatch0064 ProofBatch0060 ProofBatch0019 ProofBatch0076 ProofBatch0087 ProofBatch0077 ProofBatch0078 ProofBatch0079 ProofBatch0088 ProofBatch0084 ProofBatch0094 ProofBatch0082 ProofBatch0099 ProofBatch0091 ProofBatch0081 ProofBatch0093 ProofBatch0089 ProofBatch0096 ProofBatch0095 ProofBatch0083 ProofBatch0097 ProofBatch0100 ProofBatch0085 ProofBatch0098 ProofBatch0092 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith List.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE Require Parameters.
From Stdlib.Sorting Require Permutation.

Module Qz2500.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.
Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.
Import Base Classical.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz14f7 Qzd5c Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494.
Import Qz13e7 Qz14e8 Qzd57 Qzdd9 Qz1550.
Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz9fa Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz6b1.

Import Qz19b6.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz1a62 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz98d Qz161.
Import Qz1e5c Qz1a0e.
Import Qzefa Qz1a0c.


Import Qz5 Qz49 Qz4d Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz63 Qz14f Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz684 Qz50.
Import Qz63c Qz681 Qz183 Qz15f.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1424 Qz1a3.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzd6c Qz6b0 Qzd66 Qz889.
Import Qz1edd Qz1915 Qz11fa Qz1eda Qzf0b.
Import Qz1853 Qz1d90 Qz6af Qz9fd Qzc2d Qzd60 Qz9f7 Qz67b Qz5c4 Qz162 Qz4b Qz46.
Import Qz1c93 Qz1c92 Qz3 Qz1 Qz7e Qzd65 Qz17 Qz1d Qz19d Qz2ff Qz66d.
Import Qz1758 Qz1ede Qz1dce Qzdea.
Open Scope N_scope.

(* Runtime tables after a step that keeps the band [bs,hp) and grows the heap by at least 24 bytes, owning in addition the
   24-byte block at the old heap pointer. *)
Theorem runtime_tables_with_key {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp+24<=w2n stop ->w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first(with_authority owns hp).
Proof.
intros RT Pre Ptr Stop Al Lo Hi BG TG Dom Byte Band.
pose proof RT as(h & old & fresh & warm & H & Ah & Hh & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(warm_heap_unique _ h hp H Ptr)as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(lookup_cells_above_block s bs tx msg fence first hp owns old fresh warm RT Pre Ptr Gr a C)as(La & Ha);exact(Band a La Ha). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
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
* split;[|split;[exact Unique|intros b len[O|[-> ->]];[specialize(Bounds b len O);lia|split;[lia|split;[lia|lia]]]]].
pose proof(runtime_group_data_frame s t hp stop _ _ Gr ltac:(lia) Dom Byte
(fun r b len a I Seg Word=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg Word))))))))))as G2.
split;[|exact(proj2 G2)].
intros r I;destruct(proj1 G2 r I)as(R & A);split;[exact R|].
intros b n c k[O|[-> ->]]Seg;[exact(A b n c k O Seg)|].
destruct(proj1 Gr r I)as((Src & _ & Str & Cont) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Cont Src Str c k Seg)as(_ & _ & Ck).
right;exact Ck.
Qed.
End Qz2500.

Module Qz2501.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.
Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.
Import Base Classical.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz14f7 Qzd5c Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494.
Import Qz13e7 Qz14e8 Qzd57 Qzdd9 Qz1550.
Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz9fa Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz6b1.

Import Qz19b6.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz1a62 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz98d Qz161.
Import Qz1e5c Qz1a0e.
Import Qzefa Qz1a0c.


Import Qz5 Qz49 Qz4d Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz63 Qz14f Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz684 Qz50.
Import Qz63c Qz681 Qz183 Qz15f.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1424 Qz1a3.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzd6c Qz6b0 Qzd66 Qz889.
Import Qz1edd Qz1915 Qz11fa Qz1eda Qzf0b.
Import Qz1853 Qz1d90 Qz6af Qz9fd Qzc2d Qzd60 Qz9f7 Qz67b Qz5c4 Qz162 Qz4b Qz46.
Import Qz1c93 Qz1c92 Qz3 Qz1 Qz7e Qzd65 Qz17 Qz1d Qz19d Qz2ff Qz66d.
Import Qz1758 Qz1ede Qz1dce Qzdea.
Import Qz2500.
Open Scope N_scope.

(* runtime_tables_with_key for a block of any size sz>=24 at the old heap pointer. *)
Theorem runtime_tables_with_block {F}(s t:state 64 F)bs tx msg fence first hp stop owns(sz:N):
24<=sz ->
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp+sz<=w2n stop ->w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first(fun b n0=>owns b n0 \/(b=hp /\n0=sz)).
Proof.
intros L24 RT Pre Ptr Stop Al Lo Hi BG TG Dom Byte Band.
pose proof RT as(h & old & fresh & warm & H & Ah & Hh & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(warm_heap_unique _ h hp H Ptr)as E;subst h.
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(lookup_cells_above_block s bs tx msg fence first hp owns old fresh warm RT Pre Ptr Gr a C)as(La & Ha);exact(Band a La Ha). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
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
* split;[|split;[exact Unique|intros b len[O|[-> ->]];[specialize(Bounds b len O);lia|split;[lia|split;[lia|lia]]]]].
pose proof(runtime_group_data_frame s t hp stop _ _ Gr ltac:(lia) Dom Byte
(fun r b len a I Seg Word=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg Word))))))))))as G2.
split;[|exact(proj2 G2)].
intros r I;destruct(proj1 G2 r I)as(R & A);split;[exact R|].
intros b n c k[O|[-> ->]]Seg;[exact(A b n c k O Seg)|].
destruct(proj1 Gr r I)as((Src & _ & Str & Cont) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Cont Src Str c k Seg)as(_ & _ & Ck).
right;exact Ck.
Qed.
End Qz2501.

Module Qz2502.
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
Import Qzd6b Qz21e4 Qz1a68 Qz1a6b Qzdb Qz1bf9 Qz16f4 Qz46 Qz1ccc Qz11fa Qz18bb Qz1915 Qz2501 Qzd6c Qzf0b Qz5 Qz67b Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition hash_reservations {F}(s t:state 64 F)bs tx msg fence first hp:Prop:=
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first(fun b len=>owns b len \/(b=hp /\len=32)).

Lemma hash_resources {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:
let Tables:=fun u:state 64 F=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
Tables s ->Tables t ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp+32<=w2n top<=w2n heap_limit ->
globals t=globals s |+ (strlit "heap_ptr",ValWord top) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
hash_reservations s t bs tx msg fence first hp /\call_records s t tx msg /\replay_extension s t bs tx msg.
Proof.
intros Tables Ts Tt H P A Span Gl D B W.
split.
{ intros owns R.
pose proof(combine_runtime_regions s bs tx msg fence first owns
(message_table_regions bs pl rows n bo arr tx log builder fence first) R Ts)as Both.
pose proof(runtime_tables_with_block s t bs tx msg fence first hp top _ 32 ltac:(lia) Both
(or_intror(message_prefix_region bs pl rows n bo arr tx log builder fence first)) H P A
(proj1 Span)(proj2 Span) ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity) D B W)as Extended.
refine(runtime_table_restriction _ _ _ _ _ _ _ _ _ Extended).
intros b len [I|I];[left;now left|now right]. }
split;[exact(call_records_heap s t bs pl rows n bo arr tx log builder msg fence first hp Ts Tt H D B W)|].
destruct Ts as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H (proj1 Lay))as E;subst h.
assert(K:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a I;apply W.
- exact(lookup_layout_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a I).
- exact(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a I). }
intros Reads;split.
- refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P ltac:(lia) D B Reads _).
intros a I;apply K;destruct I as[C|[C|[C|(r & b & len & R & _ & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;auto.
- intros i I;unfold gas_cell;apply K;right;right;left.
destruct Lay as(_ & _ & _ & _ & _ & _ & M & L & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2502.

Module Qz2503.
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
Import Qz21e4 Qz2464 Qz2461 Qz21e8 Qz21c8 Qz1a68 Qz2465 Qz2468 Qz1a59 Qz1a6b Qz2029 Qzdb Qz16f4 Qz46 Qze5 Qz1b0c Qz1ebf Qzdea Qzd6c Qz5 Qz67b Qz162 Qzde9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Lemma fee_then_install {F}(en c x:state 64 F) child hp top:
frame_record child ->child_fee_frame en c child ->table_heap_frame c x hp top ->
table_heap_frame en x hp top.
Proof.
intros Fr(G & D & B & Fee)[H T Al Span Bs Ts Dom Byte Words].
assert(Low:forall a,w2n a+8<=scratchStart ->memory c a=memory en a).
{ apply(recovery_low en c child Fr);refine(conj G(conj D(conj B _))).
intros a A;apply Fee;intros i I;apply A;cbn in I|-*;tauto. }
constructor.
- unfold heap_ptr_at in H;now rewrite G in H.
- exact T.
- exact Al.
- exact Span.
- now rewrite Bs,G.
- now rewrite Ts,G.
- now rewrite Dom,D.
- now rewrite Byte,B.
- intros a A;rewrite(Words a A);apply Low;change(w2n heap_limit)with scratchStart in Span;lia.
Qed.

Lemma install_resources {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:
table_heap_frame s t hp top ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first /\call_records s t tx msg /\replay_extension s t bs tx msg.
Proof.
intros Frame(h & old & fresh & warm & L).
destruct Frame as[Ptr P Al Span Bs Ts D B W].
pose proof L as(H & _ & Max & O1 & O2 & O3 & O4 & O5 & _ & _ & _ & _ & _ & Group & _).
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
split.
{ intros owns R;exact(reserved_tables_across_fresh_region s t bs tx msg fence first hp top owns owns
(fun _ _ I=>or_introl I) R Ptr P Al Span Bs Ts D B W). }
split.
{ refine(records_from_words s t tx msg hp top Ptr P(proj1 Span)D B _).
intros a I;apply W;exact(record_word_bound s tx msg hp Ptr ltac:(lia) ltac:(lia) a I). }
intros Reads;split.
- refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P (proj1 Span) D B Reads _).
intros a A;apply W;destruct A as[C|[C|[C|(r & b & len & I & _ & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End);lia.
- intros i I;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma install_high {F}(en c x:state 64 F) child top:
child_fee_frame en c child ->globals x=globals c |+ (strlit "heap_ptr",ValWord top) ->
(forall a,scratchStart<=w2n a ->memory x a=memory c a) ->
recovery_safe en x child /\
(forall a,scratchStart<=w2n a ->outside_fee_words child a ->memory x a=memory en a).
Proof.
intros(G & _ & _ & Fee) Gl High.
assert(Keep:forall a,scratchStart<=w2n a ->outside_fee_words child a ->memory x a=memory en a).
{ intros a A I;rewrite(High a A);exact(Fee a I). }
split;[split|exact Keep].
- intros a A I;apply Keep;[exact A|intros i J;apply I;cbn in J|-*;tauto].
- intros k I;rewrite Gl,G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma install_key (en x:state 64 HostMemory.HostMemory) child msg bs tx message key:
frame_record child ->target_location en child msg bs ->gas_cell en child 112=panSem.Word message ->
call_records en x tx msg ->recovery_safe en x child ->gas_cell x message 32=panSem.Word key ->
separated_block_account_key bs key.
Proof.
intros Fr(pm & addr & Ptr & Field & Sep & Loc) Msg (Root & _) (High & _) Cell.
rewrite Msg in Ptr;injection Ptr as <-.
enough(E:gas_cell x message 32=gas_cell en message 32)by(rewrite E,Field in Cell;injection Cell as <-;exact Sep).
destruct Loc as[->|A];[exact Root|].
unfold gas_cell;apply High;[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror A))].
Qed.
End Qz2503.

Module Qz2504.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4e4 Qz2461 Qzdb Qz3 Qz1 Qz9b0 Qz2022 Qze5 Qzdf8 Qzd8a Qz324 Qz17 Qz2ff Qz1a6d Qz7e Qz82e Qz51 Qz5 Qz8c.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Theorem normal_install_prefix {F}(s t:state 64 F) child message ret:
mapped s ->active_child s child ->has_word s(strlit "child")child ->has_word s(strlit "msg")message ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s creation_install_tail c /\has_word c(strlit "n")n /\w2n n<=65536 /\
gas_cell s child 128=panSem.Word n /\has_word c(strlit "msg")message /\active_child c child /\
child_fee_frame s c child /\evaluate(creation_install_tail,c)=(Some(panSem.Return ret),last) /\
memory_globals last=memory_globals t.
Proof.
intros M A Kid Msg Run.
destruct(returned_deposit_message s t child ret Kid Run)as(n & x & u & Length & Message & Size & Nx & Cx & Dx & Same & End & Site & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:child_fee_frame s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0099.Qz2461.Move s child s x M Same Dx (Qzdf8.reached_byte_order _ _ _ _ Site) Ps)as Px.
unfold create_deposit_tail in Tail;cbn [function_body guestFn_create_finish panLang.body] in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & p & ls & rt & val & z & last & Args & Look & _ & Words & At & Fees & ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(arithmetic_read_env (strlit "words_of")eq_refl _ _ _ _ Look (set_locals ls(dec_clock x)) z _ (proj1 Mx) Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D & _ & B & _).
assert(Pa:child_fee_frame s a child)by(exact(ProofBatch0099.Qz2461.Move s child x a Mx Read D B Px)).
assert(Aa:active_child a child)by(unfold active_child;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:has_word a(strlit "n")n)by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest a _ _ (frame_statement_exit q eq_refl) Fees)as(b & Reg & Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest b _ _ (frame_statement_exit q eq_refl) Fees')as(c & Bank & Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0099.Qz2461.fee_fields s child q eq_refl a None b Ma (conj Pa Aa) Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0099.Qz2461.fee_fields s child q eq_refl b None c (mapped_preserved _ _ _ _ Reg Ma) Pb Bank I)as Pc end.
assert(Visit:reached body s creation_install_tail c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:has_word c(strlit "n")n).
{ unfold has_word;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj (proj2 Pc)(conj(proj1 Pc)(conj Install End)))))))).
unfold has_word;rewrite McSlot;exact Msg.
Qed.
End Qz2504.

Module Qz2505.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz29f Qzdb Qz3 Qz14f Qz1 Qz17e Qz46 Qze5 Qz17 Qz1a6d Qz34b Qz19d Qz7e Qz82e Qz50 Qz684 Qz5 Qz162 Qzde9 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.

(* The operand is read after copying the code. A nested message can be
   in scratch, so retain the exact cell at the setter entry. *)
Definition installed_address {F}(s en:state 64 F):=exists msg key,
has_word s(strlit "msg")msg /\has_word en(strlit "addr")key /\
gas_cell en msg 32=Word key.

Theorem install_target {F}(s t:state 64 F)hp n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")n ->w2n n<=65536 ->
evaluate(creation_install_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached creation_install_tail s(function_body guestFn_set_code)en /\
has_word en(strlit "code")hp /\has_word en(strlit "code_len")n /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame s en hp (heap_next hp (n+n2w 8)%w) /\
globals en=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w)) /\
evaluate(function_body guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qz50.state_frame t=Qz50.state_frame fin /\installed_address s en /\
(forall addr,w2n heap_limit<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & AlAt & Al & At & Tail & ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (n+n2w 8)%w val (proj1 M) ltac:(unfold has_word;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity) Al)as(p & Ptr & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Range:w2n hp+w2n n<=w2n heap_limit).
{ specialize(Grow Fit);rewrite frame_slot_offset in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(seq_return_after q _ _ _ _ (frame_statement_exit q eq_refl) Tail)as(u & Copy & Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(seq_return_after q _ _ _ _ (frame_statement_exit q eq_refl) Next)as(v & SetCall & End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(returning_local_call c u None _ _ Copy)as(bd & lc & sc & rv & copied & (vs & A & L & _) & Eval & Frame & Names).
assert(CodeAt:code c=guest_table)by exact(path_code _ _ (proj1 M)_ _ At).
assert(Dst:has_word c(strlit "stored_code")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "n")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as <-|discriminate A].
assert(Fc:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(copied_range st copied hp (w2n n) rv eq_refl ltac:(rewrite n2w_w2n;reflexivity) ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _).
destruct(returning_local_call u v None _ _ SetCall)as(bd & env & sh & value & fin & Ent & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs & A & L & Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u (panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(scalar_load_word u _ _ Read)as(key & ->).
destruct(frame_operand_cell u (strlit "msg") 32 key Read)as(msg & Message & Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as <-.
assert(Fs:FLOOKUP guest_table(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal (@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(memcpy_globals st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/ scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n heap_limit)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp (heap_next hp (n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(return_zero_state _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj Gu (conj Body (conj Last (conj _ _))))))))).
- eapply(table_heap_frame_exit s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+ unfold has_word in Message|-*;rewrite Names in Message;unfold c in Message;cbn [set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+ exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End Qz2505.

Module Qz2506.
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
Import Qz2461 Qz2504 Qz2467 Qz2505 Qzdb Qz3 Qz1 Qz34d Qzdf8 Qzd8a Qz17 Qz2ff Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz162 Qzde9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




(* Retain the reached setter rather than assuming a particular location
   for the nested message. *)
Theorem returned_setter {F}(s en mid:state 64 F) child message hp:
mapped en ->active_child en child ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
returned_deposit s en mid child message ->
exists c x y rv n key,
reached finish_body s (function_body guestFn_set_code)x /\
mapped c /\mapped x /\child_fee_frame en c child /\
gas_cell en child 128=panSem.Word n /\w2n n<=65536 /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")n /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame c x hp (heap_next hp (n+n2w 8)%w) /\
globals x=globals c |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w)) /\
(forall a,scratchStart<=w2n a ->memory x a=memory c a) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
memory_globals mid=memory_globals y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros M A H Cap (_ & d & done & ret & At & Ch & Ms & Pre & Run & End).
assert(Md:mapped d)by(change(mapped(state_frame d));rewrite Pre;exact M).
assert(Ad:active_child d child)by(change(active_child(state_frame d)child);rewrite Pre;exact A).
destruct(normal_install_prefix d done child message ret Md Ad Ch Ms Run)
as(n & c & last & Visit & Narg & Small & Size & Msg & Active & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:child_fee_frame en c child)by(change(child_fee_frame(state_frame d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 C);exact H).
destruct(install_target c last hp n ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Heap & Globals & Body & Close & (m & key & LocalMsg & Addr & Cell) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
refine(conj(reached_trans _ _ _ _ _ _ At Enter)(conj Mc(conj(path_mapped _ _ _ _ Md Enter)
(conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(gas_cell(state_frame d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
rewrite(f_equal (@memory_globals _)End:memory_globals mid=memory_globals done),<-Back,
(f_equal (@memory_globals _)Close:memory_globals last=memory_globals y).
split;[reflexivity|split].
+ rewrite(f_equal (@memaddrs _ _)End:memaddrs mid=memaddrs done),D,
<-(f_equal (@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+ rewrite(f_equal (@be _ _)End:be mid=be done),B,
<-(f_equal (@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.
End Qz2506.

Module Qz2507.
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
Import Qz21e4 Qz2467 Qz2503 Qz1979 Qz1a55 Qz212d Qz2465 Qz1a59 Qz1a6b Qz2506 Qzd62 Qzdb Qz3 Qz1 Qz34d Qz1920 Qz46 Qze5 Qzd8a Qzd57 Qz17 Qz7e Qz51 Qzf0b Qz5 Qz162 Qzde9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Lemma setter_heap (en x:state 64 F) hp top:
mapped en ->G en ->Live en ->table_heap_frame en x hp top ->
globals x=globals en |+ (strlit "heap_ptr",ValWord top) ->
G x /\Live x.
Proof.
intros M Ge Le Heap Gl;split.
- destruct Heap as[H T Al Span Bs Ts D B W].
refine(beacon_read_heap head en x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top
M Ge PL Before ltac:(lia) Output Array Floor H T Al Span Bs Ts _ _ D B (fun a _=>W a)).
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(floored_live_heap en x hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)
Le Heap _ _ _ Before After);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.



End Install.
End Qz2507.

Module Qz2508.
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
Import Qz21e4 Qz2502 Qz2503 Qz1979 Qz1a55 Qz1a59 Qz1a6b Qz2507 Qzd62 Qz16f4 Qzd57 Qz17 Qz50 Qz18bb Qzf0b Qz5 Qzde9.
Import Qz244a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.



Definition setter_effect (s t:state 64 F):Prop:=
G t /\Live t /\setter_protected s t /\preserves_reservations s t bs tx msg fence first /\
call_records s t tx msg /\replay_extension s t bs tx msg.

Lemma setter_effect_frame (s t:state 64 F):
state_frame t=state_frame s ->G s ->Live s ->setter_effect s t.
Proof.
intros E Gs Ls.
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t E Gs)
(conj(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s t E Ls)
(conj(setter_full s t(epilogue_frame s t E))(conj(preserve_reservations_frame s t _ _ _ _ _ E)
(conj(call_records_frame s t _ _ E)(replay_frame s t _ _ _ E)))))).
Qed.

Lemma setter_effect_trans (s x y:state 64 F):
setter_effect s x ->setter_effect x y ->setter_effect s y.
Proof.
intros(_ & _ & H & P & C & R)(Gy & Ly & H' & P' & C' & R').
exact(conj Gy(conj Ly(conj(setter_protected_trans s x y H H')
(conj(preserve_reservations_trans s x y _ _ _ _ _ P P')
(conj(call_records_trans s x y _ _ C C')(replay_trans s x y _ _ _ R R')))))).
Qed.

Lemma setter_effect_alloc (s t:state 64 F) hp top:
mapped s ->G s ->Live s ->table_heap_frame s t hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->setter_effect s t.
Proof.
intros M Gs Ls Heap Keys High.
assert(Gl:globals t=globals s |+(strlit "heap_ptr",ValWord top)).
{ apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N].
- subst k;exact(table_heap_after _ _ _ _ Heap).
- apply Keys;congruence. }
destruct(setter_heap head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t hp top M Gs Ls Heap Gl)as(Gt & Lt).
destruct(install_resources s t bs pl rows n bo arr tx log builder msg fence first hp top Heap
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))))as(P & C & R).
refine(conj Gt(conj Lt(conj _(conj P(conj C R))))).
apply setter_full.
destruct Heap as[H T Al Span _ _ D _ _].
split;[exact High|split].
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- split;[exact D|intros low(p & Ptr & Bound)].
exists top;split;[exact T|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.

Definition setter_progress (s t:state 64 F) hash:Prop:=
setter_effect s t /\hash_reservations s t bs tx msg fence first hash.

Lemma setter_advance (s x y:state 64 F) hash:
setter_progress s x hash ->setter_effect x y ->setter_progress s y hash.
Proof.
intros(E & Hash) Fxy;split;[exact(setter_effect_trans s x y E Fxy)|].
destruct Fxy as(_ & _ & _ & P & _);intros owns R;exact(P _ (Hash owns R)).
Qed.

Lemma setter_hash_progress (s t:state 64 F) hash:
G t ->Live t ->epilogue_protected s t ->hash_reservations s t bs tx msg fence first hash ->
call_records s t tx msg ->replay_extension s t bs tx msg ->setter_progress s t hash.
Proof.
intros Gt Lt H P C R;split;[|exact P].
refine(conj Gt(conj Lt(conj (setter_full s t H)(conj _(conj C R))))).
intros owns T;exact(runtime_table_restriction t bs tx msg fence first _ owns (fun b len I=>or_introl I)(P owns T)).
Qed.
End Effects.
End Qz2508.

Module Qz2509.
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
Import Qz1979 Qz1a55 Qz2508 Qzd62 Qzdb Qz3 Qz18f1 Qz18f2 Qz1 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qz51 Qz1eb5 Qz5 Qz162.
Import Qz244b.
Open Scope N_scope.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Lemma lookups:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.



Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.

Lemma commit_data (x y:state 64 F):
mapped x ->G x ->Live x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros M Gx Lx Data D B.
destruct(proj1(proj1 Gx))as(hp & _ & _ & _ & H & A & Cap & _).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
assert(Mem:memory y=memory x)by exact(f_equal fst Data).
refine(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y hp hp M Gx Lx _ _ _).
- constructor;[exact H|unfold heap_ptr_at;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem].
- intros;now rewrite Gl.
- intros;now rewrite Mem.
Qed.

Theorem commit_rule (s t:state 64 F) key ret:
mapped s ->G s ->Live s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\setter_words x y bs tx msg fence first) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\setter_words s y bs tx msg fence first).
assert(Lift:forall x,mapped x ->Step s x ->setter_words s x bs tx msg fence first ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|intros owns Rt b len O L a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx owns Rt b len O L a C)].
exact(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(commit_data x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\setter_words x y bs tx msg fence first ->P(state_frame y)).
{ intros (Sy & Wy).
pose proof(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(mapped_preserved _ _ _ _ Eval Mx)St (setter_words_trans s x y bs tx msg fence first (proj1(proj2(proj2(proj2 Sx)))) Wx Wy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros owns Rt b len O L a C;now rewrite(f_equal fst E:memory y=memory s)];exact(commit_data s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qz2509.

Module Qz250a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz66d Qz1a5b Qzdb Qz46 Qzefa Qz1642 Qzf0b Qz67b Qz9fd Qz6b0 Qz162 Qze1d.
Open Scope N_scope.
Import alignment.

Lemma hash_word_alignment (k hp:word 64):
w2n k+32<=w2n hp ->(forall a,query_words k 32 a ->contained_word k 32 a) ->aligned 3 k.
Proof.
intros End Q;apply aligned_iff;change(w2n k mod 8=0).
assert(Fit:w2n k+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(query_cell_address k 32 0 Fit ltac:(lia))as Eq.
assert(Lo:w2n k<=(w2n k+0)/8*8).
{ rewrite <-Eq;apply (proj1(Q _ ltac:(exists 0;split;[lia|reflexivity]))). }
lia.
Qed.
Lemma hash_undo_key {F}(s:state 64 F)bs tx msg fence first owns tab hp r (k:word 64):
runtime_tables_owning s bs tx msg fence first owns ->owns k 32 ->
(forall a,query_words k 32 a ->contained_word k 32 a) ->
gas_cell s tx 48=Word tab ->heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
undo_key s tab k.
Proof.
intros (h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _ & Bounds)
Buf Q Slot H E Tr.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 5%nat (Build_record_table 48 32 32 8) Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(gas_cell s tx 48=Word(table_address q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(reusable_address_unique s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(table_bytes r=32)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
pose proof(hash_word_alignment k hp End Q)as Al.
assert(Adr:w2n(k+n2w 32)%w=w2n k+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
exists (k+n2w 32)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 32)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq) k 32 b len Buf Seg).
Qed.
End Qz250a.

Module Qz250b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz66d Qz2502 Qz250a Qz1979 Qz1a55 Qz1a5b Qzd62 Qzdb Qz3 Qz1 Qz1a85 Qzd57 Qz17 Qz1f0b Qz7e Qz1a5a Qz1642 Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz162 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem hash_history {F}(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->Live origin ->G s ->Live s ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1d.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Live t.
Proof.
intros G Live Ms (_ & (_ & _ & _ & _ & _ & _ & Orig & _) & _) (_ & (_ & Fields) & _)
(prior & (rn & L & N & Cap & D & Tg & R & O & E & Cv) & Pf) Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:runtime_tables_owning s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(bound_row_nth _ _ _ 5%nat (Build_record_table 48 32 32 8) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 48 32 32 8) tab ltac:(cbn;auto 10) Slot)as Gap.
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(owner_jset_rows start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot) Rows ltac:(lia))as Step.
assert(Query:forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->resident_read_key hp r key).
{ intros hp r H A Tr.
pose proof(hash_undo_key s bs tx msg fence first owns tab hp r key Rs (or_intror(conj eq_refl eq_refl)) Q Slot H A Tr)as K0.
pose proof(proj2(resident_tx_key_at s tab key hp r (resident_from_undo s tab key K0) H A (proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite <-A;exact(Query hp r H A Tr)))
as((next & (c & Post) & Bound) & _).
exists next;split;[exists c,L;exact Post|exact Bound].
Qed.
End Qz250b.

Module Qz250c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdb Qz171c Qz16f4 Qz46 Qzd57 Qzdd9 Qz260 Qz17 Qz18a1 Qz15f0 Qz11a1 Qzf0b Qz5 Qz67b Qz9fd Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma owner_region_entry {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns off:
List.In off[16;48;64] ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns log journal_bytes ->
owner_hist s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->gas_cell s tx off=Word tab ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
runtime_tables_owning en bs tx msg fence first owns /\heap_ptr_at en top /\gas_cell en tx off=Word tab /\exists r,table_address r=tab /\truncate_row en top r.
Proof.
intros Field M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(reserved_tables_across_journal s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be (fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+ assert(off<=64)by(cbn in Field;intuition lia).
unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ destruct(O hp rn H N off Field)as(r & Sr & Tr & Far & _).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(truncate_row_raise_bound en hp top r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia.
Qed.
End Qz250c.

Module Qz250d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz66d Qz21e4 Qz2502 Qz250a Qz22ee Qz214c Qz1979 Qz250c Qz1a55 Qz1a59 Qz1a6b Qz22ef Qz1a67 Qz1a5b Qzd62 Qzdb Qz3 Qz1bf9 Qz1 Qzd57 Qz17 Qz2ff Qz7e Qz18bb Qzddf Qzf0b Qz5 Qz67b Qz1d Qz6b0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem hash_publication {F}(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->Live origin ->G s ->Live s ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1d.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
G t /\preserves_reservations s t bs tx msg fence first /\call_records s t tx msg.
Proof.
intros G Live Ms (_ & (_ & _ & _ & _ & _ & _ & Orig & _) & _) Gs
(prior & (rn & L & N & _ & D & _ & R & O & _) & _) Hash Q PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:runtime_tables_owning s bs tx msg fence first owns)by exact(Hash base Orig).
assert(Own:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1d.entry_call start s t hp log tab key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(owner_region_entry s en bs tx log msg fence first hp next _ rn tab owns 48 ltac:(cbn;tauto)
M Rs H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
pose proof(hash_undo_key en bs tx msg fence first owns tab next r key Pen (or_intror(conj eq_refl eq_refl)) Q Se Hen A Tr)as Undo.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
pose proof(beacon_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 48 32 32 8) tab key value rv Me Gen ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate) Se Undo Te Ke Ve Ev)as Gfin.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)|].
assert(Post:forall extra,runtime_tables_owning s bs tx msg fence first extra ->runtime_tables_owning fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(combine_runtime_regions s bs tx msg fence first extra base Rt R)as Both.
destruct(owner_region_entry s en bs tx log msg fence first hp next _ rn tab both 48 ltac:(cbn;tauto)
M Both H Aln Span Before After ltac:(right;left;left;right;right;right;left;right;split;reflexivity) O N Slot Ge De Be Jf)as(P & _).
destruct(undo_tables en fin bs tx msg fence first (Build_record_table 48 32 32 8) tab key value rv both
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
Me P ltac:(cbn;auto 10) Undo Se Te Ke Ve Ev)as(Fin & _).
exact(runtime_table_restriction fin bs tx msg fence first both extra (fun b len I=>or_introl I) Fin). }
split.
- intros extra Rt;exact(beacon_runtime_frame_only fin t bs tx msg fence first extra Ft(Post extra Rt)).
- pose proof(runtime_table_restriction en bs tx msg fence first owns base (fun b len I=>or_introl I) Pen)as Re.
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 48 32 32 8) tab rv Re (Post base R)
ltac:(cbn;auto 10) ltac:(intros spec [->| ->];cbn;lia) Se Me Te _).
left;exists key,value;auto.
Qed.
End Qz250d.

Module Qz250e.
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

Import Qz185f.

Example empty_catalog_globals_keys5:
forallb(fun k=>forallb(Qz2f5.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.

(* Copies keeping bal_idx_stor alongside the four catalog globals. *)
Theorem returning_empty_account_heap_frame_keys5 {F}(start s t:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n hp ->
evaluate(empty_sender_call,s)=(None,t) ->
exists top,table_heap_frame s t hp top /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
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

assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals_keys5 as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(empty_sender_call_frame s t hp Ms Ptr Limit Run);lia.
Qed.
End Qz250e.

Module Qz250f.
Import Qz9e3 Qz891.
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
Import Qz1cb5 Qz2f9 Qz2a0 Qz1efc Qz1a55 Qz212d Qz1a6b Qz9b7 Qz3 Qz1 Qz250e Qz437 Qz436 Qzea5 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz195 Qz1aaa Qz2ff Qz60f Qz60 Qz7e Qz50 Qzc2c Qza12 Qz1a3 Qz5 Qzae9 Qz1d Qz1830.
Import Qz2186 Qz191e Qz1a85 Qzd57 Qzd62.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem beacon_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose (Same:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
refine(catalog_optional bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
(function_body guestFn_get_account)s Ms _ en last key v At GE
(account_key_phase_frame true s en tx key E Phase)(account_block_key_frame_k s en bs key E Block)(Ad _ Addr)Get).
intros x y rv AtW Gx Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' & nib & BG & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_block_read x D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(beacon_read_witness input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B L O BA Low Sponge Nib (Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib)) Read ltac:(lia)). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof(proj1(proj1 Tb))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
refine(beacon_read_heap head b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
(path_mapped _ _ _ _ Map Site) Tb PL B L O BA Low H Pt Al Span BG TG _ _ Dom By (fun a _=>Keep a)).
- apply Keys;cbn;tauto.
- intros [];apply Keys;cbn;tauto.
Qed.

Theorem beacon_get_account_live input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t /\Live t.
Proof.
intros D start G Live main Map Sys Path U P Tables (prior & (rn & L & State) & Floor)
PL B A O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
split.
- exact(beacon_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key ret
D Map Sys Path U P Tables PL B ltac:(lia) O BA Low Sponge Order OriginHead Phase Block Addr Run Time).
- destruct(get_account_rows input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L
D (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) U P Run Time ltac:(lia) B A key Phase Block Addr
(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as(next & (count & Result) & Bound).
exists next;split;[exists count,L;exact Result|exact Bound].
Qed.
End Qz250f.

Module Qz2510.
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
Import Qz1cce Qz2014 Qz1a6b Qz170d Qzf0a Qzdb Qz3 Qz1 Qz17c2 Qz436 Qze5 Qz113c Qz1192 Qzf1e Qzdfe Qz19a2 Qz60f Qzef9 Qz7e Qzd6c Qz5 Qz9fd Qz1d Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma linked_message_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b ->
gas_cell s msg 152=panSem.Word(table_address a) /\gas_cell s msg 160=panSem.Word(table_address b) /\
linked_slot s msg 152 /\linked_slot s msg 160.
Proof.
intros((hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & R) & L).
destruct(rollback_warm_members s hp bound child msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
pose proof(proj2(proj1 Bind))as Wa;pose proof(proj2(proj1 BindB))as Wb.
split;[exact Wa|split;[exact Wb|split;intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-]].
- exists a;exact(conj Wa Ta).
- exists b;exact(conj Wb Tb).
Qed.

Theorem getter_replay input ctxt s0 k sys s t key rv lower bs pl rows n bo arr tx log builder msg fence first child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order s msg ->has_word s(strlit "addr")key ->lookup_key s bs tx key ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->replay_extension s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Order Tables Warm Addr Mode Fr Low Gap St Buf Links Body Reads.
destruct(reads_to_joint s child rec bs pl rows n bo arr tx log builder msg fence first Tables Warm Reads Fr Low Gap St Buf Links)
as(Ix & (e & r & a & b & Fe & _ & _ & (_ & _ & _ & (_ & _ & _ & _ & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap)) & LM) & _).
destruct(account_read_post input ctxt s0 k sys s t key rv e sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Floor Order Ix Addr Mode Fe LM Sp Cap Body)as(((_ & Cache & Idx) & _) & Lt).
destruct(linked_message_rows s bs pl rows n bo arr tx log builder msg fence first e a b LM)as(A & B & _).
destruct(linked_message_rows t bs pl rows n bo arr tx log builder msg fence first e a b Lt)as(A' & B' & Post).
split;[exact(conj Cache(conj Idx Post))|intros i [->| ->];congruence].
Qed.
End Qz2510.

Module Qz2511.
Import Qz9e3 Qz891.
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
Import Qz1cb5 Qzd6b Qz222e Qz250f Qz2510 Qz1979 Qz225b Qz1a55 Qz1a68 Qz2508 Qz244a Qzd62 Qzf0a Qz3 Qz1bf9 Qz1 Qz436 Qze5 Qz113c Qz1ebf Qzd57 Qz1192 Qz17 Qzdfe Qz2ff Qz60f Qzef9 Qz7e Qz9ff Qz18bb Qz1a3 Qzf0b Qz5 Qz1d Qz1cb2 Qz1830.
Import Qz244b Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->beacon_reads s bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
separated_block_account_key bs key ->has_word s(strlit "addr")key ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Ls (Cache & Idx & _) PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Addr Fr Rlo Gap St Buf Links Body.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
pose proof(N.le_trans _ _ _ Time End)as Low.
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[L|H];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key (conj RM(conj Cache Idx)) L)|now left]. }
destruct(key_facts_of_lookup s bs tx key Idx Mode)as(Kp & Kb).
destruct(beacon_get_account_live input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96) key ret
D Map Sys Path U P Gs Ls PL Before After Output Array Floor Sponge Nibble OriginHead Kp Kb Addr Body Low)as(Gt & Lt).
assert(SB:w2n sponge_frontier<=w2n bs)by lia.
pose proof(getter_protected input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first key
D At M RM Kp Addr U P Body Low)as Safe.
destruct(account_records_effect input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Body Low SB key Kp Kb Addr RM)as(_ & Records).
pose proof(getter_replay input ctxt s0 k sys s t key ret lower bs pl rows n bo arr tx log builder msg fence first child rec
D Sys Path U P Time SB Order RM (proj1(proj1(proj2 Gs))) Addr Mode Fr Rlo Gap St Buf Links Body)as Replay.
assert(Both:forall owns,runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len,owns b len ->w2n msg+176<=w2n b ->forall a,contained_word b len a ->memory t a=memory s a)).
{ intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt s0 k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR SB key Kp Kb Addr
(witness_tri input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D At U P Body Low SB P88)Body)
as(_ & Post & Frozen).
split;[exact(runtime_table_restriction t bs tx msg fence first O owns (fun b len I=>or_introl I) Post)|].
intros b len Owner L a W;apply Frozen;split.
- destruct Rt as(_ & _ & _ & _ & _ & _ & _ & B & T & Fm & _);unfold contained_word in W;lia.
- exists b,len;exact(conj(or_introl Owner)W). }
exact(conj(conj Gt(conj Lt(conj Safe(conj (fun owns Rt=>proj1(Both owns Rt))(conj Records Replay)))))
(fun owns Rt=>proj2(Both owns Rt))).
Qed.
End Qz2511.

Module Qz2512.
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
Import Qz2176 Qz1979 Qzd62 Qz16f4 Qz1920 Qzd57 Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* First account for writes to the low hashing workspace with the old
   heap frontier, then advance the frontier without changing memory. *)
Lemma hash_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top:
let builder:=BuilderKeyBuffer buf in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=globals s |+ (strlit "heap_ptr",ValWord top) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W (prior & (rn & L & Facts) & Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,heap_ptr_at s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(heap_fold s hp p H P)in High;exact(W a Low High). }
destruct(beacon_interval_rows s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Before After (fun _ _=>eq_refl)(fun _ _=>eq_refl) D B (fun p a P Low High _=>Keep p a P Low High)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Post) & Floor).
- exists next;split;[exists count,L;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(floored_live_heap u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Lu _ _ _ _ Before After).
1:constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|
rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
all:rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2512.

Module Qz2513.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz96 Qze5 Qz1c13 Qz400 Qz17 Qz1e8d Qz19d Qz7e Qz82e Qz50 Qz684 Qz5 Qz1e86 Qz162 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Theorem hash_before_updates {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
globals en=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qz50.state_frame t=Qz50.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Gu:globals u=globals c)by(exact(keccak_call_globals c u _ _ (path_code _ _ (proj1 M)_ _ At) Hash)).
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,Gu;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ rewrite Ge,Gu;exact G.
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.
End Qz2513.

Module Qz2514.
Import Qz46.
Import Qz436 Qz1a4a.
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
Import Qz66d Qz21e4 Qz2512 Qz2513 Qz2502 Qz1979 Qz1a55 Qz212d Qz1a6b Qzd62 Qz3 Qz1 Qz1853 Qz16f4 Qzd57 Qz400 Qz17 Qz2ff Qz7e Qz50 Qzf0b Qz5 Qz67b Qz1e86 Qz4b.
Import Qz244b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.


Theorem hash_entry (s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\G en /\Live en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_words s en bs tx msg fence first /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(beacon_read_heap head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia) Output Array Floor H Top Align ltac:(lia) _ _ _ _ D B _).
5:{ intros a [Lo|[E|(_ & _ & Sfront & _)]] EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- apply W;[lia|now left]. }
all:try intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L;apply Band;lia).
pose proof(hash_live s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next
Before After H Align ltac:(lia) Gl D B Above Ls)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj (setter_words_heap s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Code.
- unfold has_word;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold contained_word.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qz2514.

Module Qz2515.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import extra.
Import Parameters.
Import Qzdb Qz3 Qz1e85 Qz1e87 Qz1 Qz46 Qze5 Qz93e Qz324 Qz17 Qz2ff Qz1e8a Qz60 Qz19d Qz7e Qz82e Qz50 Qz684 Qz1a3 Qz5 Qz1e88 Qz1e86 Qz162 Qzde9 Qz117e Qz8c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Local Definition copy_a:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].


Theorem code_account_globals {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & Gc & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(ProofBatch0088.Qz1e85.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
rewrite Gc,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem setter_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice_high s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(mapped_preserved _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(lia)) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(code_account_globals c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(mapped_preserved _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame Keys Hi Pc) Exec).
Qed.
End UpdatesHigh.
End Qz2515.

Module Qz2516.
Import Qz436 Qz1a4a.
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
Import Qz66d Qz2514 Qz1979 Qz1a55 Qz2508 Qz2515 Qzd62 Qzdb Qz3 Qz1 Qzd57 Qz400 Qz17 Qz2ff Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz67b Qz1e86.
Import Qz244b Qzde9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.




Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(function_body guestFn_set_code).

Local Abbreviation WordsKept:=(fun x y:state 64 F=>setter_words x y bs tx msg fence first).
Theorem setter_rule_with (Q:state 64 F->state 64 F->Prop)
(Lift:forall x y,WordsKept x y ->Q x y)
(Join:forall x y z,Step x y ->Q x y ->Q y z ->Q x z) (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\Q x y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\Q x y) ->
Step s t /\Q s t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Publish Account.
destruct(hash_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(setter_hash_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>Progress s x hp /\Q s x).
assert(Next:forall x y,I x ->Step x y /\Q x y ->I y).
{ intros x y (Px & X) (E & Y).
exact(conj(setter_advance head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(Join s x y(proj1 Px)X Y)). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- apply Lift;intros owns Rt b size O L a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial(Lift s en Preserved))).
- intros x (((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ apply Lift;apply(setter_words_heap x y bs tx msg fence first p (table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Publish x y v tab desc hp Site Mx (proj1 Px) Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Account b x y v hp Which Site Mx (proj1 Px) (Inh key Key) Body Ty)). }
destruct(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)as((Eff & _) & Last);auto.
Qed.



End Rule.
End Qz2516.

Module Qz2517.
Import Qz9e3 Qz891.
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
Import Qz1cb5 Qz2f9 Qz2a0 Qz2346 Qz1979 Qz1a55 Qz212d Qz249e Qz233e Qz1a6b Qz1d6e Qz9b7 Qzd62 Qz3 Qz1 Qz250e Qz437 Qz436 Qz191e Qzd57 Qzea5 Qz186f Qz17 Qz946 Qz195 Qz2ff Qz60f Qz60 Qz7e Qz50 Qzc2c Qza12 Qz2041 Qz1a3 Qz5 Qzae9 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem resident_get_account_live input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t /\Live t.
Proof.
intros D start State Live main Map Sys Path U P Initial Rows PL B After O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(L:w2n log<=w2n tx)by lia.
set(G:=fun z=>State z /\Live z).
assert(Tables:G s)by exact(conj Initial Rows).
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (A & B0);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a b E A).
- exact(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo a b E B0). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
destruct GE as(GE & prior & (rn & layout & Facts) & Bound).
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
split.
2:{ pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo layout
D (Qz1a3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) ltac:(lia) B After key Tx Bs (Ad _ Addr)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Limit).
exists next;split;[exists count,layout;exact Result|exact Limit]. }
refine(resident_catalog_optional bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
(function_body guestFn_get_account)s Ms _ en last key v At GE
Tx Bs (Ad _ Addr)Get).
intros x y rv AtW Gx Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' & nib & BG & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_block_read x D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(beacon_read_witness input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B L O BA Low Sponge Nib (Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib)) Read ltac:(lia)). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Tb & prior & (rn & layout & Facts) & Bound).
pose proof(proj1(proj1 Tb))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
split.
2:{ destruct(rows_heap_step b u hp next bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo layout
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After)
as(endp & (count & Result) & Limit).
exists endp;split;[exists count,layout;exact Result|exact Limit]. }
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
refine(beacon_read_heap head b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
(path_mapped _ _ _ _ Map Site) Tb PL B L O BA Low H Pt Al Span BG TG _ _ Dom By (fun a _=>Keep a)).
- apply Keys;cbn;tauto.
- intros [];apply Keys;cbn;tauto.
Qed.
End Qz2517.

Module Qz2518.
Import Qz9e3 Qz891.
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
Import Qz22b1 Qz2510 Qz1979 Qz1a55 Qz2014 Qz1a68 Qz2517 Qz244c Qz2508 Qz2511 Qz244b Qzd62 Qzf0a Qz3 Qz1 Qz436 Qze5 Qz113c Qz1ebf Qzd57 Qz17 Qzdfe Qz60f Qzef9 Qz7e Qz9ff Qzf0b Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem readable_setter_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->beacon_reads s bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->has_word s(strlit "addr")key ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Ls Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order
[Sep|Held] Addr Fr Rlo Gap St Buf Links Body.
- exact(setter_get_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret
D Map Sys Path U P Time Gs Ls Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Addr Fr Rlo Gap St Buf Links Body).
- pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as Tables.
pose proof(proj1(proj1(proj2 Gs)))as Warm.
destruct(created_key_reads s bs tx msg fence first key Held (proj1(proj2 Reads)))as(Tk & Bk).
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct(resident_get_account_live input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address (w2n packet+96) key ret
D Map Sys Path U P Gs Ls PL Before After Output Array Floor Sponge Nibble OriginHead Tk Bk Addr Body ltac:(lia))as(Gt & Lt).
destruct(reads_to_joint s child rec bs pl rows n bo arr tx log builder msg fence first Tables Warm Reads Fr Rlo Gap St Buf Links)
as(Ix & (e & r & a & b & Fe & _ & _ & (_ & _ & _ & (_ & _ & _ & _ & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap)) & LM) & _).
destruct(resident_setter_post input ctxt s0 k sys s t key ret e sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Path U P Time ltac:(lia) Order Ix Addr Tk Bk (proj2(proj1(proj2 Gs))) Fe LM Sp Cap Body)
as(((_ & Cache & Idx) & _) & (ra & rb & Lt') & Slots & Safe & Pres & Records & Words).
refine(conj(conj Gt(conj Lt(conj Safe(conj Pres(conj Records _)))))Words).
intros _;exact(conj(conj Cache(conj Idx(proj2(proj2(linked_message_rows t bs pl rows n bo arr tx log builder msg fence first e ra rb Lt')))))Slots).
Qed.
End Qz2518.

Module Qz2519.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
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
Import Qz66d Qz1979 Qz1a55 Qz24ff Qz2508 Qz2511 Qz2516 Qzdb Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz67b Qz1d Qz1830.
Import Qz244b.
Import Qz22b1 Qz2518.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_writers input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab desc hash,reached main sys(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->
(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\setter_words x y bs tx msg fence first) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->setter_child x child rec bs tx msg).
{ intros x h ((_ & _ & Safe & _ & _ & Replay) & _);exact(setter_child_frame s x child rec bs tx msg Fr Safe Replay Child). }
refine(setter_rule_with head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor (fun a b=>setter_words a b bs tx msg fence first) (fun _ _ W=>W) _ s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body (N.le_trans _ _ _ Time End) _ _).
- intros a b c (_ & _ & _ & Pres & _);exact(setter_words_trans a b c bs tx msg fence first Pres).
- intros x y v tab desc h Hit Mx Px.
exact(Publish x y v tab desc h (reached_trans _ _ _ _ _ _ Path Hit) Mx Px (Keep x h Px)).
- intros b x y v h Which Hit Mx Px Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(created_key_keep s x bs tx msg fence first key Pass K)]. }
exact(readable_setter_get_account input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End Qz2519.

Module Qz251a.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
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
Import Qz250b Qz250d Qz1979 Qz24fe Qz1a55 Qz24ff Qz2508 Qz244a Qz2519 Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz244b.
Import Qz22b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_commit input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
refine(setter_writers input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ Commit).
intros x y v tab desc hash Site Mx ((Gx & Lx & _) & Hash) _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(hash_publication start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(hash_history start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
Qed.
End Qz251a.

Module Qz251b.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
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
Import Qzdb Qz1979 Qz24fe Qz1a55 Qz24ff Qz2508 Qz244a Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz2509 Qz251a Qz21e4 Qz1a59.
Import Qz244b.
Import Qz22b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached main sys(function_body guestFn_jset)x ->
mapped x ->G x ->Live x ->setter_child x child rec bs tx msg ->
(separated_block_account_key bs key \/created_key x bs tx msg fence first key) ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
G y /\Live y /\preserves_reservations x y bs tx msg fence first /\call_records x y tx msg) ->
(forall x y v,reached main sys(function_body guestFn_destroy_storage)x ->
mapped x ->G x ->Live x ->setter_child x child rec bs tx msg ->
evaluate(function_body guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Journal Destroy.
refine(setter_commit input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me ((Ge & Le & _ & ToEntry & _) & _) Ce Ke Run _.
assert(Keep:forall x,Step en x ->setter_child x child rec bs tx msg).
{ intros x (_ & _ & Safe & _ & _ & Replay);exact(setter_child_frame en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(created_key_keep en x bs tx msg fence first key ToJournal
(created_key_keep s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(Journal x y v tab value Here Mx Gx Lx(Keep x Sx)Ready Slot T K V Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval)as(Safe & Replay & Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
exact(Destroy x y v (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx(Keep x Sx)Eval).
Qed.
End Qz251b.

Module Qz251c.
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
Import asm.
Import Qzd6b Qz1a77 Qzdb Qze58 Qz3 Qz1 Qz16f6 Qz172b Qz17c0 Qz16f2 Qz17b5 Qz171a Qz171c Qz171d Qz1719 Qz177a Qz194c Qz16f4 Qz177e Qz1a85 Qz46 Qze20 Qzd57 Qzdd7 Qz1617 Qz1f04 Qz172d Qz260 Qz183 Qz17 Qzded Qz2ff Qz7e Qzefa Qz1a5a Qz1618 Qz15f0 Qz1f09 Qz11a1 Qzdea Qzd6c Qz1705 Qz5 Qz67b Qz1227 Qz9fd Qzf76 Qz1d Qz6b0 Qz162 Qz9f7 Qz1643 Qze55 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem query_owner_keys {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->read_query hp r key ->
apart_from(fun b n0=>b=log /\n0=journal_bytes)r ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->c<=journal_capacity ->
retained_journal_keys s log c hp r ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
exists stop r',heap_ptr_at t stop /\w2n hp<=w2n stop /\table_address r'=table_address r /\truncate_row t stop r' /\
retained_journal_keys t log c stop r' /\apart_from(fun b n0=>b=log /\n0=journal_bytes)r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split.
{ destruct JK as[High|Res].
- destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret
Tables Member Field R H Al Limit (or_introl(or_intror High)) M T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & _).
exact Post.
- exact(runtime_resident_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit Res M T K V Run). }
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off I Off;unfold gas_cell;apply(separated_row_set_word s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
exists log,journal_bytes;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(apart_as_segments _ r)Away log journal_bytes(conj eq_refl eq_refl)).
- unfold contained_word;rewrite frame_slot_offset by lia;destruct Off as[->| ->];lia. }
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(read_result s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(widen_truncate_row t hp stop r(proj1 Span)Same)|]]]].
split;[exact(retained_keys_transport s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>journal_key_region_grow hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(retained_keys_transport s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame
(fun k Rg=>journal_key_region_relocate t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(apart_relocated t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(apart_relocated t X r hp stop ns ord AX BX Grown).
Qed.
Theorem query_owner_fwd {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first c rv off key value:
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n c<=journal_capacity ->
FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] ->
(forall hp r,heap_ptr_at en hp ->gas_cell en tx off=Word(table_address r) ->truncate_row en hp r ->
read_query hp r key) ->
has_word en(strlit "t")(theWord(gas_cell en tx off)) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->mapped en ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Ioff RQ T0 K V Me Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp c H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(T:has_word en(strlit "t")(table_address r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+journal_bytes<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(owner_in_items en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->
contained_word base bytes a ->memory fin a=memory en a).
{ intros base bytes a B1 B2 B3 Out Cell;apply(separated_row_set_word en fin hp r key value rv a(proj1 Tr)H Lim Me T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->gas_cell fin tx o0=gas_cell en tx o0).
{ intros o0 O;unfold gas_cell;destruct(Bnd tx 72 Otx)as(L1 & L2 & L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(apart_as_segments _ r)ApO tx 72 Otx)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->gas_cell fin(journal_slot log i)o0=gas_cell en(journal_slot log i)o0).
{ intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(FS log journal_bytes);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(apart_as_segments _ r)Ap log journal_bytes(conj eq_refl eq_refl))|].
unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia. }
destruct(query_owner_keys en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields
(match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end)
r hp key value rv(w2n c)Rw ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)
ltac:(cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)
Tr H Al Lim(RQ hp r H Sr Tr)Ap Low LogHp Cap Hist Me T K V Run)
as(Rf & stop & r' & Pst & Grow & Ida & Tf & Kf & ApJ' & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(heap_fold fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp c H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(owner_in_items en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(tx_owner_rows en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(owner_addr_distinct en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+ apply(widen_truncate_row fin hp stop r2 Grow).
apply(truncate_row_segments en fin hp r2 Tr2 Dfin Bfin).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(FS b len x Lb Ln Eb(proj1(apart_as_segments _ r)A12 b len Seg)Cell).
+ split;[exact Ap2|].
refine(retained_keys_transport en fin log(w2n c)(w2n c)hp stop r2 r2(N.le_refl _)eq_refl _
(fun k Rg=>journal_key_region_grow hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
Theorem query_owner_reloc {F}(s t:state 64 F) r hp key value ret:
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
read_query hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row t stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(read_result s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))));
[exact(widen_truncate_row t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));
intros X AX BX;exact(apart_relocated t X r hp stop ns ord AX BX Grown).
Qed.
Theorem query_jset_rows {F}(start s t:state 64 F) off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1d.entry_call start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.In off[16;48;64] ->leaf_table_slot s tx off tab ->P s ->
w2n log+journal_bytes<=w2n tab ->
(forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
read_query hp r key) ->P t /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pfloor).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
assert(W:rollback_live_w s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)
by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(rollback_owner_directory false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c & _ & Nt & Capt & Dt & Tgt).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & _ & _ & _ & H0 & _ & Jl & Jc & _).
pose proof(heap_fold s hp h0 H H0)as ->.

assert(Fit1:w2n rn+1<dimword 64)by(change journal_capacity with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r & Sr & Trw & Apl & _).
assert(Ar:table_address r=tab)by(destruct Slot as(_ & Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query.
destruct(jset_records_with_arguments Qz1d.entry_call start s t hp log rn tab ret M H Lim ltac:(lia) Jl Jc N T Al At Run)
as(_ & _ & _ & _ & _ & _ & Room & _).
set(Q:=fun u:state 64 F=>(runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\owner_hist u tx log) /\
exists stop r',heap_ptr_at u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row u stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx & Ox) & stop & r1 & Px & Ax & Sx & E1 & E2 & E3 & Tx1 & Apx).
split;[split;[exact(rt_same x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(hist_eqs x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(truncate_row_data x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold heap_ptr_at;rewrite Gg;exact Px. }
destruct(jset_hist_actual_gen Q Qz1d.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)
as((Rt & Ot) & stop & r' & Pt & At' & Span & Ea & Eb & Es & Rd0 & ApT).
{ intros en u v OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.

assert(Tre:truncate_row en top0 r).
{ apply(truncate_row_raise_bound en hp top0 r);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(Apl log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Tn':has_word en(strlit "t")(table_address r))by(rewrite Ar;exact Tn).
assert(QueryEn:read_query top0 r key)by(destruct Query as[Hi|Res];[now left|right;exact(widen_resident_read_key hp top0 r key Res(proj1 S0e))]).
assert(SlotEn:gas_cell en tx off=Word(table_address r)).
{ destruct(transaction_journal_index off Ioff)as(i & spec & S & Off & _).
pose proof(owner_cell_kept s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After
(List.nth_error_In _ _ S)OldEn)as Keep.
change(gas_cell en tx(record_offset spec)=gas_cell s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=journal_capacity)by(rewrite w2n_add_small by exact Fit1;lia).
apply(query_owner_fwd en u bs pl rows n bo arr tx log builder msg fence first (rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(heap_fold en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(reusable_address_unique en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(query_owner_reloc en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)
as(stop & r1 & P1 & A1 & S1 & E1 & E2 & E3 & T1 & Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n heap_limit)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
pose proof Rt as(h2 & o2 & f2 & w2 & Lay2).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & Gb2 & Gt2 & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Gb1 & Gt1 & _).
assert(Tr:has_word s(strlit "t")(table_address r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(jset_group_frame Qz1d.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(rt_member_replace3 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span
ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt
Kt
Ea Eb Es Rd ApT)as(_ & Et).
split.
2:{ exact(jset_owned_words Qz1d.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L
Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End Qz251c.

Module Qz251d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f0b Qz1733 Qz1d Qz5 Qz3 Qz7e Qz17 Qz1 Qz50 Qz19d Qz684 Qz8c Qze5 Qz1628 Qz1629 Qz183 Qz162 Qz4b Qzd6c Qz16f4 Qzdb Qzd57 Qzefa Qzc30 Qz889 Qz9f7 Qz9fd Qz66d Qz679 Qze1d Qz66e Qz186 Qz6b0 Qz31f Qz1642.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma older_row_query {F}(s:state 64 F)hp r key:
truncate_row s hp r ->w2n key+table_bytes r+7<=w2n(table_address r) ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r).
Proof.
intros ((Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & _) & _) Bound.
pose proof Lay as((Low & NR & _) & KL & _).
split;[apply query_below_header;lia|split;[lia|]].
eapply query_before_arrays;[exact Lay|apply query_below_header;lia|lia].
Qed.
End Qz251d.

Module Qz251e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz21e4 Qz22ee Qz214c Qz1979 Qz250c Qz1a55 Qz251c Qz1a78 Qz1a77 Qz1a59 Qz1a6b Qz22ef Qzd62 Qzdb Qz3 Qz1bf9 Qz1 Qz1a85 Qz1ebf Qzd57 Qz17 Qz2ff Qz7e Qzefa Qz18bb Qzddf Qz1642 Qzf0b Qz5 Qz9fd Qz251d Qz1d Qz6b0 Qz162 Qz1175 Qze1d.
Import Qz22b1 Qz889.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma account_query {F}(s:state 64 F)bs tx msg fence first owns tab hp r key:
runtime_tables_owning s bs tx msg fence first owns ->
transaction_fields_after_record s tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->
gas_cell s tx 16=Word tab ->heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
read_query hp r key.
Proof.
intros (h & old & fresh & warm & Ptr & _ & _ & Gap & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Fields Sep Slot H E Tr.
destruct(bound_row_nth _ _ _ 1%nat (Build_record_table 16 20 24 32) Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(gas_cell s tx 16=Word(table_address q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(reusable_address_unique s hp h);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(table_bytes r=20)in Width.
destruct Sep as[[Early|High]|Held].
3:{ right;refine(created_key_row s bs tx msg fence first key (Build_record_table 16 20 24 32) hp r
Held ltac:(cbn;auto 10) eq_refl _ H (proj1 Tr)).
rewrite E;exact Slot. }
- right;apply(older_row_query s hp r key Tr).
pose proof(Fields (Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10) Slot);rewrite E,Width;lia.
- left;now rewrite Width.
Qed.

Theorem account_publication {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->G s ->Live s ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1d.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
G t /\Live t /\preserves_reservations s t bs tx msg fence first /\call_records s t tx msg.
Proof.
intros G Live Ms Gs
(prior & (rn & L & N & C & D & Tg & R & O & E & Cv) & Pf) Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0 & _ & fresh0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(bound_row_nth _ _ _ 1%nat (Build_record_table 16 20 24 32) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 16 20 24 32) tab ltac:(cbn;auto 10) Slot)as Gap.
destruct(query_jset_rows start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot) Rows ltac:(lia)
(fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))
as((last & (c & PostLive) & Bound) & _).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1d.entry_call start s t hp log tab key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(owner_region_entry s en bs tx log msg fence first hp next _ rn tab base 16 ltac:(cbn;tauto)
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
assert(Entries:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(combine_runtime_regions s bs tx msg fence first extra base Rt R)as Both.
pose proof(proj1(owner_region_entry s en bs tx log msg fence first hp next _ rn tab both 16 ltac:(cbn;tauto)
M Both H Aln Span Before After ltac:(right;left;left;right;right;right;left;right;split;reflexivity) O N Slot Ge De Be Jf))as Entry.
exact(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I) Entry). }
assert(Key:separated_block_account_key bs key \/created_key en bs tx msg fence first key).
{ destruct Sep as[Early|Held];[now left|right].
refine(created_key_keep s en bs tx msg fence first key _ Held).
exact Entries. }
assert(Undo:query_tx_key en tab key).
{ exists next,r;exact(conj Hen(conj A(conj Tr(account_query en bs tx msg fence first base tab next r key Pen
(proj2(proj1(proj2 Gen))) Key Se Hen A Tr)))). }
pose proof(beacon_query_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 16 20 24 32) tab key value rv Me Gen ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate) Se Undo Te Ke Ve Ev)as Gfin.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)|].
split;[exists last;split;[exists c,L;exact PostLive|exact Bound]|].
assert(Post:forall extra,runtime_tables_owning s bs tx msg fence first extra ->runtime_tables_owning fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(combine_runtime_regions s bs tx msg fence first extra base Rt R))as P.
destruct(query_tx_tables en fin bs tx msg fence first (Build_record_table 16 20 24 32) tab key value rv both
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
Me P ltac:(cbn;auto 10) Undo Se Te Ke Ve Ev)as(Fin & _).
exact(runtime_table_restriction fin bs tx msg fence first both extra (fun b len I=>or_introl I) Fin). }
split.
- intros extra Rt;exact(beacon_runtime_frame_only fin t bs tx msg fence first extra Ft(Post extra Rt)).
- pose proof Pen as Re.
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 16 20 24 32) tab rv Re (Post base R)
ltac:(cbn;auto 10) ltac:(intros spec [->| ->];cbn;lia) Se Me Te _).
left;exists key,value;auto.
Qed.
End Qz251e.

Module Qz251f.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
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
Import Qzdb Qz1979 Qz24fe Qz1a55 Qz24ff Qz2508 Qz244a Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz2509 Qz251a Qz21e4 Qz1a59.
Import Qz251b Qz251e.
Import Qz244b.
Import Qz22b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_clear input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached main sys(function_body guestFn_destroy_storage)x ->
mapped x ->G x ->Live x ->setter_child x child rec bs tx msg ->
evaluate(function_body guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y /\setter_words x y bs tx msg fence first) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(setter_account input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ Destroy).
intros x y v tab value Site _ Gx Lx _ Ready Slot T K V Eval.
exact(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Site)Eval).
Qed.
End Qz251f.

Module Qz2520.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e66 Qzd59 Qz3 Qz2f5 Qz46b Qz99a Qzced Qz99b Qz9e5 Qz19d Qz1db0 Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1e65.
Theorem clear_storage_key input ctxt s0 k en p u bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_destroy_storage) en ->reached (function_body guestFn_destroy_storage) en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n log.
Proof.
intros D start Root Local Bs Ts Journal Pos;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(j & Lo & Hi & J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct journal_globals_fixed as((JStable & JK) & _).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs JStable Full)),J in Journal;injection Journal as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End Qz2520.

Module Qz2521.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz993 Qz464 Qzdb Qz3 Qz17a7 Qz1 Qz992 Qz2f4 Qz117a Qz45f Qz17 Qzdfe Qz942 Qz944 Qz2ff Qz945 Qz19d Qz31f Qzeaf Qz7e Qz1eab Qz51 Qz5 Qz9ec Qz1eb3 Qz6b7 Qz1a2 Qz18f4.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||key_call f.
Local Definition storage_mark(p:prog 64):bool:=
match p with Call(Some(None,None))f
[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&
bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
| _=>false end.

Local Lemma mark_shape p:storage_mark p=true ->p=mark_read_call 24 "k".
Proof.
intro Mark;unfold storage_mark in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
repeat rewrite andb_true_iff in Mark.
destruct Mark as[[[[F G]O]K]V];apply bool_decide_spec in F,G,O,K,V;subst;reflexivity.
Qed.
Local Definition prefix_leaf (p:prog 64):=storage_mark p||arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Lemma quiet_statement {F}(s t:state 64 F) f args r:
code s=guest_table ->evm_quiet_fn f=true ->
evaluate(Call(Some(None,None))f args,s)=(r,t) ->launch_flow r ->r=None.
Proof.
intros C Q E Flow.
destruct r as[[| | | |ret|tag payload|event]|];try contradiction;try reflexivity.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ args)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[v|]u];[destruct v|];try discriminate E.
destruct(negb _);discriminate E.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(evm_free_sound (Call(Some(None,None))f args,s)C ltac:(change(evm_quiet_fn f && true=true);now rewrite Q) _ _ E payload eq_refl).
Qed.

Theorem clear_rule {F}(en out:state 64 F)bs tx result(P:state 64 F->Prop):
mapped en ->storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y v,reached clear_storage en storage_key x ->mapped x ->P x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(storage_key,x)=(Some(panSem.Return v),y) ->P y) ->
(forall x y,mapped x ->P x ->has_word x(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",x)=(None,y) ->P y) ->
(forall x y v tab k,reached clear_storage en (function_body guestFn_jdel)x ->mapped x ->P x ->
gas_cell en tx 32=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")k ->
evaluate(function_body guestFn_jdel,x)=(Some(panSem.Return v),y) ->P y) ->
evaluate(clear_storage,en)=(Some(panSem.Return result),out) ->P en ->P out.
Proof.
intros Map Order Key Ts Same MakeKey MarkRow Delete Body Seed.
destruct(returning_storage_clear_cut en out result(proj1 Map)Body)
as[Early|(caller & x & last & value & At & Seen & Entry & Eval & Exit)].
{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _);exact(Same en out Early D B Seed). }
destruct(clear_storage_delete_operands en x tx(proj1 Map)Seen Ts)as(tab & k & _ & Field & Table & Operand).
refine(Same last out(f_equal(@memory_globals F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Delete x last value tab k Seen(path_mapped _ _ _ _ Map Seen)
(Same caller x(f_equal(@memory_globals F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)_)Field Table Operand Eval)).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site storage_clear_delete_call=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en storage_clear_delete_call caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
unfold prefix_leaf in Good;apply orb_true_iff in Good as[Eq|Good].
{ apply mark_shape in Eq;subst p.
assert(N:r=None)by(exact(quiet_statement s t (strlit "htab_set") _ r (path_code _ _ (proj1 Map) _ _ Visit)
(proj1(proj2(proj2 clear_prefix_decls))) Run Flow)).
subst r;refine(MarkRow s t (path_mapped _ _ _ _ Map Visit) Live _ Run).
exact(clear_storage_mark_uses_key_buffer en s _ [record_table_load(strlit "ts")24;Var Local(strlit "k");panLang.Const(n2w 1)]
_ (proj1 Map) Key Fit Visit ltac:(split;reflexivity)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[Read|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
exact(MakeKey z t ret Entered(path_mapped _ _ _ _ Map Entered)(Same s z eq_refl eq_refl eq_refl Live)Installed Run).
Qed.
End Qz2521.

Module Qz2522.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz244b Qzdb Qzefa Qzd6c Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889.
Open Scope N_scope.

Lemma setter_words_tx {F}(s t:state 64 F)bs tx msg fence first hp spec r:
heap_ptr_at s hp ->List.In spec tx_rows ->
gas_cell s tx (record_offset spec)=Word(table_address r) ->reusable_instance_ready s hp r ->
(forall (b:word 64) len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n msg+176<=w2n b ->
(forall c k,instance_segments r c k ->segment_apart b len c k) ->
forall a,contained_word b len a ->memory t a=memory s a) ->
setter_words s t bs tx msg fence first.
Proof.
intros H Tin Slot Ready Keep owns
(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds)
b len Own Low.
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd & Clear).
assert(item=r)by(apply(reusable_address_unique s hp hp item r Rd Ready);congruence).
subst item;destruct(Bounds b len Own)as(Lo & Sz & Roof).
exact(Keep b len Lo Sz Roof Low (fun c k=>Clear b len c k Own)).
Qed.
End Qz2522.

Module Qz2523.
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
Import Qzd6b Qz1efd Qz2293 Qz1979 Qz1a55 Qz1a68 Qz1a59 Qz2508 Qz244a Qz1f0f Qzd62 Qzdb Qz3 Qz17e Qz46 Qzd57 Qz11fa Qz17 Qzdfe Qz5 Qz67b Qz9ec Qz6b7 Qz162.
Import Qz244b Qz2522.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem clear_buffer {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\
gas_cell t tx 32=gas_cell s tx 32 /\setter_words s t bs tx msg fence first.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) PL After Bo Arr Floor (Lo & Hi) Gap Key Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(storage_key_range s t (block_key_address bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(builder:=BuilderKeyBuffer buf).
pose proof(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M Gs PL Lo Gap ltac:(lia) Bo Arr Floor Gl D B W)as Gt.
destruct(key_buffer_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Lo Gap After Gl D B W
(ex_intro _ prior(conj(ex_intro _ rn Facts)Pf)))as(next & (count & Post) & Bound).
assert(T:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r & b & len & I & S & C)]]];apply W;unfold contained_word in C;try lia.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold segment_apart in Away;lia. }
split;[|split].
2: { unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia. }
2: { intros owns Rt b len O Lb a C;apply W;unfold contained_word in C;lia. }
refine(conj Gt(conj _(conj _(conj _(conj _ _))))).
- exists next;split;[exists count,L;exact Post|exact Bound].
- apply setter_full;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
- exact(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
T Al (conj(N.le_refl _)Lim) ltac:(now rewrite Gl) ltac:(now rewrite Gl) D B Keep).
- exact(key_buffer_records s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
- intros Reads;split.
+ refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay T(N.le_refl _)D B Reads _).
intros a C;apply Keep;destruct C as[C|[C|[C|(r & b & len & I & _ & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;auto.
+ intros i I;unfold gas_cell;apply W;destruct I as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2523.

Module Qz2524.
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
Import Qzdb Qz1979 Qz24fe Qz1a55 Qz24ff Qz2508 Qz244a Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz2509 Qz251a Qz21e4 Qz1a59.
Import Qz251b Qz251e.
Import Qz2520 Qz2521 Qz251f Qz9ec Qz6b7 Qz51 Qz2ff.
Import Qz2523 Qz993.
Import Qz244b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation clear := (function_body guestFn_destroy_storage).

Theorem clear_effects input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Write:=fun x y=>Step x y /\gas_cell y tx 32=gas_cell x tx 32 /\setter_words x y bs tx msg fence first in
mapped s ->reached Qz1d.entry_call start clear s ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->storage_key_order bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
(forall x y,mapped x ->G x ->Live x ->has_word x(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",x)=(None,y) ->Write x y) ->
(forall x y v tab key,reached Qz1d.entry_call start(function_body guestFn_jdel)x ->
mapped x ->G x ->Live x ->gas_cell x tx 32=Word tab ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->
evaluate(function_body guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live Step Write M Site Gs Ls PL Before After Output Array Floor Order Body Mark Delete.
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(clear_storage_key input ctxt s0 k s clear s bs tx log D Site (reached_root _ _) Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(setter_words_trans s x y bs tx msg fence first (proj1(proj2(proj2(proj2 A)))) Wx Wy))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros owns Rt b len O L a C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(clear_buffer head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After Output Array Floor Order Gap K Run))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx (eq_trans Eq Sl) T K Run))).
- exact(Lift s M(conj(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl (fun _ _ _ _ _ _ _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End Qz2524.

Module Qz2525.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz6b0 Qz162 Qz183 Qz67b Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz67b.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz9ec.
Import Qz9fd Qzd66.
Import Qze1d Qzd6b.

Import Qz1155.
Import Qze58 Qzefa Qze55.
Import Qz6b5.
Import Qzc30.
Import Qz115a.
Import Qz11fa Qz67b.
Import Qz17c2.
Import Qz1a68 Qzdea Qzd6c Qz1444 Qz1642.
Definition clear_peer {F}(s:state 64 F)tx (old warm:list table_instance) r:=
List.In r old \/List.In r warm \/exists i,List.In i [8;40] /\gas_cell s tx i=Word(table_address r).
Definition clear_read_cell {F}(s:state 64 F)bs tx msg old fresh warm a:=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/
exists r b len,List.In r((old++fresh)++warm) /\clear_peer s tx old warm r /\instance_segments r b len /\contained_word b len a.

Lemma clear_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
(blk=false ->List.In(record_offset spec)[8;40]) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+ left;rewrite ListEq;apply in_elt.
+ right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem clear_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(clear_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto) ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(clear_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false (Build_record_table 8 20 24 32) a G (or_introl eq_refl) ltac:(intros;cbn;tauto) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(clear_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate) ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.


Lemma clear_message_slot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->List.In off [152;160] ->linked_slot s msg off ->
(forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->linked_slot t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & W & Gr & _).
apply(linked_slot_keep s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows /\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd account_index_table message_access_rows)|exists(List.hd account_index_table(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec & In & E).
destruct(row_binding_member s msg _ _ spec W In)as(pre & q & post & Eq & (_ & Sq) & _).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.

Theorem clear_reads_keep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->beacon_reads s bs tx msg ->
(forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->beacon_reads t bs tx msg.
Proof.
intros Lay P Grow D B (Cache & Idx & Aa & Ak) K.
destruct(clear_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C & I).
split;[exact C|split;[exact I|split]].
- exact(clear_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B (or_introl eq_refl) Aa K).
- exact(clear_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B (or_intror(or_introl eq_refl)) Ak K).
Qed.
Lemma clear_field_apart {F}(s:state 64 F)tx fs spec dst i:
List.Forall2(represents_block_row s tx)tx_rows fs ->List.NoDup(map table_address fs) ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;40] ->
gas_cell s tx(record_offset spec)=Word dst ->List.In i [8;40] ->gas_cell s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows /\ record_offset peer=i).
{ destruct Off as[<-|[<-|[]]];
first [exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer & InP & Eq).
destruct(List.In_nth_error _ _ Member)as(j & J);destruct(List.In_nth_error _ _ InP)as(k & K).
destruct(bound_row_nth _ _ _ j spec Bind J)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ k peer Bind K)as(v & V & (_ & Sv) & _).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as <-;apply Mut;now rewrite Eq.
Qed.
Definition clear_segments {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=
message_table_regions bs pl rows n bo arr tx log builder fence first b len \/
exists q,List.In q((old++fresh)++warm) /\clear_peer s tx old warm q /\instance_segments q b len.

Lemma clear_target_separation {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm tab:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
gas_cell s tx 24=Word tab ->
exists r,table_address r=tab /\reusable_instance_ready s hp r /\
apart_from(clear_segments s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Slot.
set(spec:=Build_record_table 24 52 56 32).
assert(Tin:List.In spec tx_rows)by(right;right;left;reflexivity).
assert(Mut:~List.In(record_offset spec)[8;40])by(cbn;intuition discriminate).
change(gas_cell s tx(record_offset spec)=Word tab)in Slot.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & ND & _).
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q & J & Peer & Seg)] Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->table_address item<>table_address q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2 (map table_address (old++pre))(map table_address(post++warm))(table_address item) ND).
rewrite <-map_app,E;apply in_map;rewrite <-app_assoc;exact In. }
destruct Peer as[O|[W|(i & Off & Same)]].
+ apply Ne;apply in_or_app;now left.
+ apply Ne;repeat (apply in_or_app;right);exact W.
+ intros SameAddr;apply(clear_field_apart s tx fresh spec(table_address item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
Qed.

Lemma clear_region {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
clear_read_cell s bs tx msg old fresh warm a ->
exists b len,clear_segments s bs pl rows n bo arr tx log builder fence first old fresh warm b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a.
Proof.
intros Lay D;pose proof Lay as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
destruct D as[B|[T|[M|(q & b & len & J & Peer & Seg & C)]]].
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L & K & U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold contained_word in *;lia.
- pose proof(proj1(proj1 Gr q J))as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End Qz2525.

Module Qz2526.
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
Import Qzd6b Qz1efd Qz2293 Qz1979 Qz1a55 Qz1a68 Qz1a59 Qz2508 Qz244a Qz1f0f Qzd62 Qzdb Qz3 Qz17e Qz46 Qzd57 Qz11fa Qz17 Qzdfe Qz5 Qz67b Qz9ec Qz6b7 Qz162.
Import Qz2525 Qz1f21 Qz2486 Qz2295 Qz1 Qz7e Qz2ff Qz1e5b Qz993 Qz1a6b Qz1a85 Qz50 Qz6b0 Qze51 Qz1227 Qz9fd Qzf76 Qzd66 Qz889.
Import Qz244b Qz2522.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\
gas_cell t tx 32=gas_cell s tx 32 /\setter_words s t bs tx msg fence first.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) After Order K Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & Ts & _ & Tx & _).
set(builder:=BuilderKeyBuffer buf).
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L)
by(exists prior;split;[exists rn;exact Facts|exact Pf]).
destruct(storage_mark_preserves head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L
M After Order Gs Rows K Run)as(Gt & next & (count & Post) & Bound).
pose proof(storage_mark_reservations head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L
M After Order Gs Rows K Run)as Res.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx (table_address item) key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(clear_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay (proj2 Slot))
as(r & Addr & Ready & Apart).
rewrite <-Addr in T.
pose proof(reusable_ready_frame s en hp r Entry Ready)as Re.
destruct(setter_layout_globals en fin hp ret Me Hen Al Lim Body)as(Keys & top & P & _ & Grow).
assert(Ptr:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:forall a,clear_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a).
{ intros a A.
destruct(clear_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & Rg & Low & Sz & End & C).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(separated_row_set_word en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(apart_as_segments _ r)Apart b len Rg)C)))). }
pose proof(w2n_lt hp)as Dim.
split;[|split].
2: { unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
2: { refine(setter_words_tx s t bs tx msg fence first hp spec r H Member _ Ready _).
- rewrite Addr;exact(proj2 Slot).
- intros b len Lo Sz Roof Lb Clear a C.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(separated_row_set_word en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists b,len;split;[exact Lo|split;[exact Sz|split;[exact Roof|split;[|exact C]]]].
apply(proj1(apart_as_segments (fun b' len'=>b'=b /\len'=len) r));[|auto].
intros b' len' c k [-> ->];exact(Clear c k). }
refine(conj Gt(conj _(conj _(conj Res(conj _ _))))).
- exists next;split;[exists count,L;exact Post|exact Bound].
- apply setter_full;refine(epilogue_trans s en t (epilogue_frame s en Entry)(epilogue_trans en fin t _ (epilogue_frame fin t Exit))).
split;[exact(reusable_set_high en fin hp r key(n2w 1)ret Re Hen Lim Me T Key V Body)|].
split;[intros k I;apply Keys;cbn[setter_layout_keys map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Body))|].
intros low(h & Ph & Rg);unfold heap_ptr_at in Hen;rewrite Hen in Ph;injection Ph as <-.
exists top;split;[exact P|lia].
- split;[unfold gas_cell;apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia|].
intro Links;exact(proj2(proj2(storage_read_records s t bs pl rows n bo arr tx log builder msg fence first key R
(proj2(proj1(proj2 Gs))) Links (proj2 Order) M K Run))).
- intros Reads;split.
+ exact(clear_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Ptr(proj1 Grow)D B Reads Keep).
+ intros i I;unfold gas_cell;apply Keep;right;right;left;unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2526.

Module Qz2527.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1f07 Qz1f08 Qz16f1 Qz16f2 Qz1733 Qz17c0 Qzd6c Qz1a98 Qz1612 Qz1614 Qz7e Qz19d Qz3 Qz5 Qze1d Qze55 Qz9f7 Qz67b Qz9fd Qz1643 Qz17 Qzdb Qz1 Qz797 Qz31f Qz100d Qz162 Qzd57 Qz260 Qz162f Qz1633 Qz16f4 Qz1640.
Import Qz16e4 Qz15f7 Qz2ff Qz46.
Import Qz1c8 Qzdd9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma placed_jdel_updates {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")(table_address r) ->truncate_row s hp r ->
w2n log+journal_bytes<=w2n(table_address r) ->ordered_journal_updates(function_body guestFn_jdel)s log.
Proof.
intros M R H J Cap Before After T Tr Floor;split;intros en At.
- pose proof(proj1(journal_update_origin true false s en(proj1 M)At))as Impossible;discriminate Impossible.
- destruct(journal_update_origin true true s en(proj1 M)At)as(_ & site & y & args & ls & rt & L & Call & Enter & ->).
destruct(jdel_prefix s y bs pl rows n bo arr tx log builder msg fence first (table_address r) hp site args M R H Before After J Cap T L Call)as(_ & Ty & Frame & My).
destruct(targ (Qz1f07.journal_body true)s site y (update_name true) args (proj2 journal_targs) L Call)as(rest & ->).
pose proof(hfam_t_value y (update_name true)(strlit "t")rest _ ls rt ltac:(cbn;tauto)(proj1 My)Enter)as Tc.
exists hp,r;split;[|split;[unfold has_word in *;rewrite Tc;exact Ty|exact Floor]].
apply(truncate_row_data y (set_locals ls(dec_clock y)) hp r eq_refl eq_refl eq_refl).
apply(truncate_row_segments s y hp r Tr (reached_domain _ _ _ _ (lreach_reached _ _ _ _ L))
(Qz797.reached_byte_order _ _ _ _ (lreach_reached _ _ _ _ L))).
intros b len a Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
pose proof(journal_before_linked_row s hp log r Tr Floor _ _ b len(conj eq_refl eq_refl)Seg)as Gap.
unfold segment_apart in Gap;unfold contained_word in W;apply Frame;lia.
Qed.

Lemma directory_delete_facts {F}(s:state 64 F)addr bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "t")address ->has_word s(strlit "key")addr ->
rollback_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
jdel_facts3 tx log kbuf address s.
Proof.
intros M Before After High T K(_ & _ & _ & _ & _ & (h & old & past & _ & _ & Id & D0 & _) & _ & Tables & _).
exists addr;split;[exact T|split;[exact K|]].
intros hp r prior D;pose proof D as(_ & Slot & _ & _ & H & _ & J & Cap & (Tr & Floor & _) & _).
pose proof(proj2(proj1(proj2 D0)))as OldWord;rewrite(proj2 Slot)in OldWord;injection OldWord as E.
assert(Ar:table_address r=address)by congruence.
split;[now rewrite Ar|].
eapply(placed_jdel_updates s bs pl rows n bo arr tx log builder msg fence first hp r);try eassumption.
now rewrite Ar.
Qed.
End Qz2527.

Module Qz2528.
Import lemmas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz2f5 Qz1 Qz2527 Qzd68 Qzd5c Qz172e Qz172b Qz17bf Qz17c0 Qz17b5 Qz171c Qz16f4 Qz177e Qz191e Qzd64 Qzd57 Qz17aa Qz1622 Qz1639 Qze15 Qz17 Qz2ff Qzd63 Qz7e Qzefa Qzdeb Qz15f0 Qz11a1 Qzdee Qzdea Qz5 Qz67b Qz9fd Qz1612 Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem clear_history {F} root(start s t:state 64 F) addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached root start(function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")address ->has_word s(strlit "key")addr ->P s ->
w2n tx+72<=w2n address -> P t.
Proof.
intros P Ms Tx Low Before After At Run T K Live High.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(directory_delete_facts s addr bs pl rows n bo arr tx floor log kbuf address builder msg fence first
M Before After High T K
(floored_live_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live))as(_ & _ & _ & Ext).
destruct Live as(prior & (rn & L & N & Cap & D & Tg & R & O & E & Cv) & Floor).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & Slot & _ & _ & H0 & _ & Jl & Jc & Sd & _).
pose proof(heap_fold s hp h0 H H0)as ->.
destruct(Ext hp outer rws Dir)as(TxO & Ord).
pose proof Sd as(TrO & LogO & _).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
set(G:=L++items)in *.
assert(Io:List.In outer items)by exact(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO)).
assert(IoG:List.In outer G)by(apply in_or_app;right;exact Io).
assert(Fit1:w2n rn+1<dimword 64)by(change journal_capacity with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Tout:has_word s(strlit "t")(table_address outer))by(rewrite Id;exact T).
assert(TgO:journal_targets s log(w2n rn)(known_journal_table s tx(table_address outer)rws)).
{ rewrite Id;apply(jt_registry s tx log address prior rws);[intros p0 Rp;apply Reg;exact Rp|exact Tg]. }
destruct(journal_delete_rollback_directory s t bs pl rows n bo arr tx log builder msg fence first hp outer rws kbuf addr ret rn
R Before After TxO M Tout K Dir N Cap TgO Ptr Keys Inner Low Ord Run)
as(top & c & Ht & Le & Nt & Capt & _ & Dir' & Tgt & Ptrt & Keyst & Innert).
set(Region:=fun b len=>(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q G /\table_address q<>table_address outer /\instance_segments q b len).
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,instance_segments q c0 k ->88<=w2n c0 /\24<=k /\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->contained_word b len x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_ & _ & B3);unfold contained_word in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_ & _ & B3).
pose proof(proj2(proj1 Gr q I)log journal_bytes b len Ol Sg)as Sp.
unfold contained_word,segment_apart in *;split;lia. }
assert(OutO:forall b len x,Region b len ->contained_word b len x ->~instance_cell outer x).
{ intros b len x Rg Cx(b' & n' & Sg & C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sq)]]].
- pose proof(proj2(proj1 Gr outer IoG)bs 80 b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)tx 72 b' n' Otx Sg)as Sp;unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2 Gr outer q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold contained_word,segment_apart in *;lia. }
destruct(tx_dir_rows s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & NDa).
assert(Eo32:table_address outer=table_address f32)by(pose proof(proj2 Slot)as Sl;rewrite S32 in Sl;injection Sl as E0;exact(eq_sym E0)).
set(Q:=fun u:state 64 F=>owner_hist u tx log /\(forall b len x,Region b len ->contained_word b len x ->memory u x=memory s x) /\
exists stop,heap_ptr_at u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\truncate_row u stop outer).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox & Kx & stop & Px & Ax & Sx & Trx);split;[exact(hist_eqs x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold heap_ptr_at;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(truncate_row_data x y stop outer Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)TrO)))]]).
destruct(jdel_hist_actual_gen2 Q root start s t bs pl rows n bo arr tx log builder msg fence first hp rn address addr ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)
as(Ot & Kt & stop & Pt & At' & Span & Trt).
{ intros en u v Ncap OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:truncate_row en top0 outer).
{ apply(truncate_row_raise_bound en hp top0 outer);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp outer TrO DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp outer b len TrO Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(journal_before_linked_row s hp log outer TrO LogO log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Tn':has_word en(strlit "t")(table_address outer))by(rewrite Id;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+journal_bytes<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=journal_capacity).
{ rewrite<-(n2w_w2n rn)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;change journal_capacity with 524288 in Ncap;lia]. }
assert(TxCell:forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off).
{ intros off Lo;unfold gas_cell.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Wa:w2n(tx+n2w off)%w=w2n tx+off)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(Own:forall off r0,List.In off[16;48;64] ->gas_cell en tx off=Word(table_address r0) ->truncate_row en top0 r0 ->apart_from(instance_segments r0)outer).
{ intros off r0 Iof Gc Tr0.
assert(Ex:exists f,List.In f fresh /\gas_cell s tx off=Word(table_address f) /\table_address f<>table_address outer).
{ rewrite Eo32;cbn[List.In]in Iof;destruct Iof as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];
(split;[assumption|split;[assumption|]]);intro E0;rewrite E0 in NDa;
inversion NDa as[|x1 l1 N1 NDb];subst;inversion NDb as[|x2 l2 N2 NDc];subst;inversion NDc as[|x3 l3 N3 NDd];subst;
inversion NDd as[|x4 l4 N4 NDe];subst;cbn in *;tauto. }
destruct Ex as(f & If & Sf & Nf).
assert(IfG:List.In f G)by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;exact If).
destruct(O hp rn H N off Iof)as(r & Sr & Trw & Apl & _).
assert(Erf:r=f).
{ rewrite Sf in Sr;injection Sr as E0;exact(reusable_address_unique s hp hp r f(proj1 Trw)(proj1(proj1 Gr f IfG))(eq_sym E0)). }
subst r.
assert(Trf:truncate_row en top0 f).
{ apply(truncate_row_raise_bound en hp top0 f);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp f Trw DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp f b len Trw Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(Apl log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
rewrite TxCell in Gc by(cbn in Iof;destruct Iof as[<-|[<-|[<-|[]]]];lia).
rewrite Sf in Gc;injection Gc as Ea.
rewrite(reusable_address_unique en top0 top0 r0 f(proj1 Tr0)(proj1 Trf)(eq_sym Ea)).
exact(proj2 Gr outer f IoG IfG(fun E0=>Nf(eq_sym E0))). }
assert(ApTx:apart_from(fun b n0=>b=tx /\n0=72)outer)by(intros b n0 c0 k[-> ->]Sg;exact(proj2(proj1 Gr outer IoG)tx 72 c0 k Otx Sg)).
split;[|split].
- exact(nonowner_hist_fwd en u tx log(rn+n2w 1)%w top0 outer addr v true OHen H0e A0e(proj2 S0e)Cen Men(proj1 Tre)Tn' Kn
(fun Hf=>ltac:(discriminate Hf))Tx TxTop Low LogTop Cc
ApTx
(journal_before_linked_row s hp log outer TrO LogO)Own Run2 Cu).
- pose proof(runtime_delete_writes en u outer top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x Rg Cx;rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1 & B2);exact(OldEn x B1 B2).
- destruct(linked_member_delete en u top0 outer v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct & Lt).
exists top0;split;[unfold heap_ptr_at in *;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq & Wq & Wide & _);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
pose proof Dir' as(Ts' & _ & _ & Atp & Htp & Ltp & _).
pose proof(heap_fold t stop top Pt Htp)as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qz2f5.run_keeps_key _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ts,Ts';reflexivity).
destruct(rt_member_replace3 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L outer outer top Lay Gr Ne Io Pt At' Span Gbs Gts Dom Byt Kt
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt & Et).
exists prior;split;[|exact Floor];exists c,L;refine(conj Nt(conj Capt(conj _(conj _(conj Rt(conj Ot(conj Et Cv))))))).
- exists top,outer,rws;split;[exact Reg|split;[lia|split;[exact Id|split;[exact Dir'|split;[exact Ptrt|split;[exact Keyst|exact Innert]]]]]].
- rewrite<-Id;apply(jt_registry t tx log(table_address outer)rws prior);[intros p0 Rp;apply Reg;exact Rp|exact Tgt].
Qed.
End Qz2528.

Module Qz2529.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz21e4 Qz2528 Qz2509 Qz22ee Qz214c Qz1979 Qz1a55 Qz1a68 Qz1a69 Qz1a59 Qz1a6b Qz2508 Qz244a Qz1a5c Qz1a56 Qzd62 Qzdb Qz3 Qz1bf9 Qz2a5 Qz1 Qz16f4 Qz46 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qzefa Qz18bb Qz18a1 Qzdeb Qz1e7c Qz15f0 Qz11a1 Qzdee Qz5 Qz67b Qz9fd Qz1d Qz1612 Qz6b0 Qz162 Qz889 Qze55 Qze1d.
Import Qz244b Qz2522.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_delete {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached Qz1d.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t /\
gas_cell t tx 32=gas_cell s tx 32 /\setter_words s t bs tx msg fence first.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as
(prior & (rn & L & N & C & D & Tg & R & O & E & Cv) & Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0 & outer & rws & _ & _ & Id & (_ & Sl & _ & _ & H0 & _ & J & Cap & (Tr & LogO & _) & _) & _).
pose proof(heap_fold s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(returning_jdel_writer_frame Qz1d.entry_call start s t hp log (table_address outer) key rn ret M H Lim FitLog J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ split;[exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Arr ltac:(lia) s t M Gs Ls Same Dom Byte)|].
split;[|intros owns Rt b len Own0 Lb a Cell0;now rewrite(f_equal fst Same:memory t=memory s)].
exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Same)). }
assert(Lt:Live t).
{ rewrite Id in T.
exact(clear_history Qz1d.entry_call start s t key ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)
Ms ltac:(lia) ltac:(lia) Before After At Run T K Ls Bound). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Se:gas_cell en tx 32=Word(table_address outer)).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Rs:truncate_row en next outer).
{ apply(truncate_row_raise_bound en hp next outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(row_segments_below s hp outer b len Tr Seg).
pose proof(journal_before_linked_row s hp log outer Tr LogO log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Target:exists h q,heap_ptr_at en h /\table_address q=table_address outer /\truncate_row en h q)
by(exists next,outer;auto).
pose proof(beacon_tx_delete head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec _ rv Me Gen Member
ltac:(cbn;intuition discriminate) Se Target Te Ev)as Gfin.
assert(Pres:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(combine_runtime_regions s bs tx msg fence first extra base Rt R)as Both.
apply(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I)).
refine(reserved_tables_across_journal s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After (or_intror Own) _ _ De Be (fun a Bound0=>Jf a(or_introl Bound0))).
all:rewrite Ge,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Pres base R)as Pen.
pose proof(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L (table_address outer)
Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
assert(r=outer)by(exact(reusable_address_unique s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(runtime_delete_writes en fin outer next rv (proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a).
{ intros a A.
destruct(replay_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & Rg & Lb & Sz & End & Ca).
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(Apart b len c k Rg Hit);unfold contained_word,segment_apart in *;lia.
- apply Jf;[left;unfold contained_word in Ca;lia|].
destruct A as[B|[X|[Y|(u & c & k & J0 & Peer & Seg & Cont)]]];try(unfold contained_word in *;lia).
pose proof(proj2(proj1 Gr u J0)log journal_bytes c k Own Seg).
unfold contained_word,segment_apart in *;lia. }
assert(P:heap_ptr_at t next).
{ change(heap_ptr_at(state_frame t)next);rewrite Ft;change(heap_ptr_at fin next).
unfold heap_ptr_at;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
pose proof(w2n_lt hp)as Dim.
split;[|split].
2: { unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
2: { apply(setter_words_tx s t bs tx msg fence first hp spec outer H Member Slot (proj1 Tr)).
intros b len LoSaved SzSaved RoofSaved LbSaved ClearSaved a CSaved.
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & HitSaved & AwSaved);pose proof(ClearSaved c k HitSaved);unfold contained_word,segment_apart in *;lia.
- apply Jf;unfold contained_word in CSaved;[left;lia|lia]. }
refine(conj (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)
(conj Lt(conj _(conj _(conj _ _))))).
- apply setter_full;split.
+ intros a Hi;change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c & len & Seg & C0);pose proof(row_segments_below en next outer c len Rs Seg);unfold contained_word in C0;lia.
+ split.
* intros k I;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Ft.
transitivity(FLOOKUP(globals en)k).
-- exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Me) Ev).
-- rewrite Ge,!FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
* split;[exact Dom|].
intros low(h & Ph & Rg);unfold heap_ptr_at in H;rewrite H in Ph;injection Ph as <-.
exists next;split;[exact P|lia].
- exact(preserve_reservations_trans s fin t bs tx msg fence first (preserve_reservations_trans s en fin bs tx msg fence first Pres Del)
(preserve_reservations_frame fin t bs tx msg fence first Ft)).
- refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
exact(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen (Del base Pen)
Member ltac:(intros sp [->| ->];cbn;lia) Se Me Te (or_intror Ev)).
- intros Reads;split.
+ exact(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp next old fresh warm Lay P(proj1 Span)Dom Byte Reads Keep).
+ intros i I;unfold gas_cell;apply Keep;right;right;left;unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2529.

Module Qz252a.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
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
Import Qzdb Qz1979 Qz24fe Qz1a55 Qz24ff Qz2508 Qz244a Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz2509 Qz251a Qz21e4 Qz1a59.
Import Qz251b Qz251e.
Import Qz251f Qz2524 Qz2526 Qz2529.
Import Qz244b.
Import Qz22b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_complete input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
Step s t /\setter_words s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(setter_clear input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros x y v Site M Gx Lx _ Run.
refine(clear_effects input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D M (reached_trans _ _ _ _ _ _ Sys Site) Gx Lx PL Before After ltac:(lia) Array ltac:(lia) Order Run _ _).
- intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
- intros a b r tab q Hit _ Ga La Sl T K Ev.
exact(clear_delete start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
Map Ga La PL Before After Output Array Floor Sl T K Hit Ev).
Qed.
End Qz252a.

Module Qz252b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1df1 Qz3 Qz436 Qz400 Qz17 Qz2ff Qz7e Qz82e Qz5 Qz1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import lemmas.
Import extra.
Import SourceSemantics.
Lemma setter_sponge {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(function_body guestFn_set_code)s ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros Ms Base Path Run.
pose proof(path_mapped _ _ _ _ Ms Path)as M.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;
pose proof(proj2(authorization_runtime_layout start c q Ms Base eq_refl
(reached_child _ _ _ _ _ _ At(seq_left_run q rest c))))as Sc end.
unfold keccak_scratch_layout in Sc;unfold c in Sc;cbn [set_var set_locals globals]in Sc.
rewrite G in Sc;cbn[set_locals dec_clock globals]in Sc;rewrite !FLOOKUP_UPDATE in Sc;exact Sc.
Qed.
End Qz252b.

Module Qz252c.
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
Import Qz21e4 Qz2467 Qz2503 Qz1979 Qz1a55 Qz212d Qz2465 Qz1a59 Qz1a6b Qz2506 Qzd62 Qzdb Qz3 Qz1 Qz34d Qz1920 Qz46 Qze5 Qzd8a Qzd57 Qz17 Qz7e Qz51 Qzf0b Qz5 Qz162 Qzde9 Qz4b.
Import Qz2507.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem deposit_heap_entry (s en mid:state 64 F) child message:
mapped en ->active_child en child ->frame_record child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s (function_body guestFn_set_code)x /\
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) /\mapped x /\G x /\Live x /\active_child x child /\
heap_ptr_at x (heap_next hp (len+n2w 8)%w) /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")len /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\w2n len<=65536 /\w2n hp+w2n len<=w2n heap_limit /\
preserves_reservations en x bs tx msg fence first /\call_records en x tx msg /\replay_extension en x bs tx msg /\
recovery_safe en x child /\gas_cell x child 160=panSem.Word(n2w 0) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
memory_globals mid=memory_globals y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp & os & fs & ws & H & Al & Cap & _).
destruct(returned_setter s en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(setter_heap head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step (eq_trans Gl (f_equal (fun g=>g |+ (strlit "heap_ptr",ValWord(heap_next hp (len+n2w 8)%w))) (proj1 Fee))))as(Gx & Lx).
destruct(install_resources en x bs pl rows n bo arr tx log builder msg fence first _ _ Step
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P & C & R).
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End Qz252c.

Module Qz252d.
Import Qz9e3 Qz891.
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
Import Qzdb Qz1979 Qz24fe Qz1a55 Qz24ff Qz2508 Qz244a Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz2509 Qz251a Qz21e4.
Import Qz251b Qz251e.
Import Qz251f Qz2524 Qz2526 Qz2529.
Import Qz46 Qz252a Qz252b Qz2507 Qz2467 Qz2503 Qz21c8 Qz2465 Qz2463 Qz1a6b Qz34d Qzd8a Qzef9 Qz51 Qz2ff.
Import Qz252c Qz40a Qzde9 Qz162 Qz4b.
Import Qz244b.
Import Qz2468 Qz242d Qz1a59 Qz22b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
setter_words en mid bs tx msg fence first /\memaddrs mid=memaddrs en /\(forall low,allocated_through low(globals en) ->allocated_through low(globals mid)) /\
G mid /\Live mid /\setter_child mid child rec bs tx msg /\gas_cell mid child 160=panSem.Word(n2w 0) /\
preserves_reservations en mid bs tx msg fence first /\call_records en mid tx msg /\replay_extension en mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory en a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals en)name).
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_heap_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
assert(Sep:readable_key bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:gas_cell x message 32=gas_cell en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold gas_cell;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(created_key_keep en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(setter_sponge start x y rv Map Base (reached_trans _ _ _ _ _ _ Sys Hit) Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:setter_child x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(recovery_stack en x child child Safe Fr(or_introl eq_refl) Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl) Buf).
- split;[exact(recovery_links en x child child Safe Fr(or_introl eq_refl) msg Cells Links)|exact Rx]. }
pose proof(setter_complete input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
sponge_state_address sponge_pad_address sponge_frontier rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body)as(Effect & Wxy).
pose proof Effect as(Gy & Ly & _).
pose proof(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia)
y mid (mapped_preserved _ _ _ _ Body Mx) Gy Ly Back Dom Byte)as End.
destruct(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)
as(Gm & Lm & Prot & Pr & Ca & Rep).
pose proof(setter_child_frame x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W & K & Dt & Grow).
split.
{ refine(setter_words_trans en x mid bs tx msg fence first Res _ _).
- apply(setter_words_heap en x bs tx msg fence first hp (table_heap_before _ _ _ _ Heap)).
intros a _;exact(table_older_words _ _ _ _ Heap a).
- intros owns Rt b size Own L a C;rewrite(f_equal fst Back:memory mid=memory y).
exact(Wxy owns Rt b size Own L a C). }
destruct Heap as[H0 H1 Al Span _ _ Dx _ _].
split;[exact(eq_trans Dt Dx)|split].
{ intros low(h & Ph & Rg);apply Grow.
unfold heap_ptr_at in H0;rewrite H0 in Ph;injection Ph as <-.
exists(heap_next hp (len+n2w 8)%w);split;[exact H1|lia]. }
refine(conj Gm(conj Lm(conj Cm(conj _(conj (preserve_reservations_trans en x mid bs tx msg fence first Res Pr)
(conj(call_records_trans en x mid tx msg Calls Ca)(conj(replay_trans en x mid bs tx msg R Rep)(conj _ _)))))))).
- unfold gas_cell;rewrite W;[exact Zero| |];destruct Fr as(_ & Roof & _);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia.
- intros a B Out;rewrite(W a ltac:(lia) ltac:(lia));exact(proj1 Safe a ltac:(lia) Out).
- intros name I;rewrite(K name I);exact(proj2 Safe name I).
Qed.
End Qz252d.

Module Qz252e.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz1219 Qz21e4 Qz2469 Qz252d Qz2463 Qz1979 Qz21c8 Qz1a55 Qz245e Qz2014 Qz2468 Qz1a6b Qz245d Qz245b Qz2304 Qz24ff Qz244a Qzd62 Qzdb Qz3 Qz1 Qz34d Qz151 Qz436 Qz46 Qzd8a Qzd57 Qz17 Qz47a Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz843 Qz1a3 Qz5 Qz1d Qz1830.
Import Qz40a.
Import Qz244b.
Import Qz242d Qz1a59 Qz22b1.
Import Qz44f Qz2467.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_switch input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
exists mid u last,(exists sn,reached finish_body s creation_finish_prefix sn /\state_frame sn=state_frame s /\
has_word sn(strlit "kind")(n2w 2) /\has_word sn(strlit "child")child /\has_word sn(strlit "msg")message /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\returned_deposit s sn mid child message) /\
setter_words s mid bs tx msg fence first /\
memaddrs mid=memaddrs s /\(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) /\
G mid /\Live mid /\setter_child mid child rec bs tx msg /\gas_cell mid child 160=panSem.Word(n2w 0) /\
mapped mid /\call_records s mid tx msg /\replay_extension s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\has_word u(strlit "kind")(n2w 2) /\has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
(en & mid & Site & Frame & Kind & Ch & Ms & Pre & Le & Ge & Ret & Next).
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal (@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(joint_to_reads s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J)as Reads.
assert(Child:setter_child s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(setter_child_frame s en child rec bs tx msg Fc (setter_full s en(epilogue_frame s en Frame))
(replay_frame s en bs tx msg Frame) Child)as Ce.
assert(Loce:readable_target bs tx msg fence first en child)by exact(readable_target_frame bs tx msg fence first s en child Frame Loc).
destruct(deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(High a H(recovery_away child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold gas_cell;apply Hi;rewrite frame_slot_offset by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
exists mid,u,last.
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(setter_words_trans s en mid bs tx msg fence first (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal (@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj (mapped_preserved _ _ _ _ Pre Me)
(conj (call_records_trans s en mid tx msg (call_records_frame s en tx msg Frame) Records)
(conj (replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal (@memory _ _) U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite frame_slot_offset by lia;lia.
- refine(preserve_reservations_trans s en u _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _).
refine(preserve_reservations_trans en mid u _ _ _ _ _ Pres _).
exact(preserve_reservations_trans _ _ _ _ _ _ _ _ (proj1(switch_keeps_reservations mid parent prev bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ U)).
- intros i I;unfold gas_cell;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(replay_frame s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold gas_cell;rewrite Mu0;apply Hi;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz252e.

Module Qz252f.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz1219 Qz21e4 Qz24fb Qz246b Qz24fc Qz2469 Qz2467 Qz1979 Qz24fd Qz252e Qz21c8 Qz1a55 Qz245e Qz2014 Qz2468 Qz1f4f Qz2307 Qz245d Qz246c Qz24f3 Qz24f2 Qz2304 Qz13e7 Qzd62 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qz11f8 Qzd57 Qz17 Qz1208 Qz47a Qzdfe Qz1b00 Qz60f Qz7e Qz50 Qz40a Qz13e8 Qz1b0a Qzf0b Qz5 Qz67b Qze5f Qz1d Qz1830.
Import Qz244b.
Import Qz242d Qz1a59 Qz22b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
finish_kept s bs tx msg fence first parent prev z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(normal_switch input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & _ & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Zero. }
refine(finish_kept_frame s bs tx msg fence first parent prev last z (eq_sym End) _).
refine(proj1(saved_normal_creation s bs tx msg fence first parent prev Low Gap Limit u last child ew result
Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch)).
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).
destruct(normal_arm_kept head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as((Exit & Calls & Watch) & Room).
pose proof(proj1(low_return_records tx msg mid x (tables_room bs pl rows n bo arr tx log builder msg fence first mid Tables)
Dom Byte ltac:(apply Names;right;now left) ltac:(intros;now rewrite MemX)))as Kx.
refine(conj (conj (saved_exit_trans s x y _ _ _ _ _ _ _ Ix0 Exit)
(conj (call_records_trans s mid y tx msg Records(call_records_trans mid x y tx msg Kx Calls)) _)) Room).
intros a W;rewrite(Watch a W),MemX;apply Hi;
destruct Fr as(L & Roof & _);destruct W as[->|H];try rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
End Qz252f.

Module Qz2530.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz246b Qz2469 Qz1979 Qz252f Qz21c8 Qz1a55 Qz245e Qz1a6b Qz246c Qz2304 Qz1f55 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz5 Qz1d Qz1830 Qz4b.
Import Qz242d Qz1a59 Qz22b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_at_selection input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
finish_kept s bs tx msg fence first parent prev z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold active_child in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->gas_cell s child i=gas_cell before child i).
{ intros i Small;unfold gas_cell;apply High.
destruct Fr as(Lo & Hi & _);change(w2n heap_limit)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(LocS:readable_target bs tx msg fence first s child).
{ refine(readable_target_regions bs tx msg fence first before s child _ _ (WordKeep 112 ltac:(lia)) Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia. }
refine(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qz2530.

Module Qz2531.
Import Qz9e3 Qz891.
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
Import Qz21e4 Qz24f5 Qz2469 Qz1a55 Qz245e Qz245d Qz24f4 Qz24f6 Qz245b Qz246c Qz24f3 Qz24f2 Qz24f9 Qz246a Qz2304 Qz1f4e Qz1f42 Qz13e7 Qzd62 Qzdb Qz454 Qz34d Qz25f Qz1c5 Qz1b09 Qzd8a Qz113c Qz11f8 Qz17 Qz1208 Qz2053 Qz47a Qz1af8 Qz7e Qz50 Qz13e8 Qz1b90 Qz5 Qze5f Qz1197.
Import Qz246b Qz230b Qz204f.
Import Qz2313 Qz3 Qz2ff Qz2530 Qz2218 Qz1f55 Qz436 Qz150 Qz2e3 Qzd57 Qzdfe Qz60f Qz1a3 Qz1d Qz1830.
Import Qz242d Qz1a59 Qz22b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem saved_finish_creation input ctxt s0 fuel lower sys head (before after:S)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys frame_iteration before ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->(forall ev,active_child before ev ->readable_target bs tx msg fence first before ev) ->
saved_finish_gap bs pl rows n bo arr tx log buf address msg fence first head cell dir floor packet stop before after ->
creation_mismatch before.
Proof.
intros Decl start main Map Base Sys Path Unp Pairs Time PL Before After Output Array Height Sponge Nibble OriginHead Order
Banked Located (x & ep & s & t & result & child & rec & parent & previous & kind & message & rest &
Site & X & Epi & Same & Visit & Run & Flow & Head & Links & Back & Bank & M & Pl & Bo &
Hit & Protection & Calls & Pass & (Gs & Transition) & Ready & Lost).
pose proof Head as(C & L & _ & _ & _ & _ & Ahead & _ & _ & A & R & EnLink).
destruct(classic(kind=n2w 2))as[->|Kind].
{ specialize(Transition eq_refl).
exists child,rec,parent,previous,message,rest;split;[exact C|split;[exact L|]].
intro Matched;apply Lost.
refine(normal_at_selection input ctxt s0 fuel lower sys head before s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent previous message result rest
Decl Map Base Sys (reached_trans _ _ _ _ _ _ Path Hit) Unp Pairs Time PL Before After Output Array Height Sponge Nibble OriginHead Order
Banked Protection Calls Pass (Located child (proj1 C)) Matched Ready Head _ Bank Pl Bo Flow).
apply NNPP;intro Fail;apply Lost.
exact(failed_creation_saved before s t head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent previous message result rest M Bank Ready Head Flow Transition Fail). }
exfalso;apply Lost.
assert(Regular:beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s).
{ destruct Ready as(J & e & r & p & pr & k & m & St & Lk & Other).
pose proof St as(_ & Cur & _);rewrite R in Cur;injection Cur as <-.
pose proof(proj1(proj2(proj2 Lk)))as Tag;rewrite(proj1(proj2(proj2 EnLink)))in Tag;injection Tag as <-.
split;[exact J|exists e,rec,p,pr,kind,m;exact(conj St(conj Lk(conj Kind Other)))]. }
destruct(message_entry_records head s t result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Gs Pl Bo Regular Flow Run)as(Step & HighWords).
enough(SavedEnd:saved_exit s t parent previous bs tx msg fence first).
{ exact(conj SavedEnd(conj Step(HighWords parent (proj1 SavedEnd)))). }
set(builder:=BuilderKeyBuffer buf)in *.
set(G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint & e & r & p0 & prev & k & m & Stack & Link &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog).
pose proof Stack as(Ev0 & Cur0 & _);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & P16 & P40).
pose proof EnLink as(L0 & L8 & L16 & L40).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
rewrite L16 in P16;injection P16 as <-;rewrite L40 in P40;injection P40 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) EnLink Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:return_bank u parent previous).
{ apply(return_bank_frame s u parent previous);[intros;unfold gas_cell;now rewrite Mem|exact Bank]. }
assert(Initial:saved_exit s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(preserve_reservations_trans s (switch_parent s parent previous) u _ _ _ _ _
(proj1(switch_keeps_reservations s parent previous bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ Frame)).
- intros;unfold gas_cell;now rewrite Mem.
- intros;unfold gas_cell;now rewrite Mem. }
refine(saved_exit_frame s last t _ _ _ _ _ _ _ (eq_sym End) _).
refine(saved_message_dispatch s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia) _ Flow Dispatch).
intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(saved_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
refine(saved_exit_trans s u v _ _ _ _ _ _ _ Initial _).
destruct Which as[->| ->].
- exact(failed_arm_saved s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok).
- exact(returned_arm_saved head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Ok).
Qed.
End Qz2531.

Module Qz2532.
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
Import Qzd6b Qz21e4 Qz1979 Qz21e9 Qzd62 Qzdb Qz455 Qz1 Qz1735 Qz1920 Qzd57 Qz465 Qzdd7 Qz260 Qz17 Qz50 Qz161d Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.



Section RestoreRecords.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first address:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first lo.

Theorem beacon_epilogue_records(x ep:state 64 F):
mapped x ->Live x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(Qz455.epilogue_call,x)=(None,ep) ->call_records x ep tx msg.
Proof.
intros M Lx Before After Low Ord Run.
destruct(epilogue_exit x ep (proj1 M)Run)as[Fr|(e & last & sw & Fe & Snap & ArgSnap & W & Stop & Fl)].
- exact(call_records_frame x ep tx msg Fr).
- refine(call_records_trans x last ep tx msg _ (call_records_frame last ep tx msg Fl)).
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite Fe;exact M).
destruct(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo x e Fe Lx)
as(prior & (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) & Floor).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last /\call_records x last tx msg)by exact(proj2 Post).
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[exact(conj Me(call_records_frame x e tx msg Fe))|].
destruct IH as(Mw & Records).
pose proof(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia) Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & Outer & (_ & OuterSlot & _ & _ & _ & _ & Jl & _) & _) & Targets & _).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(mapped_preserved _ _ _ _ B Mw)|].
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
refine(call_records_trans x w u tx msg Records _).
refine(call_records_trans w fin u tx msg _ (call_records_frame fin u tx msg FrU)).
refine(beacon_replay_records w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men _ T K _).
+ assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _) FrEn).
destruct Known as[(off & I & _ & Sl)|[Eq|Rg]].
* left;exists off;split;[cbn in I|-*;tauto|unfold gas_cell;rewrite Mem;exact Sl].
* left;exists 32;split;[cbn;auto|unfold gas_cell;rewrite Mem,Eq,<-Outer;exact(proj2 OuterSlot)].
* now right.
+ destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval].
Qed.
End RestoreRecords.
End Qz2532.

Module Qz2533.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qz230d Qz21e2 Qz21e3 Qz21c8 Qz2218 Qz1f42 Qzdb Qz1c5 Qz1c6 Qzd8a Qzf43 Qzf Qz2c4 Qzd6c.
Import Qz2313.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_loss (head:S) msg bs tx fence first (Filter:S->S->Prop) cut (C G:S->Prop):Prop:=
exists x y,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
located_target (dec_clock x) msg bs /\remaining_links (dec_clock x) tx /\
saved_callers bs tx msg fence first (dec_clock x) /\creation_links (dec_clock x) /\
~creation_links (dec_clock y) /\Filter (dec_clock x) y.

(* Pick the first failure of any property, so each writer can use all four
   preconditions even if one property is restored before the paid CALL. *)
Lemma first_paid_loss (head:S) msg bs tx (FT FM FS FC:S->S->Prop) cut (C G:S->Prop) pl rows n bo arr log builder fence first:
creation_links (dec_clock(initial_frames head)) ->
saved_callers bs tx msg fence first (dec_clock(initial_frames head)) ->
located_target head msg bs ->remaining_links head tx ->
(forall x,Qzf43.driver_prefix head x ->cut<=clock x ->C x /\G x) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first) ->
(forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->located_target (dec_clock x) msg bs ->
remaining_links (dec_clock x) tx ->saved_callers bs tx msg fence first (dec_clock x) ->creation_links (dec_clock x) ->~located_target y msg bs ->FT (dec_clock x) y) ->
(forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->located_target (dec_clock x) msg bs ->
remaining_links (dec_clock x) tx ->saved_callers bs tx msg fence first (dec_clock x) ->creation_links (dec_clock x) ->~remaining_links y tx ->mark_damage (dec_clock x) y tx ->FM (dec_clock x) y) ->
(forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->
located_target (dec_clock x) msg bs ->remaining_links (dec_clock x) tx ->saved_callers bs tx msg fence first (dec_clock x) ->creation_links (dec_clock x) ->~saved_callers bs tx msg fence first (dec_clock y) ->
FS (dec_clock x) y) ->
(forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->
located_target (dec_clock x) msg bs ->remaining_links (dec_clock x) tx ->saved_callers bs tx msg fence first (dec_clock x) ->
creation_links (dec_clock x) ->~creation_links (dec_clock y) ->FC (dec_clock x) y) ->
forall u,Qzf43.driver_prefix head u ->enters_loop frame_guard u=true ->cut<=clock u ->
~(located_target u msg bs /\remaining_links u tx /\saved_callers bs tx msg fence first (dec_clock u) /\creation_links (dec_clock u)) ->
creation_loss head msg bs tx fence first FC cut C G \/
saved_loss bs tx msg fence first head FS cut C G \/
target_loss head msg bs FT cut C G \/mark_loss head tx FM cut C G.
Proof.
intros Init Base Seed Links States Tables CheckT CheckM CheckS CheckC u Prefix;induction Prefix as[|x y Trace IH On Run];intros Next Bound Missing.
- exfalso;apply Missing;split;[exact Seed|split;[exact(mark_links_data head (initial_frames head) tx eq_refl eq_refl eq_refl Links)|exact(conj Base Init)]].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(frame_loop_enter x On)as(w & _ & _ & Pos).
destruct(classic(located_target x msg bs /\remaining_links x tx /\saved_callers bs tx msg fence first (dec_clock x) /\creation_links (dec_clock x)))as[(Loc & Good & Saved & Matched)|No];[|exact(IH On ltac:(lia) No)].
pose proof(Qzf43.prefix_next head x y Trace On Run)as To.
destruct(States x Trace ltac:(lia))as(Cx & Gx);destruct(States y To Bound)as(Cy & Gy).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(mark_links_data x (dec_clock x) tx eq_refl eq_refl eq_refl)in Good.
assert(Less:clock y<clock x)by lia.
destruct(classic(creation_links (dec_clock y)))as[Linked|BadLink].
2:{ left;exists x,y;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less
(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Good(conj Saved(conj Matched(conj BadLink _))))))))))))))).
exact(CheckC x y Trace On ltac:(lia) Run Next Bound Loc Good Saved Matched BadLink). }
right;destruct(classic(saved_callers bs tx msg fence first (dec_clock y)))as[Sy|BadSaved].
2:{ left;destruct(saved_failure bs tx msg fence first y BadSaved)as(rec & p & Edge & Lost).
pose proof(CheckS x y Trace On ltac:(lia) Run Next Bound Loc Good Saved Matched BadSaved)as Filter.
exists x,y,rec,p;exact(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less
(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Good(conj Saved(conj Filter(conj Edge Lost))))))))))))))). }
right;destruct(classic(located_target y msg bs))as[Here|Lost].
+ right;assert(Bad:~remaining_links y tx)by(intro K;exact(Missing(conj Here(conj K(conj Sy Linked))))).
exists x,y;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less
(conj Cx(conj Gx(conj Cy(conj Gy(conj Good(conj Bad _)))))))))))).
pose proof(locate_mark_damage (dec_clock x)y tx Good
(missing_mark y _ _ _ _ _ _ _ _ _ _ _ _ (Tables y To Next Bound) Bad) Dom Byte)as Damage.
exact(conj Damage(CheckM x y Trace On ltac:(lia) Run Next Bound Loc Good Saved Matched Bad Damage)).
+ left.
assert(Fail:exists ev,active_child y ev /\~target_location y ev msg bs).
{ apply NNPP;intro None;apply Lost;intros ev Active;apply NNPP;intro Bad;apply None;exists ev;auto. }
destruct Fail as(ev & Active & Bad).
exists x,y,ev;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less
(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Active(conj Bad _))))))))))))).
split;[exact(CheckT x y Trace On ltac:(lia) Run Next Bound Loc Good Saved Matched Lost)|].
destruct(classic(active_child x ev))as[A|N];[right|now left].
destruct(classic(gas_cell y ev 112=gas_cell x ev 112))as[Same|N];[right|now left].
destruct(Loc ev A)as(pm & addr & Slot & Field & Key & Place).
exists pm;split;[exact Slot|intro Eq;apply Bad].
exists pm,addr;exact(conj(eq_trans Same Slot)(conj(eq_trans Eq Field)(conj Key Place))).
Qed.
End Qz2533.

Module Qz2534.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c6 Qz223e Qz21c2 Qz21c4 Qz1cb6 Qz1ef2 Qz1ef1 Qz2248 Qz1ef3 Qz1d6e Qzd62 Qz3 Qz2f5 Qz2df Qz2d9 Qz1bf Qzd8a Qzd57 Qz1bed Qz17 Qz90 Qz1aab Qz50 Qz51 Qz13e8 Qz5 Qzed0 Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Lemma caught_packet_tail {F}(s pre y z u:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo exn:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped pre ->state_frame z=state_frame pre ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame y=state_frame u ->
packet_tail_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo y.
Proof.
intros Before After M Z Err Call Y rec addr Fr Gap Clear Away Hand (Reg & Stack & Apart & Az).
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact M).
destruct(caught_handler_body z u exn(proj1 Mz)Err Call)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
assert(E:state_frame entry=state_frame pre)by exact Z.
assert(Fin:state_frame y=state_frame last)by exact(eq_trans Y End).
pose proof(cellP_data pre entry ev rec addr (memory s addr)(f_equal (@memory_globals _) E)
(conj Stack(conj Apart Az)))as(Sx & _ & Ax).
pose proof Sx as((Ev & Cur & Empty & Pl) & Bank & _).
assert(Lo:scratchStart<=w2n rec).
{ destruct Pl as(b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Ord & _).
destruct Bank as(b1 & c1 & t1 & _ & _ & T1 & Tr & _);rewrite T in T1;injection T1 as <-;lia. }
destruct(exception_frame_keys entry last ev rec err v [strlit "ev"] ltac:(vm_compute;reflexivity) Mz Empty Ev Cur Fr Gap Arg Body)as(GEv & Keep).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
split;[|split;[|split;[|split]]].
- refine(regions_frame s last y _ _ _ _ _ Fin _).
refine(regions_compose s entry last _ _ _ _ _ (regions_frame s pre entry _ _ _ _ _ E Reg) _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame entry last _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
- rewrite(f_equal(@memory 64 _)Fin:memory y=memory last),(Keep addr Hand);exact Ax.
- unfold active_child;rewrite(f_equal(@globals 64 _)Fin:globals y=globals last),GEv by(cbn;auto);exact Ev.
- intros L Rows.
apply(rows_frame_step last y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L Before After Fin).
apply(rows_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L Before After entry last exception_fn _
(rows_frame_step pre entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rows) Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a Bound;apply Words;lia.
- intros ws item kb Cache.
refine(cache_frame_eq last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fin _).
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ Dom Be _
(cache_frame_eq pre entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cache)).
+ intros key I;apply Keys;apply in_or_app;now left.
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Body).
+ intros q Bound;apply Words;lia.
Qed.

Lemma after_refund_packet {F}(s pre t y:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rejection_tail pre t ev ->
packet_tail_ok s t ev bs pl rows n bo arr tx log buf address msg fence first lo y ->
packet_tail_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo y.
Proof.
intros Before After Tail Post rec a Fr Gap Cls Away Hand Q.
destruct(Tail s bs tx msg fence first rec a Fr Gap Cls Away Q)as(W & Path).
destruct(Post rec a Fr Gap Cls Away Hand W)as(Reg & Eq & Ev & Rows & Cache).
refine(conj Reg(conj Eq(conj Ev(conj _ _)))).
- intros L Input;exact(Rows L(refund_rows pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Input)).
- intros ws item kb Input;exact(Cache ws item kb(refund_cache pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Input)).
Qed.
End Qz2534.

Module Qz2535.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz223b Qz223c Qz2248 Qz21c6 Qz223e Qz223f Qz2240 Qz224f Qz21c7 Qz1f41 Qzd62 Qz1ca3 Qz3 Qz1569 Qz2da Qz1b19 Qz46 Qze5 Qz2bf Qz248 Qz113c Qzd57 Qz1bed Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qz13a3 Qz944 Qz1b00 Qz2ff Qz31f Qz7e Qz50 Qz51 Qz5 Qz1d Qz5f.
Import Qz2252 Qz473 Qzf91 Qz2075 Qzf70.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition funds_failure (h:S) f0 ev:Prop:=
exists u a site f args x p ls rt val z,
frame_record ev /\w2n u+104<=w2n ev /\
copy_clear ev u a /\handler_outside ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive") /\calls_here site f args /\
reached(before_mark funds_mark(function_body f0))h site x /\Ctx ev u a x /\
Qz7e.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\~Ctx ev u a z.

Lemma funds_loss start h pre f0 r ev root stack rec tail l kb:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
reached Qz1d.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
~quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
funds_failure h f0 ev.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M N X (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) Init Bad.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,setup_plain x z ev ->Links ev x ->Links ev z).
{ intros x z (Heap & Slots & _) (DataX & aa & ak & Linked).
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,frame_record ev ->w2n u+104<=w2n ev ->copy_clear ev u a ->
handler_outside ev u a ->cellP s ev u a(memory s a) ->LiveAt ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
enough(Ctx ev u a pre)as((Wa & Da & _) & _)by exact(conj Wa Da).
refine(funds_prefix_watch s bs tx msg fence first ev u a Fr Gap Cls Hand (Links ev) Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as(J & Bf & Ga);split.
- destruct(setup_expand start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
exact(conj Wa(conj Da Links)).
- exact(proj2(light_extend start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
apply NNPP;intro Lost;apply None0.
assert(Cold:f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev).
{ intros -> Key;apply Lost.
exact(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev u a args p ls rt v (path_mapped _ _ _ _ Mh Visit) Fr Gap Cls Before After I0 Enter Body Good Key). }
assert(Site:f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists op,(op=241 \/op=242) /\opcode_decl op=f0).
{ destruct Kind as[->| ->];[exists 241;split;[now left|reflexivity]|exists 242;split;[now right|reflexivity]]. }
destruct Handler as(op & Op & Fn);rewrite <-Fn in Visit.
refine(funds_other_warm op h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name op)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(funds_masked_argument op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena (proj1 X) Init) site x args p ls rt Visit Here Mk Enter). }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
exists u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split;[intros u a Fr Gap Cls Hand Cell;exact(proj1(Every u a Fr Gap Cls Hand Cell))|].
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:owned_packet_cell s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(reject_watch_seed s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_ & Hand & _).
exact(proj2(Every rec _ Fr Gap Cls Hand Cell)).
Qed.
End Loss.
End Qz2535.

Module Qz2536.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23c8 Qz23ca Qz2245 Qz21b6 Qz21bd Qz1ca3 Qz3 Qz1bf Qz248 Qzd8a Qz17 Qz90 Qz60f Qz63b Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz96d Qz5f.
Import Qz21c0 Qz21bf Qz191 Qz1f44 Qz21be.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.

Definition funds_transfer (f:decl 64) (h t:S) (r:option(result 64)) ev:Prop:=
exists pre en mid value u target,r=Some(panSem.Return value) /\
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) /\
caller_path funds_mark target u(function_body f)h /\memory_globals pre=memory_globals u /\paid_addresses u en /\
memory_globals en=memory_globals pre /\active_child en ev /\
reached(function_body f)h begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame t=state_frame mid /\guest_arenas en /\transfer_gap en /\~funds_input h pre ev.

Lemma funds_path_transfer input ctxt s0 k lower d u f h t r ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->active_child h ev ->
reached frame_dispatch_call d(function_body f)h ->
((exists v,r=Some(panSem.Return v) /\packet_loss_shape t) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
funds_path f h t r ev (fun _=>False) ->funds_transfer f h t r ev.
Proof.
intros D start U P Site Run Time Kind M Ev Local Exit Path.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Exit as[(v & E & _)|E];[left;now exists v|now right]. }
assert(Ga:forall en,reached(function_body f)h begin_generic en ->guest_arenas en).
{ intros en Reach.
pose proof(reached_trans _ _ _ _ _ _ Local Reach)as At.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Site At) _).
pose proof(reached_exit_clock _ _ _ _ At)as Le;rewrite Run in Le;exact(N.le_trans _ _ _ Time Le). }
destruct(funds_success f h t r ev Kind M Flow Ga Path)
as(pre & m & Exec & (target & Path0) & Data & (en & mid & value & -> & Reach & A & En & Gen & End & Addr) & Geo).
destruct Exit as[(v & _ & Bad)|(ex & E)];[|discriminate E].
destruct(Geo en Reach En)as(rec & Fr & Gap & Ar).
exists pre,en,mid,value,m,target;refine(conj eq_refl(conj Exec(conj Path0(conj Data(conj Addr _)))));refine(conj (eq_trans En(eq_sym Data))(conj A(conj Reach(conj Gen(conj End(conj (Ga en Reach) _)))))).
enough(transfer_gap en)as Loss.
{ split;[exact Loss|].
destruct Loss as(en' & msg & _ & _ & _ & NoRows).
intro Rows;apply NoRows;exact(handler_launch_rows _ _ _ _ _ _ Exec Reach Data (eq_trans En(eq_sym Data)) Addr
(funds_input_rows h pre m ev f target Kind M Fr Ev Path0 Rows)). }
apply(busy_missing_tables input ctxt s0 k lower d u en D U P Site Run Time (reached_trans _ _ _ _ _ _ Local Reach)).
apply NNPP;intro No.
refine(push_no_loss_without_transfer input ctxt s0 k en mid ev rec [] D
(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Local Reach))
A (Ga en Reach) Ar (conj Fr(conj Gap _)) (or_intror No) Gen (packet_loss_data t mid(f_equal (@memory_globals _) End) Bad)).
intros a I;inversion I.
Qed.
End Qz2536.

Module Qz2537.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2536 Qz21c0 Qz2248 Qz1f41 Qz1f42 Qzd62 Qz1ca3 Qz3 Qz248 Qz1192 Qz90 Qz5 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Section Paid.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition paid_ready (h pre:S) ev:Prop:=
lookup_indexes pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
transaction_fields_after_record pre tx /\remaining_links pre tx /\current_key h pre ev bs.

Lemma paid_missing start kb f (h pre t:S) r ev:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
funds_transfer f h t r ev ->~paid_ready h pre ev.
Proof.
intros(ws & item & L & _ & _ & _ & _ & _ & _ & Rows) Exec (_ & Carry & _)
(x & en & mid & value & u & target & _ & Ex & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Miss)
(Ix & Order & Links & Key).
rewrite Exec in Ex;injection Ex as <-.
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo L
(Carry L Rows) Ix Order Links)as(Tables & J).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first;auto.
Qed.
End Paid.
End Qz2537.

Module Qz2538.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22b1 Qz2425 Qz21be Qz243b Qz242d Qz2222 Qzdb Qz3 Qz1247 Qz12c7 Qz1bf Qzd8a Qz1176 Qz946 Qz90 Qz60f Qz2ee Qz1ec9 Qz19d Qz7e Qz1a3 Qz5 Qz1d Qz96d.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.


Theorem readable_busy_impossible input ctxt s0 k lower d u s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call d begin_generic s ->transfer_gap s ->readable_launch_rows s ->False.
Proof.
intros D start U P Site Run Time R
(en & msg & Context0 & _) Rows.
pose proof Context0 as(entry & child & cr & a & final & out & Path & Ret & Local & Frame & Act & Cur & Fr & Lo & Gap & Full & At & Busy & Own & High & Order & Miss & (hp & Heap) & Jr & site & Here & Cm & Args & Cells).
pose proof(reached_trans _ _ _ _ _ _ R (reached_trans _ _ _ _ _ _ Path Local))as Nested.
pose proof(reached_trans _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
apply Miss.
assert(Ev:active_child en child)by(unfold active_child;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:gas_cell en child 112=Word msg)by(unfold gas_cell;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
destruct Rows as(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
(Tables & Ix & Fld & Links) & Log & From & To & A & B).
pose proof(indexed_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ix Fld Links Heap)as Live.
assert(Lift:forall key,readable_key bs tx anchor fence first s key ->readable_key bs tx anchor fence first en key).
{ intros key [K|K];[now left|right].
refine(created_key_keep s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(relocation_heap s en bs tx anchor fence first hp hp Heap X Y)). }
destruct(Args sender recipient From To)as(Send & Recv).
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(creation_transfer_switch input ctxt s0 k lower en res fin child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Pro Whole Cut Ev Fr Ptr Live (eq_trans Jr Log)
(eq_trans(Cells 16 ltac:(lia))Send) (eq_trans(Cells 32 ltac:(lia))Recv)
(Lift sender A) (Lift recipient B) p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_ & _ & Keep).
refine(Keep a High _).
intros w y rv Hit Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ (path_code _ _ C0 _ _ Pro) _ _ Seen)as Cx.
assert(E:body=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(reached_trans _ _ _ _ _ _ Move Hit)as Read.
exact(returning_prologue_witness_separate input ctxt s0 k en w y rv a lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Exit)) Pro Read High Order Exit).
Qed.
End Qz2538.

Module Qz2539.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2536 Qz2538 Qz2432 Qz243b Qz2248 Qz1f41 Qz1f42 Qzd62 Qz1ca3 Qz3 Qz1bf Qze5 Qz248 Qzd8a Qz1192 Qz17 Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1175.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Section Paid.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition readable_paid_ready (h pre:S) ev:Prop:=
lookup_indexes pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
transaction_fields_after_record pre tx /\remaining_links pre tx /\readable_current_key h pre ev bs tx msg fence first.

Lemma readable_paid_missing input ctxt s0 k lower d out kb f (h pre t:S) r ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,out) ->lower<=clock out ->
reached frame_dispatch_call d(function_body f)h ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->frame_record ev ->active_child h ev ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
funds_transfer f h t r ev ->~readable_paid_ready h pre ev.
Proof.
intros D start U P Site Call Time Local K Mh Fr Eh (ws & item & L & _ & _ & _ & _ & _ & _ & Rows) Exec (_ & Carry & _)
(x & en & mid & value & u & target & _ & Ex & Path & Data & Addr & En & _ & Reach & _ & _ & _ & Gap & _)
(Ix & Order & Links & Key).
rewrite Exec in Ex;injection Ex as <-.
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo L
(Carry L Rows) Ix Order Links)as(Tables & J).
refine(readable_busy_impossible input ctxt s0 k lower d out en D U P Site Call Time (reached_trans _ _ _ _ _ _ Local Reach) Gap _).
refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Data En Addr _).
exact(readable_input_rows h pre u ev f target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first K Mh Fr Eh Path Tables J Key).
Qed.
End Paid.
End Qz2539.

Module Qz253a.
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
Import Qz1cb5 Qz2f9 Qz2a0 Qz1cba Qz1ef2 Qz1cc4 Qz2346 Qz2336 Qz3 Qz1 Qz250e Qz437 Qz436 Qz11fa Qz17 Qz946 Qz195 Qz2ff Qz60f Qz60 Qz7e Qz12f9 Qz50 Qzc2c Qza12 Qz2041 Qz1a3 Qz5 Qz67b Qzae9 Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Lemma cache_prefix_heap_only {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x hp ->heap_ptr_at y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame x y hp stop ws item Ready (proj1 Bounds) (Keys (strlit "ws") ltac:(discriminate)) D B _).
intros base len a R W;apply Keep.
pose proof(cache_regions_fit x hp ws item Low Ready base len R);unfold contained_word in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds (Keys (strlit "bs") ltac:(discriminate)) (Keys (strlit "ts") ltac:(discriminate)) D B _).
intros a Cell;apply Keep;exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem resident_getter_cache input ctxt s0 k lower sys s t ws item kb bs pl rows n bo arr tx log builder msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables Work Sponge Phase Block Addr Run Time.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(cache_frame_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(resident_paid_cache input ctxt s0 k sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key Tx Bs (Ad _ Addr) GE). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_ & _ & _ & hp & os & fs & warm & (H & A & Hi & BT & TF & FM & MF & FH & _) & _).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
exact(cache_prefix_heap_only b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Tb H Pt Al Span
(empty_globals b u (path_mapped _ _ _ _ Map Site) Empty) Dom By Keep).
Qed.
End Qz253a.

Module Qz253b.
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
Import Qz1cb5 Qz2f9 Qz2a0 Qz2346 Qz233e Qz1d6e Qz3 Qz1 Qz250e Qz437 Qz436 Qz1a85 Qzd57 Qz17 Qz946 Qz195 Qz2ff Qz60f Qz60 Qz7e Qz50 Qzc2c Qza12 Qz2041 Qz1a3 Qz5 Qzae9 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem resident_getter_rows input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qz1a3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) GE). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
exact(rows_heap_step b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After).
Qed.
End Qz253b.

Module Qz253c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qz1cb5 Qz1cd0 Qz1cce Qz21c2 Qz21c4 Qz1ef0 Qz1ef2 Qz1ef1 Qz1cc4 Qz22b1 Qz2186 Qz225b Qz247f Qz242d Qz253a Qz253b Qz244c Qz2480 Qz1d6e Qzdb Qz3 Qz1cad Qz436 Qz1a85 Qz46 Qz22 Qz11f8 Qzd57 Qz1192 Qz45b Qz1c9a Qzf1e Qzf23 Qz17 Qz19b1 Qzdfe Qz13a3 Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz1a3 Qz5 Qz1d6a Qz1d Qz13e9 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_self_rows input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
readable_key bs tx msg fence first h target ->transaction_fields_after_record h tx ->
witness_cache_after_workspaces start ws ->
let P:=fun s=>cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\
preserves_regions h s bs tx msg fence first /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(_ & _ & _ & J0 & Ix0 & _).
refine(selfbalance_fee_body body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & _ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Cc & Rows & Rec & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(regions_frame h x y _ _ _ _ _ F Rec)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx (Cc & Rows & Rec & J & Ix & a & b & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
split;[exact(rows_stack_step stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(regions_stack stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))))).
- intros en z v Site (mid & Fee & Eq) Key (Cc & Rows & Rec & J & Ix & a & b & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc)|].
split;[exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) Floor Before After target Kp Kb Key Rows)|].
destruct(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L) Floor target Kp Kb Key)as(Reg & High).
split;[exact(regions_compose h en z _ _ _ _ _ Rec Reg)|].
split;[exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get)as(I & Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame h en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory en=memory mid).
apply(proj2(proj2(stack_phrase_catalog_footprint balance_fee h mid ev rec 2%nat None eq_refl
(path_mapped _ _ _ _ M Root) Fr (proj1(proj1(proj1 J0))) Fee Logic.I))).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(created_key_regions h en bs tx msg fence first target Rec TK)as KeyE.
destruct(created_key_reads en bs tx msg fence first target KeyE (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_setter_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia) Get)
as(Iz & Linked & _ & Protected & Pass & Marks & Words).
pose proof(protected_chain en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split;[exact(resident_getter_cache input ctxt s0 k lower sys en z ws item kb bs pl rows n bo arr tx log builder msg fence first target v
D M Sys Visit U V Cc Work Floor Kp Kb Key Get ltac:(lia))|].
split;[exact(resident_getter_rows input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v
D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(regions_compose h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qz253c.

Module Qz253d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz21c2 Qz21c4 Qz1ef2 Qz21a1 Qz1cc4 Qz253c Qz242d Qz1ef3 Qz1d6e Qzdb Qz3 Qz436 Qz1a85 Qz1bf Qz22 Qzd57 Qz45b Qz1c9a Qzf1e Qz17 Qzdfe Qz13a3 Qz11d3 Qz2ff Qz60f Qzef9 Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz1175.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_self_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
readable_key bs tx msg fence first s target ->transaction_fields_after_record s tx ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
witness_cache_after_workspaces start ws ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Work Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys (function_body guestFn_op_selfbalance)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_selfbalance,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
assert(RegH:preserves_regions s h bs tx msg fence first).
{ refine(regions_frame s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros;unfold gas_cell;now rewrite Mem. }
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Cache.
assert(Id:preserves_regions h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(readable_self_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb
D Sys Site U V Time Floor Order Before After N Lim Ch Th (readable_key_regions bs tx msg fence first s h target RegH TK) FieldsH Work
(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh))))))) Run Good)as(Cy & By & _ & Jy & _).
exact(conj(proj1(proj1(proj1 Jy)))(conj Cy By)). }
split.
- refine(simple_cache main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first (or_introl eq_refl) At Fetch Ms Fr Lo Gap _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & C0 & _);exact(conj A C0).
- refine(simple_rows_dispatch main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items (or_introl eq_refl) At Fetch Ms N Lo Before After _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & _ & B);exact(conj B A).
Qed.
End Qz253d.

Module Qz253e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21c2 Qz1cc4 Qz21e4 Qz21c5 Qz1f53 Qz2247 Qz21b1 Qz21b3 Qz2316 Qz2089 Qz223c Qz2430 Qz253d Qz2456 Qz247e Qz22ed Qz2482 Qz1f41 Qzd62 Qz1bf6 Qz3 Qz2da Qz1403 Qz1b19 Qz436 Qz1a85 Qz2016 Qz1f52 Qz1bf Qz46 Qz1b09 Qzd8a Qz1ba9 Qzd57 Qz1bed Qz1c9a Qzf1e Qz13a3 Qz11d3 Qz1b00 Qz60f Qz7e Qz1b90 Qz1a3 Qzf0b Qz5 Qz1d Qz1175.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_log_self input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb root stack ev rec tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
scratchStart<=w2n rec ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s -> log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
N X C Lo Ix L Fetch Call Saved ((Res & Pack) & NoOverlap & Capacity).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1 X))as(Ev & Cur & _).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(saved_copy_clear ev rec a \/copy_clear ev rec a) ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->
call_records s t tx msg /\bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _ (or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(reserved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _ (or_intror Clear0) Hand0 Cell0)as(_ & (((Et & _) & _) & _) & _).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
preserves_regions s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp x (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(W x (or_intror(conj Cls(conj Unt(conj Rx Skip)))) Hand Cell))). }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:preserves_regions s t bs tx msg fence first).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj1(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
assert(Both:forall items,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items).
{ intros items Rows;exact(readable_self_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo items ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix Rows Fetch Call). }
pose proof(proj1(Both L0 LiveRows))as Ct.
split;[split|split].
4:{ exact(capacity_headers s t ev rec Ev Id Capacity Fr Full (fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev Ev q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev Ev q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev Ev))as(items & Rows & Apart).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(proj2(Both items Rows)).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Ct) Cache)as(Ew & Eq);subst w q.
apply(NoOverlap ev Ev);exists ws,item,b,len,c,z;exact(conj (proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qz253e.

Module Qz253f.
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
Import list.
Import pan_commonProps.
Import Qz1cba Qz21b1 Qz21b0 Qz20fc Qz1f4f Qz1f39 Qz1f52 Qz1b90 Qzf0b Qz9fd Qz162.
Open Scope N_scope.
Import ListNotations.

Lemma allocated_packet_ranges {F}(s:state 64 F)bs tx msg fence first ev rec tail hp:
heap_ptr_at s hp ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
forall b len,packet_allocations s ev b len ->
w2n msg+176<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros Ptr (owns & R & Del) Log b len P.
assert(Bounds:forall X,runtime_tables_owning s bs tx msg fence first X ->X b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros X (h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) I.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact(Fit b len I). }
destruct P as[D|(l & c & Slot & Data & Size & Small & Low & ->)].
- destruct(Del ev rec (or_introl eq_refl) b len D)as(I & Above).
exact(conj Above(Bounds owns R I)).
- destruct(Log l b c Slot Data Size Small Low)as(Above & X & T & I).
exact(conj Above(Bounds X T I)).
Qed.

Lemma cache_carry_packet {F}(s t:state 64 F)bs pl tx msg fence first ev rec tail hp ws item next:
heap_ptr_at s hp ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
live_cache s ws item ->cache_locations pl bs msg item ->~parked_cache_overlap s ev msg ->
cache_carry hp item next ->live_cache t ws next ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
~parked_cache_overlap t ev msg.
Proof.
intros H Chain Log Old Loc Clear Carry New Back.
pose proof(allocated_packet_ranges s bs tx msg fence first ev rec tail hp H Chain Log)as Bounds.
pose proof Chain as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
assert(Away:apart_from(packet_allocations s ev)item).
{ intros b len c k P Seg.
pose proof(proj1(Bounds b len P))as Low.
destruct(Loc c k Seg)as[(_ & End)|High];[right;lia|].
apply NNPP;intro Bad;apply Clear;exists ws,item,b,len,c,k;auto 8. }
pose proof(Carry _ Away(fun b len P=>proj2(Bounds b len P)))as Kept.
intros(w & q & b & len & c & k & Other & Alloc & Seg & _ & _ & Bad).
destruct(live_cache_unique t ws next w q New Other)as(_ & ->).
exact(Bad(Kept b len c k (Back b len Alloc) Seg)).
Qed.
End Qz253f.

Module Qz2540.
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
Import list.
Import pan_commonProps.
Import Qz1f1b Qz1ef2 Qz1cc4 Qz1efd Qz1f40 Qz1efc Qz20fd Qz1a55 Qz20fc Qz2105 Qz248f Qz2495 Qz2490 Qz1a6b Qz1f39 Qz1d6e Qz1f1f Qz1f22 Qz1f0f Qz1f21 Qz1cc2 Qz1f2c Qz1cc0 Qzd62 Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1710 Qz436 Qz1a85 Qz1688 Qzd57 Qzea5 Qz17 Qzdfe Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz170f Qz162 Qz1830 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem readable_storage_placed_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n pl+64<=w2n ws ->88<=w2n pl ->cache_placed c ws bs ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
cache_placed mid ws bs /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R PW Base Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
pose proof(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc))as Rz.
pose proof(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rz)as Rx.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- apply(cache_placed_slab c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a La U;rewrite(storage_mark_slab head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx (bind_same _ _ _) Mark a ltac:(lia) U).
change(memory z1 a=memory c1 a);apply U1;left;lia.
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(readable_block_frame z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx (bind_same _ _ _) Mark).
Qed.

Theorem readable_get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
readable_block c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->
cache_placed c ws bs ->cache_locations pl bs msg item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
forall base:word 64,(forall x,reached read_storage_body c after_storage_mark x ->
exists h,heap_ptr_at x h /\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(readable_storage_placed_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
PW ltac:(lia) Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & Lmid & EndRun & Close & Pm & A & Km & Cm & Gm & Rm).
pose proof(lreach_reached _ _ _ _ Lmid)as Mid.
destruct(storage_read_split read_storage_body c mid last addr v Mid (proj1(path_mapped _ _ _ _ M Mid)) A EndRun)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- pose proof(eq_trans Close Frame)as E.
split;[exact(cache_placed_eq mid t ws bs E Pm)|].
exists item;exact(conj(cache_frame_eq mid t ws item kb bs pl rows n bo arr tx log builder msg fence first E Cm)(conj Sep(conj Loc (fun _ _ _ A _=>A)))).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(readable_storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (readable_block_frame mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory mid ptr).
{ intros ptr L H;rewrite (f_equal (@memory 64 _) Next:memory before=memory marked), (Slab ptr L H).
rewrite (f_equal (@memory 64 _) Entry:memory mark=memory mid);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
pose proof(cache_placed_slab mid before ws bs item kb pl rows n bo arr tx log builder msg fence first Cm Pm
(fun a L H=>Keep a ltac:(lia) H))as Pb.
destruct(storage_cache_placed_post input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nib) (NibOrder nib Nib) Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd & next & Cn & Sn & Locations & Carry).
pose proof(eq_trans Close Exit)as E.
split;[exact(cache_placed_eq done_ t ws bs E Pd)|].
exists next;refine(conj(cache_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first E Cn)(conj Sn(conj Locations _))).
intros base BoundAt X Apart Bounds.
destruct(BoundAt before AtWitness)as(h & Ptr & LowH).
apply(Carry h Ptr X Apart).
intros b len I;specialize(Bounds b len I);lia.
Qed.
End Qz2540.

Module Qz2541.
Import Qzea5 Qz1aa2 Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qzedd Qzed7 Qz464 Qz1cb6 Qz1eed Qz1ef2 Qz1ef1 Qz1cc4 Qz1efd Qz1f40 Qz2292 Qz1d80 Qz1d7c Qz1d6f Qz20fd Qz1f11 Qz1a55 Qz1a48 Qz20fc Qz248f Qz2540 Qz2494 Qz2497 Qz1a6b Qz1ef3 Qz1f12 Qz1f15 Qz1eea Qz1f39 Qz1d99 Qz1f1e Qz2107 Qz1d6e Qz1f1f Qz1d95 Qz1f34 Qz1ee9 Qz1da0 Qz1da1 Qz1d9f Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz2a5 Qz1 Qz160b Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qzd57 Qz160d Qz45b Qzf1e Qz17 Qz946 Qzdfe Qz1bdc Qz944 Qz2ff Qz60f Qz945 Qzef9 Qz19d Qz996 Qz31f Qz7e Qz9ff Qz12f9 Qz51 Qz1950 Qz1a3 Qz160c Qz5 Qz100d Qze5f Qz1d Qz13e9 Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Import Qz1403.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem readable_sload_placed_read input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep PW Placed Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(T:has_word x(strlit "target")target).
{ destruct Slot as[Safe|(Top & Away)].
- exact(sload_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pc.
destruct(readable_get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep K88 ltac:(lia) PW Pc Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Carry).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase;apply(Carry base).
intros u Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sload_witness_floor h u base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem readable_sload_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\R t /\bank_words h t ev rec /\
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib PW Ph Loc Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (y:state 64 HostMemory) row=>cache_prefix y ws row kb bs pl rows n bo arr tx log builder msg fence first).
set(LiveCache:=fun y=>cache_placed y ws bs /\exists row,C y row /\
storage_cache_gap bs pl bo tx log msg fence items row /\cache_locations pl bs msg row /\
(forall base,heap_ptr_at h base ->cache_carry base cache row)).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte ((Px & row & Cx & Sx) & Gx & Rx).
split.
{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;now rewrite(f_equal fst Eq:memory y=memory x).
- exists row;split;[|exact Sx].
apply(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption.
+ intros;now rewrite(f_equal snd Eq:globals y=globals x).
+ now rewrite(f_equal snd Eq:globals y=globals x).
+ intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1(proj2 Post))(conj(proj2(proj2 Post))(conj Bank(proj1 Post)))). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj (conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ A _=>A)))))) (conj Gh Rh)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (LiveX & Gx & Rx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
split.
{ destruct LiveX as(Px & row & Cx & Sx).
split.
- apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply LowW;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x z _ _ Dom Byte LowW Cx).
+ intros k' I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx (arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Dom Byte (conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split.
exact(readable_sload_placed_read input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep PW Ph Loc Gh Rh Visit Here En Body ltac:(lia)).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
exact(proj2(readable_sload_get_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Here En Body ltac:(lia))).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(readable_sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply W;lia || assumption.
Qed.

Theorem readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->(installed_key_before start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
(target_slot_safe ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->readable_block s bs target ->
witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G t /\startup_stack t ev rec /\
floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
(* Delay the frame application until the complete dispatch supplies ws. *)
set(Post:=cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun x:state 64 HostMemory.HostMemory=> G x /\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post)).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W (Gx & H);split.
{ destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & (Gt & Qt) & St);exact(conj Gt(conj St(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))))). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sload)h)in Body.
change(evaluate(function_body guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(readable_sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After O BA LowFloor (fun q u L=>Sk q u(lreach_reached _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _ (lreach_reached _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(cache_prefix_reads _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq x (set_locals ls(dec_clock x)) ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
destruct(readable_sload_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(readable_block_frame s h bs target Eq Account) Ch Sep OriginHead PW (cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh Gap Stack Frames Eval Good End)
as(Gy & Ry & Bank & Py & next & Cy & Sn & Locations & Carry).
split;[exact Ry|split;[split;[exact Gy|]|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End Qz2541.

Module Qz2542.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz21c2 Qz253f Qz1f53 Qz2247 Qz21b3 Qz1d7c Qz2089 Qz223c Qz1a55 Qz248f Qz2430 Qz2541 Qz2497 Qz1f58 Qz20cd Qz22bd Qz22be Qz1f1f Qz1f41 Qzd62 Qz3 Qz160b Qz1b19 Qz436 Qz191e Qz2016 Qz1f52 Qzd91 Qz1bf Qzd8a Qzd57 Qz1ad0 Qz17 Qz13a3 Qz1b00 Qz60f Qz7e Qz1b90 Qzf0b Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem readable_sload_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target ((Res & Pack) & Clear & Capacity) Layout.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(readable_sload_dispatch_reservations input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call)as KeptRegions.
assert(Transfer:preserves_regions s t bs tx msg fence first).
{ intros X0 R0;exists X0;split;[exact(KeptRegions X0 R0)|auto]. }
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(_ & _ & RowsT & Pt & next & Ct & GapT & LocT & Carry).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)
as((((Et & _) & _) & _) & _).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & SmallC & High & Eq)].
- destruct C as(owns & Rt & DelOwned);exists owns;exact(conj Rt(proj1(DelOwned ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z SmallC High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & SmallC & High & Eq)].
+ destruct C as(other & Ro & DelOwned);exact(proj2(DelOwned ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z SmallC High)).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact RowsT.
+ intros r I region len c z Alloc Seg;exact(Safe r (proj2(Both r I)) region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.
End Qz2542.

Module Qz2543.
Import Qz1a4b Qz1a4a Qz1a49 Qz436.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qzd6b Qz2a0 Qz1a45 Qz2117 Qz214c Qz1eff Qz2116 Qz1a55 Qz1a6b Qz2127 Qz2122 Qz214e Qz1a67 Qz1a5b Qz2151 Qzd59 Qzd62 Qzdb Qz3 Qz2f5 Qz1 Qzd68 Qz1716 Qz1715 Qz1718 Qz1721 Qz16f4 Qz1a85 Qz46 Qz99a Qzd57 Qz1614 Qz11fa Qz17 Qz15d4 Qz15fb Qz2ff Qzd63 Qz60 Qz7e Qz50 Qzefa Qz1a5a Qz1609 Qz15f0 Qz15f7 Qz15ee Qz11a1 Qzdea Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1612 Qz1605 Qz15db Qz6b0 Qz162 Qze55 Qze1d Qz1787 Qz4b.
Import Qz1a77 Qz1a78 Qz22a7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import ListNotations.
Lemma storage_widen_query hp top r key:
read_query hp r key ->w2n hp<=w2n top ->read_query top r key.
Proof.
intros [High|R] H;[left;exact High|right;exact(widen_resident_read_key hp top r key R H)].
Qed.

Theorem query_outer_jset {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->heap_ptr_at s hp ->truncate_row s hp outer ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n log+journal_bytes<=w2n(table_address outer) ->read_query hp outer key ->
gas_cell s tx 32=Word(table_address outer) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Far Early Slot J Cap T K V Run.
pose proof(proj1(proj1 P))as(h & _ & _ & _ & Ptr & _ & Lim & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
pose proof(w2n_lt hp)as Dim.
destruct(typed_jset_writer_frame _ s s t hp log outer key value ret Row M H Lim ltac:(lia) J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=heap_next hp(n2w(table_bytes outer)))in *.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Se:gas_cell en tx 32=Word(table_address outer)).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia]. }
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:truncate_row en top outer).
{ apply(truncate_row_raise_bound en hp top outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Row De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp outer b len Row Seg).
pose proof(journal_before_linked_row s hp log outer Row Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Q:query_tx_key en(table_address outer)key).
{ exists top,outer;split;[exact Hen|split;[reflexivity|split;[exact R|]]].
exact(storage_widen_query hp top outer key Early (proj1 Span)). }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(beacon_query_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 32 20 24 8)(table_address outer)key value rv (path_mapped _ _ _ _ M At) Pen
ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate) Se Q Te Ke Ve Ev).
Qed.
Theorem query_storage_miss {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp target kb registry key:
let P:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->P s ->transaction_storage_directory s tx hp log kb target registry ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
read_query hp target key ->has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
evaluate(storage_write_miss,s)=(None,t) ->P t.
Proof.
intros P M (Pair & Orders) (_ & (_ & Slot) & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _) PL Before After Bo Arr FloorLo Early T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Pen:P en).
{ split.
- refine(beacon_journal_transfer s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp h
M Pair H He A ltac:(lia) Before After ltac:(lia) FloorLo _ _ _ _ _ Dom Byte (fun a Bound _=>Old a Bound)).
+ left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity.
+ rewrite Gl;apply(ctor_globals s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(ctor_globals s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(ctor_catalog_keys s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ intros [];rewrite Gl;apply(ctor_catalog_keys s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc|cbn;tauto|exact M|exact Alloc].
- exact(driver_orders_low head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H Old (proj1 Pair) Orders). }
pose proof(proj1 Pair)as(u & _ & _ & _ & Pu & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(eq_trans(eq_sym H)Pu)as Eq;injection Eq as <-.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
refine(query_outer_jset head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h target key hp rv
Me Pen He Re PL Before After Bo Arr FloorLo Far (storage_widen_query hp h target key Early ltac:(lia)) _ _ _ Tab Key Val Ev).
- unfold gas_cell;rewrite Old;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.

Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.

Theorem query_selected_state {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=lo ->read_query hp outer target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M Gs (prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice) PL BLog After Bo Arr FloorLo Above Low Addr K Table Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).

set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(match Low with
| or_intror Q => outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro
(or_intror Q) Table Addr Group Diff Bounds Log Sel
| or_introl Hi => scratch_outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro
(proj1 Hi) (proj2 Hi) Table Addr Group Diff Bounds Log Sel
end)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Checked;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
pose proof(query_storage_miss head s u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer kb registry target
M Gs Live PL BLog After Bo Arr FloorLo Low Table Addr Sel)as GuState.
assert(Ex:inner_extended u bs pl rows n bo arr tx log builder msg fence first (src::items)).
{ refine(extended_after_write s u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm h (src::items)(row::rest)
Lay BLog After PtrU Keep _ _ _).
+ apply(group_sub u h owns(src::row::(items++rest)));[|exact Gu].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
}
destruct(runtime_tables_with_packet u bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 GuState)))as(h' & os & fs & ws & Lu).
pose proof(proj1 Lu)as Hu;pose proof(eq_trans(eq_sym PtrU)Hu)as Eq;injection Eq as <-.
pose proof(proj2(inner_extended_sep u bs pl rows n bo arr tx log builder msg fence first _ src Ex (or_introl eq_refl) h os fs ws Lu))as Sep.
pose proof Lay as(_ & _ & _ & _ & _ & _ & End & Bound & _).
exact(beacon_value_publication head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h os fs ws src kb ret
(mapped_preserved _ _ _ _ Sel M) GuState PtrU Ready PL BLog After Bo Arr FloorLo ltac:(rewrite New;lia) Lu Sep
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
pose proof(proj2(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first items r Ext Iq hp old fresh warm Lay))as Sep.
pose proof(PF (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as Bound.
pose proof(runtime_lookup_layout_frame s u bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay H Al
(conj(N.le_refl _)Fit) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Lu.
exact(beacon_value_publication head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm r kb ret
M (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s u eq_refl Gs)
H (truncate_row_frame s u hp r eq_refl Tr) PL BLog After Bo Arr FloorLo ltac:(lia) Lu Sep J Cap T Ku Tail).
Qed.

Theorem resident_selected_state {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=lo ->resident_read_key hp outer target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M Gs Rows Sel PL BLog After Bo Arr FloorLo Above Low.
exact(query_selected_state head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Sel PL BLog After Bo Arr FloorLo Above (or_intror Low)).
Qed.
End Qz2543.

Module Qz2544.
Import Qz9e3 Qz891.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1ef2 Qz1cc4 Qz22b1 Qz2543 Qz249f Qz1f40 Qz212b Qz1efc Qz20fd Qz1a55 Qz1a59 Qz2335 Qz233a Qz1a6b Qz215a Qz2122 Qz1d6e Qz1f1f Qz2110 Qz9b7 Qzd62 Qz3 Qz2f5 Qz1 Qz436 Qz1a85 Qz22 Qzd57 Qzea5 Qz186f Qz17 Qz946 Qz1aa8 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz115a Qz50 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz1605 Qz6b0 Qz162 Qz889 Qz1cb2 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem resident_placed_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz22.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz186f.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem created_placed_selection input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
created_key s bs tx msg fence first target ->read_indexes s bs tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed s ws bs ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\preserves_reservations s en bs tx msg fence first /\cache_placed en ws bs /\
cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Work Placed Cache Run Time.
pose proof(path_mapped _ _ _ _ Map (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
pose proof(preserve_reservations_frame s account bs tx msg fence first Entry)as Pre.
destruct(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target Pre Created)
(read_indexes_state_frame s account bs tx Entry Ix))as(Phase & Block).
destruct(resident_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:preserves_reservations s after bs tx msg fence first).
{ apply(preserve_reservations_trans s account after bs tx msg fence first (preserve_reservations_frame s account bs tx msg fence first Entry)).
exact(resident_reservations input ctxt s0 k account after v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
U P Read ltac:(lia) ltac:(lia) target Phase
Block Arg
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))). }
destruct(resident_placed_cache input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P Read ltac:(lia) Work ltac:(lia) target
Phase
Block Arg
(cache_frame_eq s account ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Entry Cache)
(cache_placed_eq s account ws bs Entry Placed))as(Pa & Ca).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(preserve_reservations_trans s after x bs tx msg fence first Save (preserve_reservations_frame after x bs tx msg fence first E))|].
split;[exact(cache_placed_eq after x ws bs E Pa)|].
split;[exact(cache_frame_eq after x ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first E Ca)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem created_storage_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed y ws bs ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\exists next,R z next /\cache_placed z ws bs /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first /\storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
destruct(created_placed_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Addr Arg Work Placed Cache Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Pe & Ce & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Save Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof(resident_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(sstore_cache_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>or_intror (or_intror Query)) Update Gf We)
as(_ & next & Wf & Pf & Cf & Gap).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(cache_placed_eq fin z ws bs Frame Pf)|].
split;[exact(cache_frame_eq fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qz2544.

Module Qz2545.
Import Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz22b1 Qz2543 Qz249f Qz1a55 Qz1a59 Qz24af Qz1d6e Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qz17 Qz60f Qz7e Qz115a Qzf0b Qz5 Qz9fd Qz1d Qz6b0 Qz162 Qz889 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem created_storage_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->created_key y bs tx msg fence first target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
runtime_tables_owning y bs tx msg fence first X ->(forall q,List.In q L ->apart_from X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_tables_owning z bs tx msg fence first X /\exists next,R z next /\(forall q,List.In q next ->apart_from X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(created_reserved_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Position Iy Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(created_key_row en bs tx msg fence first target (Build_record_table 32 20 24 8) hp outer
(created_key_keep y en bs tx msg fence first target Save Position) ltac:(cbn[tx_rows List.In];tauto) eq_refl
(proj2 Slot) Ptr (proj1 Ro))as Query.
pose proof(resident_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(sstore_reserved_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X
(Save X RY) Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>or_intror(or_intror Query)) Update Gf We)
as(RF & next & Wf & Apart).
split;[exact(preserve_reservations_frame fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qz2545.

Module Qz2546.
Import Qz1aa2 Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz1ef2 Qz1cc4 Qz1f40 Qz2292 Qz20fd Qz1a55 Qz20fc Qz248f Qz2540 Qz2499 Qz249a Qz1a6b Qz1f39 Qz2132 Qz2133 Qz213a Qz215e Qz1d6e Qz1f1f Qz109f Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem readable_sstore_placed_original input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz7e.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(readable_sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Slab & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Ph
(fun a L H=>Slab a ltac:(lia) H))as Pc.
destruct(readable_original_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(readable_block_frame x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep K88 ltac:(lia) PW Pc Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(Pz & next & Cz & GapZ & LocZ & Carry).
split;[exact Pz|exists next;split;[exact Cz|split;[exact GapZ|split;[exact LocZ|]]]].
intros base Hbase;apply(Carry base).
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.

Theorem readable_sstore_placed_reads input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
readable_block x bs target ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(readable_sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
destruct(readable_beacon_get_storage_original input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr (All _ _ Visit) Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep OriginHead InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(readable_original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(readable_block_frame u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof(readable_block_frame x z bs target (eq_sym Close) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
destruct(readable_get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(readable_block_frame z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ K88 ltac:(lia) PW (cache_placed_eq z c ws bs Close Pz) LocZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Second).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase X Clear FitX.
refine(Second base _ X (First base _ X Clear FitX) FitX).
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Original Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End Qz2546.

Module Qz2547.
Import Qz1aa2.
Import Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz2147 Qz1ef2 Qz1ef1 Qz1cc4 Qz1efd Qz24a8 Qz24a2 Qz22b1 Qz1f40 Qz2292 Qz1d6f Qz1efc Qz20fd Qz1a55 Qz20fc Qz248f Qz24a0 Qz2546 Qz1a6b Qz1f15 Qz1f39 Qz2135 Qz214a Qz2136 Qz2139 Qz1d6e Qz1f1f Qz1f1c Qz1f42 Qz2165 Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz115a Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem created_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
created_key h bs tx msg fence first target ->remaining_links h tx ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx /\
cache_placed x0 ws bs /\exists next,
cache_prefix x0 ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun u:state 64 HostMemory=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx /\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix & Px & row & Cx & Sx).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj (read_indexes_state_frame x y bs tx Eq Ix)
(conj (cache_placed_eq x y ws bs Eq Px) (ex_intro _ row(conj
(cache_frame_eq x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx) Sx)))))).
- intros x y Mx Op (Gx & Rx & Ix & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
2:{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z ->Inv z)
by(intros ((A & B) & F) Cz;exact(conj A(conj B(conj (F Ix) Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & L).
apply(Keep (conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)
as(Wz & _ & _ & _ & Cz).
split.
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ pose proof(created_before_current input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as Created.
assert(Kx:readable_block x bs target).
{ destruct(proj2(created_key_reads x bs tx msg fence first target Created Ix))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(created_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
Qed.
End Qz2547.

Module Qz2548.
Import Qz1aa2.
Import Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz214b Qz2485 Qz1ef2 Qz1cc4 Qz1efd Qz24a8 Qz249b Qz24a2 Qz22b1 Qz2544 Qz2545 Qz2547 Qz24a4 Qz1f40 Qz2292 Qz1d6f Qz1efc Qz20fd Qz1a55 Qz248f Qz24a0 Qz24a1 Qz1a59 Qz1a6b Qz1f15 Qz1f39 Qz2132 Qz2133 Qz2135 Qz214a Qz2136 Qz22a1 Qz2139 Qz2161 Qz1d6e Qz1f1f Qz1f1c Qz248b Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz115a Qz50 Qz1a3 Qz1a51 Qzf0b Qz5 Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem saved_before_current input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
created_key h bs tx msg fence first target ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
preserves_reservations h x bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Created Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(before_original_pending head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Visit Called)as Pre.
destruct(readable_saved_original_reservations input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh Visit Called Enter Read Tz)as(Tu & Step).
exact(preserve_reservations_trans h u x bs tx msg fence first (Pre Tu)
(preserve_reservations_trans u z x bs tx msg fence first Step (preserve_reservations_frame z x bs tx msg fence first Close))).
Qed.
Theorem created_reserved_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
created_key h bs tx msg fence first target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
runtime_tables_owning h bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
G t /\runtime_tables_owning t bs tx msg fence first X /\exists L,R t L /\(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(RO:=fun u:state 64 HostMemory.HostMemory=>runtime_tables_owning u bs tx msg fence first X).
set(Inv:=fun u=>G u /\RO u /\exists L,R u L /\(forall q,List.In q L ->apart_from X q)).
refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(conj RH(ex_intro _ items(conj Rh Away0)))) Run Good Time).
- intros x y Mx Op (Gx & RX & L & Rx & Ax).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx) Ax)].
destruct Op as(Gl & Dm & B & W).
refine(runtime_tables_heap_frame x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & RX & L & Rx & Ax) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->preserves_reservations x z bs tx msg fence first ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X RX)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(proj2(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
pose proof(saved_before_current input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as PreC.
pose proof(created_key_keep h x bs tx msg fence first target PreC Position)as Created.
apply Keep.
2:{ exact(proj2(created_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Position (fun _=>PreC) Gh Rh At Here En Body Bound Ix)). }
destruct(created_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(created_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
destruct(created_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Ph Loc Marks Gh Rh Ih Run Time At Here)as(_ & Pre).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(created_storage_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & _).
destruct(created_storage_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg
(preserve_reservations_frame x y bs tx msg fence first eq_refl X RX) Away0 Kpl Older Above Packet Body Bound)as(RZ & next & Wz & SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz2548.

Module Qz2549.
Import Qz1aa2 Qzea5.
Import Qz9e3 Qz891.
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

Import extra.
Import Qz214b Qz1ef2 Qz1cc4 Qz21e4 Qz2548 Qz22b1 Qz24ab Qz24ac Qz24a4 Qz1f40 Qz2292 Qz1d7c Qz1efc Qz20fd Qz210f Qz1a55 Qz248f Qz2499 Qz24a0 Qz249a Qz1a59 Qz1a6b Qz1ef3 Qz1f39 Qz2132 Qz2129 Qz2133 Qz228a Qz22a1 Qz2161 Qz213a Qz1f23 Qz22b7 Qz1d6e Qz1f1f Qz1cc1 Qz1f42 Qz2110 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f6 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qz1688 Qzd57 Qz160d Qzf1e Qz17 Qz1aab Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz1a3 Qz160c Qzf0b Qz5 Qz9fd Qz100d Qze5f Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
created_key s bs tx msg fence first target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
startup_stack t ev rec /\runtime_tables_owning t bs tx msg fence first X /\
exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0 Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q items ->apart_from X q)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX & AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Position)as Created.
destruct(proj2(created_key_reads h bs tx msg fence first target Created (read_indexes_state_frame s h bs tx Eq Reads)))
as(hq & item & Pq & Sq & Rq & Wq & Qr).
assert(BlockKey:readable_block h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Qr)))))).
destruct(created_reserved_exit input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep Created (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End
(preserve_reservations_frame s h bs tx msg fence first Eq X RX) Away0)
as(Gy & RY & L0 & Ry & Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top & _ & _ & _ & H & A & Lim & _).
refine(owning_heap_frame y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(readable_sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(readable_sstore_prelude h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(readable_original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(readable_original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(created_current_word input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(created_write_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Created PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as((Gx & Rx & Ix & _) & Pre).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(created_key_keep h c bs tx msg fence first target
(preserve_reservations_trans h x c bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx))
(preserve_reservations_frame x c bs tx msg fence first eq_refl)) Created)as Kc.
exact(created_set_storage_word input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib HandlerNib Kc (read_indexes_state_frame x c bs tx eq_refl Ix) Addr KeyArg Call Bound
(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En) Fr (startup_stack_frame_eq x c ev rec eq_refl Px) Sx BelowSp High).
Qed.
End Qz2549.

Module Qz254a.
Import Qz1aa2.
Import Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz214b Qz1ef2 Qz1ef1 Qz1cc4 Qz1efd Qz24a8 Qz24a2 Qz22b1 Qz2544 Qz2547 Qz24a4 Qz1f40 Qz2292 Qz1d6f Qz1efc Qz20fd Qz1a55 Qz20fc Qz248f Qz24a0 Qz2546 Qz1a59 Qz1a6b Qz1f15 Qz1f39 Qz2132 Qz2133 Qz2135 Qz214a Qz2136 Qz22a1 Qz2139 Qz2161 Qz1d6e Qz1f1f Qz1f1c Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem created_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
created_key h bs tx msg fence first target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\exists L,R t L /\cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (u:state 64 HostMemory) L=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\exists L,R u L /\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Good Time).
- intros x y Mx Op (Gx & L & Rx & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+ exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & L & Rx & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z items ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+ apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
+ apply W;right;lia.
+ apply W;left;destruct Order;lia. }

+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
pose proof(created_before_current input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as Created.
assert(Kx:readable_block x bs target).
{ destruct(proj2(created_key_reads x bs tx msg fence first target Created Ix))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(created_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(created_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
destruct(created_write_records input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Ph Loc Marks Gh Rh Ih Run Time At Here)as(_ & Pre).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(created_storage_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) (created_key_keep h y bs tx msg fence first target (preserve_reservations_trans h x y bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (preserve_reservations_frame x y bs tx msg fence first eq_refl)) Position) Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & next & Wz & Pz & Cz & Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz254a.

Module Qz254b.
Import Qz1aa2 Qzea5.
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

Import extra.
Import Qz214b Qz1cb6 Qz1ef2 Qz1ef1 Qz1cc4 Qz21e4 Qz22b1 Qz24ab Qz254a Qz24ac Qz24a4 Qz1f40 Qz2292 Qz1d7c Qz1efc Qz20fd Qz210f Qz1a55 Qz20fc Qz248f Qz2499 Qz24a0 Qz249a Qz1a59 Qz1a6b Qz1ef3 Qz1f39 Qz2132 Qz2129 Qz2133 Qz228a Qz22a1 Qz2161 Qz213a Qz1f23 Qz22b7 Qz1d6e Qz1f1f Qz1cc1 Qz1f42 Qz2110 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f6 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qz1688 Qzd57 Qz160d Qzf1e Qz17 Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz1a3 Qz160c Qz5 Qz100d Qze5f Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
created_key s bs tx msg fence first target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
G t /\startup_stack t ev rec /\exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=> G x /\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items)).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W (Gx & H);split.
{ destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & (Gt & Qt)) & St).
split;[exact Gt|split;[exact St|]].
exists L;exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Position)as Created.
destruct(proj2(created_key_reads h bs tx msg fence first target Created (read_indexes_state_frame s h bs tx Eq Reads)))
as(hq & item & Pq & Sq & Rq & Wq & Qr).
assert(BlockKey:readable_block h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Qr)))))).
destruct(created_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep Created (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End)
as(Gy & L0 & Ry & Py & next & Cy & Sn & Locations & Carry).
split.
{ exists L0;split;[exact Ry|split;[exact Gy|]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(readable_sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(readable_sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(readable_original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(readable_original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(created_current_word input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(created_write_records input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Created PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as((Gx & Rx & Ix & _) & Pre).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(created_key_keep h c bs tx msg fence first target
(preserve_reservations_trans h x c bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx))
(preserve_reservations_frame x c bs tx msg fence first eq_refl)) Created)as Kc.
exact(created_set_storage_word input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Kc (read_indexes_state_frame x c bs tx eq_refl Ix) Addr KeyArg Call Bound
(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En) Fr (startup_stack_frame_eq x c ev rec eq_refl Px) Sx BelowSp High).
Qed.
End Qz254b.

Module Qz254c.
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
Import list.
Import pan_commonProps.
Import Qz1f4f Qz1f52 Qz18bb Qz1b90 Qz1553 Qz1a58 Qzf0b Qz162.
Open Scope N_scope.
Import ListNotations.

(* The owner predicate can depend on the allocation. Reconcile all
   witnesses by the row bindings before collecting the reservations. *)
Lemma collect_reservations {F}(s:state 64 F)bs tx msg fence first owns (X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,X b len ->exists Y,runtime_tables_owning s bs tx msg fence first Y /\Y b len) ->
runtime_tables_owning s bs tx msg fence first X.
Proof.
intros Seed Each.
apply(runtime_table_restriction s bs tx msg fence first (fun b len=>owns b len \/X b len) X (fun _ _ I=>or_intror I)).
apply(runtime_tables_extend s bs tx msg fence first owns X Seed).
- intros hp old fresh warm P L1 L2 L3 Gr r I b len c k Part Seg.
destruct(Each b len Part)as(Y & (h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _) & Member).
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst os fs ws.
exact(proj2(proj1 G r I)b len c k Member Seg).
- intros b len Part.
destruct(Each b len Part)as(Y & (h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & Member).
destruct(Bounds b len Member)as(L & K & End);split;[exact L|split;[exact K|]].
intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact End.
Qed.

Lemma reserve_active_packet {F}(s:state 64 F)bs tx msg fence first ev rec tail:
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first (packet_allocations s ev).
Proof.
intros(owns & R & Del) Log.
apply(collect_reservations s bs tx msg fence first owns _ R).
intros b len [D|(l & c & Slot & Data & Size & Small & Low & ->)].
- exists owns;exact(conj R(proj1(Del ev rec (or_introl eq_refl) b len D))).
- exact(proj2(Log l b c Slot Data Size Small Low)).
Qed.
End Qz254c.

Module Qz254d.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz253f Qz24a7 Qz2549 Qz254b Qz24ac Qz1f53 Qz2247 Qz21b3 Qz2316 Qz1d7c Qz2089 Qz223c Qz1a55 Qz248f Qz254c Qz1f58 Qz228a Qz1f1f Qz1f41 Qz1f42 Qzd62 Qz1bf6 Qz3 Qz160b Qz1b19 Qz436 Qz191e Qz2016 Qz1f52 Qzd91 Qz1bf Qz46 Qz1b09 Qzd8a Qzd57 Qz1ad0 Qz17 Qz13a3 Qz1b00 Qz60f Qz7e Qz115a Qz1b90 Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem created_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->created_target s ev bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof Target as(pm0 & addr0 & P0 & C0 & K0 & Linit).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))
as(cm & target & Ptr & Cell & SlotSafe & Account).
rewrite Ptr in P0;injection P0 as <-;rewrite Cell in C0;injection C0 as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(proj2(created_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(active_cell_shape_hp s ev rec hp _ (full_pair s ev rec Full) Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(allocated_packet_ranges s bs tx msg fence first ev rec tail hp Hp C (Res ev E) _ _ Old))|].
exists(packet_allocations s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae);destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.
End Qz254d.

Module Qz254e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz2121 Qz22a7 Qz1 Qzd57 Qz17 Qz1609 Qzd6c Qz5 Qz67b Qz9fd Qz1605 Qz162 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Definition mixed_query {F}(s:state 64 F) hp r key :=
storage_query_at s hp r key \/ (w2n heap_limit<=w2n key /\w2n key+table_bytes r<=dimword 64).

Theorem mixed_miss_group {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->has_word s(strlit "key")valuekey ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.

destruct Q as[Q|[High End]].
- exact(miss_group s t hp log target key valuekey ret owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run).
- exact(scratch_miss_group s t hp log target key valuekey ret owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log KV Guard Run).
Qed.
End Qz254e.

Module Qz254f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qz2158 Qz1cb6 Qz1eef Qz1cc4 Qz1f40 Qz2119 Qz2120 Qz254e Qz2127 Qz2126 Qz2122 Qz1f1f Qz2157 Qz2f5 Qz1 Qz1715 Qz1718 Qz1721 Qz1a85 Qz46 Qzd57 Qz1611 Qz260 Qz17 Qzefa Qzdea Qzd6c Qz5 Qz9fd Qz1605 Qz179e Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem mixed_selected_cache {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret ws item:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists next,(inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item) /\
(forall r,List.In r items ->exists q,List.In q next /\table_address q=table_address r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\table_address q=hp).
Proof.
intros Cache Placed Gap RMt M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(write_cache_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb Cache Placed Gap Ext Lay)as(Gr & Bounds).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & BE & _).
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))
by exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (storage_selection_and_write,s) (proj1 M) eq_refl _ _ Run).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (src::items)(row::rest)
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia) BLog After Pt Keep _ _ _).
+ apply(group_sub t stop owns(src::row::(items++rest)));[|exact Gt].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (row::rest) active
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia) BLog After Pt Keep Gt _ _).
* intros m Im;exists m;auto.
* intros a m [<-|Ia] Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(remove_spec _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(table_address a=table_address r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply remove_spec;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(hit_ordered s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I))))) Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After) Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite frame_slot_offset in Two by(change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia);lia.
Qed.
End Qz254f.

Module Qz2550.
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
Import Qz254e Qz3 Qz1 Qz15de Qzf7d Qz15f9 Qze20 Qz15df Qzf7c Qz15e6 Qz15da Qz17 Qze39 Qzf7f Qz9f8 Qz5 Qz696 Qz9fd Qz15fa Qz162 Qz9f7 Qze1d Qz15e5 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem valued_set_high_key {F}(s t:state 64 F)hp r key w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let bits:=(n2w size*n2w 8)%w in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->owned_terminal_table s tab bits owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(Qze20.relocated_row r hp nodes order)) /\
owned_terminal_table t tab bits owns.
Proof.
intros a tab size bits (Ready & Shape) Heap Al Lim High KeyFit M T K V Own Owned Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:external_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qz9fd.table_stride r)key size).
{ split;[right;auto|apply(moved_query_regions tab (array_keys a) (array_nodes a) (array_order a) (array_capacity a) (Qz9fd.table_stride r) key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
split;[exact(public_set_high_key s t hp r key (Word w) ret (conj Ready Shape) Heap Al Lim High KeyFit M T K V Run)|].
pose proof(proj2 Q)as Sep.

destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{
exact(empty_set_terminals s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=array_capacity a).
pose proof(row_records s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- exact(growing_set_terminals s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(g_nongrowing_row_terminals s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as(_ & Out);exact Out.
Qed.

Theorem mixed_publish_registered_table {F}(s t:state 64 F)hp outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top row,(row=outer /\top=hp \/exists nodes order,row=relocated_row outer hp nodes order /\heap_ptr_at t top /\aligned 3 top) /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Ready H Al Fit Key M T K V Width (ns & next & N & End & Rows) Run.
assert(Old:owned_terminal_table s(table_address outer)bits(registered_storage_table(src::prior))).
{ exists ns,next;refine(conj N(conj End _));intros i v I Tag Val;destruct(Rows i v I Tag Val)as(r & In & Ptr & Wide);exists r;exact(conj(or_intror In)(conj Ptr Wide)). }
assert(New:registered_storage_table(src::prior)(table_address src))by(exists src;exact(conj(or_introl eq_refl)(conj eq_refl Width))).
destruct Key as[Key|[High EndKey]].
{ exact(publish_registered_table s t hp outer src prior key ret Ready H Al Fit Key M T K V Width
(ex_intro _ ns(ex_intro _ next(conj N(conj End Rows))))Run). }
destruct(valued_set_high_key s t hp outer key(table_address src)ret (registered_storage_table(src::prior))
Ready H Al Fit High EndKey M T K V New Old Run)as([R|(nodes & order & top & P & A & R)] & Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(indexed_values_of_terminals t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(indexed_values_of_terminals t top _ _ R Post).
Qed.
End Qz2550.

Module Qz2551.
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
Import Qz254e Qz22a7 Qz3 Qz1 Qzd57 Qz1601 Qz17 Qz15f0 Qz15ee Qzdea Qz5 Qz67b Qz9fd Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_journal_linked_table_frame {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->segment_apart b n log journal_bytes ->
apart_from(fun c len=>c=b /\len=n)outer ->contained_word b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away [Q|[High End]] M T K V Run.
- exact(journal_linked_table_frame s t hp log outer key value ret Row H Fit Bound J Cap Away Q M T K V Run).
- exact(scratch_journal_frame s t hp log outer key value ret Row H Fit Bound J Cap Away High End M T K V Run).
Qed.

Theorem mixed_journal_linked_table_peers {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->
truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(mixed_journal_linked_table_frame s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)
as(top & row & P & A & Size & Id & Width & Done & Sep & Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,instance_segments peer b n ->apart_from(fun c len=>c=b /\len=n)outer).
{ intros b n Seg c len d k [-> ->] D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(raise_row_bound t hp top peer);[|exact(proj1 Size)].
apply(truncate_row_segments s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n Seg)as(Low & Len & High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold segment_apart in *;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(row_segments_below s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End Qz2551.

Module Qz2552.
Import Parameters.
Import alignment.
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
Import Qz2550 Qz254e Qz2551 Qzdb Qz3 Qz1 Qz161 Qz46 Qz15e6 Qzd57 Qz1614 Qz15da Qzdd7 Qz1617 Qz17 Qz15d4 Qz15fb Qz2ff Qz7e Qz50 Qz163b Qz1618 Qz1633 Qz15f0 Qz15ee Qzd6c Qz5 Qz696 Qz67b Qz9fd Qz657 Qz1612 Qz1785 Qz15db Qz1603 Qz162 Qze55 Qze1d Qz1788 Qz1787 Qz135a Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_storage_pointer_keeps_older_region {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun c len=>c=log /\len=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")ptr ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_outer_publication,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(named_jset_run s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_journal_linked_table_frame en fin hp log outer key ptr rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(earlier_region_apart s hp outer b n Row Older)Cell).
- change(memory(state_frame en)x=memory s x);rewrite Entry;reflexivity.
Qed.

Theorem mixed_storage_miss_keeps_older_region {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(mixed_query s hp outer key) ->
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
assert(Q:mixed_query mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros base len c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(mixed_storage_pointer_keeps_older_region mid t next log outer hp key b n
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold contained_word in Cell;lia.
Qed.

Theorem mixed_publish_registered_journal_keys {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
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
assert(Q:mixed_query en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(mixed_publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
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

Theorem mixed_storage_miss_keeps_outer_keys {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
(mixed_query s hp outer addr) ->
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
assert(Q:mixed_query en top outer addr).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite(Seg(table_address outer)88);[exact Z|left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated & Fit' & Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(mixed_publish_registered_journal_keys en fin top log outer fresh rows addr n rv Re H ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) J Cap
(journal_before_linked_row s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V) FW
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia) N Pre Updates Ev)
as(q & target & Ptr & _ & _ & Id2 & Shape & _ & _ & Keys).
assert(E:heap_ptr_at fin next)by(change(heap_ptr_at(state_frame fin)next);rewrite <-Exit;exact Nt).
unfold heap_ptr_at in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
assert(Ident:target=row)by(exact(ready_instance_unique t next next target row(proj1(truncate_row_frame fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(retained_journal_keys(state_frame t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qz2552.

Module Qz2553.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import panProps.
Import Qz2a0 Qz254e Qz2116 Qz2123 Qz22a7 Qz211f Qzd59 Qz2f5 Qz1 Qz161 Qz99a Qzd57 Qz1614 Qz431 Qz1f07 Qz17 Qz7e Qz1633 Qz15f7 Qzd6c Qz5 Qz67b Qz9fd Qz1612 Qz1605 Qz15db Qz15fc Qz162 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_outer_group {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\root_known_empty t(table_address src) /\
has_word t(strlit "inner")(table_address src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.

destruct Q as[Q|[High End]].
- exact(outer_group s t hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run).
- exact(scratch_outer_group s t hp log target key owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log Run).
Qed.

Theorem mixed_miss_ordered {F}(s t:state 64 F)tx hp log buf r prior addr key ret:
88<=w2n log ->mapped s ->transaction_storage_directory s tx hp log buf r prior ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
mixed_query s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates storage_selection_and_write s log.
Proof.
intros Low M Dir T K Query KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached storage_selection_and_write s(update_body writer)x ->
reached storage_write_miss s(update_body writer)x \/ reached value_publication_tail u(update_body writer)x).
{ intros writer x At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- left;destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord _)|-_=>rewrite Guard in W;injection W as <- end.
exact D.
- assert(b=u)by congruence;subst b;right;exact Rest. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_ordered s u tx hp log buf r prior addr M Dir T K Sel)as((Sets & Dels) & Loc).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segment_bounds s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[r]).
{ split;[intros q [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log r R L))|intros q p [<-|[]][<-|[]];congruence]. }

destruct(mixed_outer_group s u hp log r addr P [] M H Base Al Fit J Cap R Query T K G
ltac:(intros q I;inversion I) ltac:(intros c len [-> ->];change journal_bytes with 16777216 in *;lia)
(conj eq_refl eq_refl) Sel)
as(top & row & src & Ptr & _ & Grow & _ & _ & Created & _ & Ready & _ & Name & _).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_ordered u t log top src key ret (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) ltac:(rewrite Created;lia) Tail)as(VS & VD).
split;intros x At.
- destruct(Route false x At)as[A|A];[exact(Sets x A)|exact(VS x A)].
- destruct(Route true x At)as[A|A];[exact(Dels x A)|exact(VD x A)].
Qed.
End Qz2553.

Module Qz2554.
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
Import Qzc2d Qz2550 Qz254e Qz2551 Qzdb Qz3 Qz1 Qz160f Qz161 Qz46 Qz15e6 Qzd57 Qz15da Qz183 Qz17 Qz15d4 Qz15fb Qz2ff Qz7e Qz50 Qzddf Qz684 Qz15f0 Qz15ee Qzdea Qzd6c Qz5 Qz696 Qz67b Qz9fd Qz657 Qz1604 Qz15db Qz162 Qze55 Qze1d Qz135a Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Permutation.
Import lemmas.
Theorem mixed_journal_publish_registered_table {F}(s t:state 64 F)hp log outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:mixed_query en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(mixed_publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)) /\indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.

Theorem mixed_registered_publication_frames_peer {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_journal_publish_registered_table en fin hp log outer src prior key rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve W
ltac:(change(owned_terminal_table(state_frame en)(table_address outer)bits(registered_storage_table prior));rewrite Entry;exact Owned)Body)
as(top & row & P & A & Size & Id & R & O & I).
destruct(mixed_journal_linked_table_frame en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & Width & Shape & Sep & Keep).
assert(Eq:target=row)by exact(ready_instance_unique fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,instance_segments src b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(row_segments_below s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n S)as(Low & Len & High).
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold segment_apart in *;lia.
- intros c len d size [-> ->] D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Linked:truncate_row t top src)by exact(raise_row_bound t hp top src(truncate_row_segments s t hp src Peer D B Words)(proj1 Size)).
assert(Z:root_known_empty t(table_address src)).
{ unfold root_known_empty,gas_cell in *;rewrite(Words(table_address src)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp src(table_address src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(truncate_row_frame fin t top row Exit R)_)))).
split;[change(owned_terminal_table(state_frame t)(table_address row)bits(registered_storage_table(src::prior)));rewrite Exit;exact O|].
split;[change(indexed_inner_values(state_frame t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log journal_bytes LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:apart_from(fun d k=>d=c /\k=len)row).
{ apply Sep;[pose proof(row_segments_below s hp src c len Peer Sseg);lia|].
intros d k y size [-> ->] Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold segment_apart in *;lia.
Qed.

Theorem mixed_registered_publication_frames_all {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(mixed_query s hp outer key) ->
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
assert(Q:mixed_query en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(mixed_registered_publication_frames_peer s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top & row & P & A & Size & Id & R & O & I & Width & Src & Z & Out & Pair).
destruct(mixed_journal_linked_table_peers en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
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

Theorem mixed_register_storage_miss_peers {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(mixed_query s hp outer key) ->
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
assert(Q:mixed_query mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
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
destruct(mixed_registered_publication_frames_all mid t next log outer src prior key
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
End Qz2554.

Module Qz2555.
Import Parameters.
Import alignment.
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
Import Qz2a0 Qz2120 Qz2552 Qz254e Qz2553 Qz2554 Qz2126 Qz2122 Qzd59 Qzdb Qz2f5 Qz1 Qz46 Qz15e6 Qzd57 Qz1614 Qz1611 Qz260 Qz1622 Qz1639 Qz183 Qz17 Qz191d Qzb06 Qz7e Qz1618 Qz15f1 Qz1633 Qz15f0 Qz1640 Qz1a3 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1612 Qz1613 Qz1605 Qz178c Qz178d Qz178e Qz15db Qz179e Qz179c Qz15fc Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_storage_miss_rollback_directory {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->mixed_query s hp outer addr ->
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
destruct(mixed_register_storage_miss_peers s t hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Owned Run)
as(top & row & src & Addr & Width & Pt & A & Grow & Id & R & O & I & W & Linked & Empty & Out & Inside & Sep & Name & Locals & Rest).
assert(Keep:forall x,contained_word tx 72 x ->memory t x=memory s x).
{ exact(mixed_storage_miss_keeps_older_region s t hp log outer addr P [] tx 72 Base Al G ltac:(intros c len [-> ->];lia)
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
+ exact(mixed_storage_miss_keeps_outer_keys s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+ exact(storage_miss_extends_inner_history s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix & Sl)|[E|(r & Ir & Eq & Size)]].
+ left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+ right;left;exact E.
+ right;right;exists r;split;[right;exact Ir|auto].
Qed.

Theorem mixed_storage_selection_miss_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->mixed_query s hp outer addr ->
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
destruct(mixed_storage_miss_rollback_directory s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query (Sub _ _ Rmiss) Sel)
as(fresh & FId & Width & Name & Nu & Room & (mid & row & srcs & Reg & Grow & Id & Du & Pu & Ku & Iu) & Hu).
assert(Fresh:registered_storage_table srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src & Ix & Addr & Size).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log outer R L))|intros r q [<-|[]][<-|[]];congruence]. }
destruct(mixed_register_storage_miss_peers s u hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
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

Theorem mixed_sstore_history {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count msg fence first owns target ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists last sources,FLOOKUP(globals t)journal_key=Some(ValWord last) /\w2n last<=journal_capacity /\
full_journal_directory t tx floor log kb address sources(w2n last) /\
journal_targets t log(w2n last)(known_journal_table t tx address sources) /\pointer_floor lo sources /\
((w2n last=w2n count+1 /\sources=registry) \/
(w2n last=w2n count+2 /\exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\sources=fresh::registry)).
Proof.
intros M Tables (N0 & Grow & Id & Live & Targets & Ptr & Keys & Inner & Low & Cover & Choice)
L After Older Buf Hp Addr K Table Query Run.
subst address.
assert(Inc:forall n:word 64,w2n n<journal_capacity ->w2n(n+n2w 1)%w=w2n n+1).
{ intros n I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;unfold journal_capacity in I;lia. }
assert(Weaken:forall rs n,full_journal_directory t tx hp log kb (table_address outer) rs n ->
full_journal_directory t tx floor log kb (table_address outer) rs n).
{ intros rs n (top & row & members & Eq & G & Rest).
exists top,row,members;exact(conj Eq(conj(N.le_trans _ _ _ Grow G)Rest)). }
pose proof Live as(_ & _ & _ & Al & _ & _ & _ & _ & (_ & _ & Each & _) & _).
destruct Choice as[Miss|(src & I & _ & Pair)].
- pose proof Tables as(top & _ & _ & _ & H & _ & _ & _ & Tx & Fst & Msg & Bound & _).
pose proof Live as(_ & _ & _ & _ & H0 & _).
unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
pose proof(mixed_miss_ordered s t tx hp log kb outer registry target kb ret L M Live Table Addr Q K Miss Run)as Updates.
destruct(mixed_storage_selection_miss_history s t bs tx hp log kb outer registry msg fence first owns count target kb ret
M Tables Live Targets Ptr Keys Inner N0 L ltac:(lia) Older (or_intror After) ltac:(lia) Table Addr Q K Miss Updates Run)
as(fresh & A & Width & C & Cap & Dir & Last).
exists ((count+n2w 1)+n2w 1)%w,(fresh::registry);split;[exact C|].
rewrite !Inc by (try rewrite Inc by lia;lia).
replace (w2n count+1+1)with(w2n count+2)by lia.
refine(conj Cap(conj(Weaken _ _ Dir)(conj Last(conj _ _)))).
+ apply pointer_floor_cons;[exact Low|now rewrite A].
+ right;split;[reflexivity|exists fresh;auto].
- destruct(Each src I)as(Tr & Earlier & Floor & _).
pose proof Live as(_ & _ & _ & _ & Ptr0 & Fit & J & Capacity & _).
pose proof(hit_ordered s t log hp src kb ret M Ptr0 Fit J Capacity Tr Pair K Floor Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count src kb ret M Live I Targets Ptr Keys Inner
N0 L ltac:(lia) (or_intror After) Pair K (earlier_storage_key_query s hp kb src Al Tr Earlier) Updates Run)
as(C & Cap & Dir & Last).
exists (count+n2w 1)%w,registry;split;[exact C|].
rewrite Inc by exact Cap.
refine(conj _(conj(Weaken _ _ Dir)(conj Last(conj Low _))));[lia|left;auto].
Qed.
End Qz2555.

Module Qz2556.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import Qz211d Qz2153 Qz254e Qz2551 Qzdb Qz3 Qz1 Qz161 Qz172a Qz171c Qz46 Qzd57 Qzdd7 Qz1617 Qz260 Qz17 Qz2ff Qz7e Qz50 Qzefa Qz1618 Qz17ac Qz15f7 Qz15ee Qz5 Qz67b Qz9fd Qz657 Qz1612 Qz162 Qze55 Qze1d Qz1797 Qz1787 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation js:=(function_body guestFn_jset).

Theorem mixed_jset_owners {F}(s t:state 64 F)hp tx log n target key val ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
owner_hist s tx log ->owner_separated s hp tx target ->
evaluate(js,s)=(Some(panSem.Return ret),t) ->owner_hist t tx log /\
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros M H Al Fit Low After Before J Cap Count Tr Q T K V Owners Sep Run.
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(journal_before_linked_row s hp log target Tr ltac:(lia))as Away.
pose proof(row_ordered_jset s log hp target M H Fit J Cap Tr T ltac:(lia))as U.
destruct(returning_jset_count s t hp log n _ ret M H Fit Bound J Cap Count T Run)as(Nt & Room).
destruct(typed_jset_writer_frame js s s t hp log target key val ret Tr M H Fit Bound J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & j & At & SetRun & Exit & _ & _ & _ & _ & _ & Span & _ & Names & _).
set(next:=heap_next hp(n2w(table_bytes target)))in *.
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(setter_keeps_frontier (w2n next)en fin _ (path_mapped _ _ _ _ M At)
ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
assert(Ht:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Exit;exact Pt).
destruct(mixed_journal_linked_table_frame s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(_top & _row & _ & _ & _ & _ & _ & _ & _ & Keep).
assert(Tx:apart_from(fun b len=>b=tx /\ len=72)target).
{ pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _).
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
intros b len c k [-> ->] Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia. }
destruct(mixed_journal_linked_table_peers s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(stop & row & Ps & _ & _ & _ & _ & _ & Peers).
unfold heap_ptr_at in Ps;rewrite Ht in Ps;injection Ps as <-.
assert(TxKeep:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Size;unfold gas_cell;rewrite(Keep tx 72);[reflexivity|lia|lia|lia|right;exact After|exact Tx|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact TxKeep].
intros endhp last Hp C off I.
unfold heap_ptr_at in Hp;rewrite Ht in Hp;injection Hp as <-.
rewrite Nt in C;injection C as <-.
destruct(Owners hp n H Count off I)as(peer & Slot & Ready & Gap & Hist).
exists peer;split.
- rewrite TxKeep;[exact Slot|cbn in I;intuition lia].
- split;[exact(proj1(Peers peer Ready Gap(Sep off peer I Slot Ready)))|split;[exact Gap|]].
pose proof(jset_returns_peer_keys js s s t hp log n ret target peer Tr M H Fit ltac:(lia)
J Cap Count T Ready Al Hist Low U M (reached_root _ _) Run)as Keys.
assert(Inc:w2n(n+n2w 1)%w=w2n n+1).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia. }
rewrite Inc;apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top peer peer(N.le_refl _)eq_refl);
[reflexivity|intros k Reg;exact(journal_key_region_grow next peer k top Reg More)|exact Keys].
Qed.
Theorem mixed_owner_jset_prefix {F}(s en fin t:state 64 F)hp top tx log n target key val ret:
heap_ptr_at s hp ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=journal_capacity ->
truncate_row s hp target ->mixed_query s hp target key ->
owner_hist s tx log ->owner_separated s hp tx target ->
mapped en ->heap_ptr_at en top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals en)journal_key=Some(ValWord n) ->
memaddrs en=memaddrs s ->be en=be s ->(forall a,w2n a+8<=w2n hp ->memory en a=memory s a) ->
has_word en(strlit "t")(table_address target) ->has_word en(strlit "key")key ->has_word en(strlit "value")val ->
evaluate(js,en)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->owner_hist t tx log /\
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros H Low After Before Count Room Tr Q Owners Sep M P A Grow J Cap N D B Old T K V Run Exit.
assert(Row:forall r,truncate_row s hp r ->truncate_row en top r).
{ intros r R;apply(raise_row_bound en hp top r);[apply(truncate_row_segments s en hp r R D B)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp r b len R Seg);unfold contained_word in W;lia. }
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Tx:forall o,o+8<=72 ->gas_cell en tx o=gas_cell s tx o).
{ intros o Bound;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(O:owner_hist en tx log).
{ apply(owner_hist_keep_c s en tx log hp n top n H Count (N.le_refl _) Owners P (proj1 Grow) N D B).
- intros off r I Slot R b len x Seg W;apply Old;pose proof(row_segment_bounds s hp r b len R Seg);unfold contained_word in W;lia.
- exact Tx.
- intros i o Lt Off;unfold gas_cell;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
destruct Off;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(S:owner_separated en top tx target).
{ intros off peer I Slot R.
destruct(Owners hp n H Count off I)as(q & OldSlot & Ready & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
rewrite <-(reusable_address_unique en top top q peer (proj1(Row q Ready))(proj1 R)Eq).
exact(Sep off q I OldSlot Ready). }
assert(Qe:mixed_query en top target key).
{ destruct Q as[Q|High];[left|right;exact High].
destruct Q as[Z|(Alloc & Fit & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(mixed_jset_owners en fin top tx log n target key val ret M P A(proj2 Grow)Low After Before J Cap N(Row target Tr)Qe T K V O S Run)as(Done & Keep).
split.
2:{ intros o Size;change(gas_cell(state_frame t)tx o=gas_cell s tx o);rewrite Exit;exact(eq_trans(Keep o Size)(Tx o Size)). }
intros endhp last Hp C off I.
assert(Pf:heap_ptr_at fin endhp)by(change(heap_ptr_at(state_frame fin)endhp);rewrite <-Exit;exact Hp).
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord last))by(rewrite <-(f_equal (@globals 64 F)Exit:globals t=globals fin);exact C).
destruct(Done endhp last Pf Cf off I)as(r & Slot & R & Gap & Hist).
exists r;split;[change(gas_cell(state_frame t)tx off=Word(table_address r));rewrite Exit;exact Slot|].
split;[exact(truncate_row_frame fin t endhp r Exit R)|].
split;[exact Gap|change(retained_journal_keys(state_frame t)log(w2n last)endhp r);rewrite Exit;exact Hist].
Qed.
End Qz2556.

Module Qz2557.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qz2a0 Qz2153 Qz254e Qz2556 Qz2554 Qz2123 Qz2126 Qz2122 Qz2155 Qzd59 Qz2f5 Qz1 Qz1721 Qz171c Qz171d Qz1a85 Qz99a Qzd57 Qz1614 Qz1611 Qz260 Qz17 Qz60 Qz50 Qzefa Qz1618 Qz17ac Qz1609 Qz15f7 Qzd6c Qz5 Qz9fd Qz1612 Qz1605 Qz1785 Qz15db Qz162 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem mixed_miss_owners {F}(s t:state 64 F)tx hp log buf r prior addr key n ret:
mapped s ->transaction_storage_directory s tx hp log buf r prior ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address r) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
owner_hist s tx log ->owner_separated s hp tx r ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
mixed_query s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
owner_hist t tx log.
Proof.
intros M Dir Low After Before Count Owners Sep T K Query KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_ordered s u tx hp log buf r prior addr M Dir T K Sel)as(Updates & Loc).
destruct(storage_miss_journal_publication s u tx hp log buf r prior n addr M Dir Count Low T K Updates Sel)
as(en & fin & h & rv & Me & _ & Ev & Exit & He & Ae & Span & Je & Ce & CountE & Room & Tab & Key & Val & _ & Dom & Byte & Old).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
destruct(mixed_owner_jset_prefix s en fin u hp h tx log n r addr hp rv H Low After Before Count ltac:(lia)
R Query Owners Sep Me He Ae ltac:(lia) Je Ce CountE Dom Byte Old Tab Key Val Ev Exit)as(Ou & Tx).
destruct(returning_jset_count en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je Ce CountE Tab Ev)as(Cf & _).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(n+n2w 1)%w)).
{ rewrite(f_equal (@globals 64 F)Exit:globals u=globals fin);exact Cf. }
pose proof(row_segment_bounds s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[r]).
{ split;[intros q [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log r R L))|intros q p [<-|[]][<-|[]];congruence]. }
destruct(mixed_register_storage_miss_peers s u hp log r prior addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(top & row & src & Created & _ & Ptr & _ & Grow & _ & _ & _ & _ & _ & Ready & Empty & _ & _ & _ & Name & _ & Peers).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf0).
assert(Su:owner_separated u top tx src).
{ intros off peer I Slot Tr.
destruct(Owners hp n H Count off I)as(q & OldSlot & ReadyQ & Gap & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
destruct(Peers q ReadyQ Gap(Sep off q I OldSlot ReadyQ))as(Qu & _ & Apart).
rewrite <-(reusable_address_unique u top top q peer (proj1 Qu)(proj1 Tr)Eq);exact Apart. }
exact(value_owners u t top tx log (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
Low After ltac:(rewrite Created;lia) ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf0 eq_refl);exact Cap)
Cu Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Ou Su Tail).
Qed.
Theorem mixed_selected_owners {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
owner_hist t tx log.
Proof.
intros M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & _ & _ & _ & Inner & _ & Cover & Choice) Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & _ & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Sep:owner_separated s hp tx outer).
{ intros off peer Io Cell R.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
apply(proj2 Gr outer peer);[apply List.in_or_app;right;exact InO|apply List.in_or_app;right;exact Ip|].
exact(fun E=>Apart off peer Io Cell(eq_sym E)). }
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
exact(mixed_miss_owners s t tx hp log kb outer registry target kb count ret M Live Low After Before Count Owners Sep Table Addr Q K Miss Run).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++(old++fresh)++warm))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
assert(Sep:owner_separated s hp tx r).
{ intros off peer Io Cell R.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
exact(proj2 Gr r peer Iq' (List.in_or_app _ _ _ (or_intror Ip)) (Ne r peer Iq Ip)). }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Ou:owner_hist u tx log).
{ intros p j Hp C off Io;destruct(Owners p j Hp C off Io)as(peer & Cell & R & Gap & Hist).
exists peer;split;[exact Cell|split;[exact(truncate_row_frame s u p peer eq_refl R)|split;[exact Gap|]]].
change(retained_journal_keys(state_frame u)log(w2n j)p peer);exact Hist. }
assert(Su:owner_separated u hp tx r).
{ intros off peer Io Cell R;exact(Sep off peer Io Cell(truncate_row_frame u s hp peer eq_refl R)). }
exact(value_owners u t hp tx log count r kb ret M H Fit Low After (proj1(Inner r I)) J Cap Count
(truncate_row_frame s u hp r eq_refl Tr)
(storage_query_at_frame s u hp r kb eq_refl(earlier_storage_key_query s hp kb r Al Tr Earlier))
T Ku Ou Su Tail).
Qed.
End Qz2557.

Module Qz2558.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd6b Qz2119 Qz2120 Qz254e Qz249c Qz2127 Qz2126 Qz2122 Qz1 Qz1715 Qz1718 Qz1721 Qz1a85 Qz46 Qzd57 Qz1611 Qz260 Qz17 Qzefa Qzdea Qzd6c Qzf0b Qz5 Qz9fd Qz1605 Qz179e Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem mixed_selected_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists next,(inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q next ->apart_from X q)) /\
(forall r,List.In r items ->exists q,List.In q next /\table_address q=table_address r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\table_address q=hp).
Proof.
intros RX Away RMt M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(reserved_before_write s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(reserved_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (src::items)(row::rest)
X Lay BLog After Pt _ RMt (fun b len a Part=>Keep b len a (or_introl Part)) _ _ _).
+ intros b len U;destruct(Bounds b len(or_intror U));lia.
+ apply(group_sub t stop owns(src::row::(items++rest)));[|exact Gt].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(reserved_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (row::rest) active
X Lay BLog After Pt _ RMt (fun b len a Part=>Keep b len a (or_introl Part)) Gt _ _).
* intros b len U;destruct(Bounds b len(or_intror U));lia.
* intros m Im;exists m;auto.
* intros a m [<-|Ia] Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(remove_spec _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(table_address a=table_address r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply remove_spec;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(hit_ordered s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I))))) Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After) Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite frame_slot_offset in Two by(change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia);lia.
Qed.
End Qz2558.

Module Qz2559.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1cc4 Qz1f40 Qz254f Qz2555 Qz254e Qz2557 Qz2558 Qz1efc Qz1a55 Qz2122 Qz1f1f Qzd62 Qz1 Qz1a85 Qz15e6 Qzd57 Qz17 Qzf0b Qz9fd Qz1605.
Open Scope N_scope.


Theorem mixed_sstore_cache_post {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count ws item:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
mapped s ->G s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
G t ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
G t /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros G builder Cache Placed Gap M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(mixed_selected_cache s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret ws item Cache Placed Gap RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & Saved) & Old & New).
pose proof(mixed_selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(mixed_sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs)) State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact Gt|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.

Theorem mixed_sstore_reserved_post {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count X:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->G s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
G t ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
runtime_tables_owning t bs tx msg fence first X /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros G builder RX Sep M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(mixed_selected_reservations s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & RT & Saved) & Old & New).
pose proof(mixed_selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(mixed_sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs)) State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End Qz2559.

Module Qz255a.
Import Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz1ef2 Qz1cc4 Qz2543 Qz1f40 Qz254e Qz2559 Qz20fd Qz1a55 Qz1a59 Qz1a6b Qz2152 Qz22b4 Qz24b0 Qz215c Qz2122 Qz1d6e Qz1f1f Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qz1ebf Qzd57 Qz17 Qz1aa8 Qz1aa4 Qz60f Qz7e Qz12f9 Qz115a Qzefa Qzf0b Qz5 Qz9fd Qz1d Qz1605 Qz6b0 Qz162 Qzd66 Qz889 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem located_selected_state {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=lo ->separated_block_account_key bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t /\ (w2n target<=w2n log \/mixed_query s hp outer target).
Proof.
intros builder G M Gs Rows Selected PL Before After O BA Low Above [Early|Hi] A K T Update.
- split;[|left;lia].
exact(beacon_selected_state head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above ltac:(lia) A K T Update).
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & _) & _).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(proj1 Lay)as H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
set(active:=(old++fresh)++warm).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(SizeOuter:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell s tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique s hp hp outer q (proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
split.
+ refine(query_selected_state head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above _ A K T Update).
left;rewrite SizeOuter;exact Hi.
+ right;right;rewrite SizeOuter;exact Hi.
Qed.

Theorem set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed y ws bs ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\exists next,R z next /\cache_placed z ws bs /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first /\storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_placed_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Work Placed Cache Body Bound)
as(en & fin & hp & outer & registry & count & _ & Pe & Ce & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(mixed_sstore_cache_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>Query) Update Gf We)
as(_ & next & Wf & Pf & Cf & Gap).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(cache_placed_eq fin z ws bs Frame Pf)|].
split;[exact(cache_frame_eq fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
Theorem set_storage_located_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->separated_block_account_key bs target ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
runtime_tables_owning y bs tx msg fence first X ->(forall q,List.In q L ->apart_from X q) ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_tables_owning z bs tx msg fence first X /\exists next,R z next /\(forall q,List.In q next ->apart_from X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target /\account_block_key y bs target).
{ destruct Position as[Early|Hi].
- exact(located_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(sstore_reserved_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(located_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(mixed_sstore_reserved_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X
(Save X RY) Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T (fun _=>Query) Update Gf We)
as(RF & next & Wf & Apart).
split;[exact(preserve_reservations_frame fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qz255a.

Module Qz255b.
Import Qz1aa2.
Import Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz2147 Qz1ef2 Qz1ef1 Qz1cc4 Qz1efd Qz1f40 Qz2292 Qz1d6f Qz1efc Qz20fd Qz1a55 Qz20fc Qz248f Qz24a0 Qz2546 Qz1a6b Qz1f15 Qz1f39 Qz22a0 Qz2135 Qz214a Qz2136 Qz2139 Qz1d6e Qz1f1f Qz1f1c Qz1f42 Qz1ef9 Qz2165 Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qz1ebf Qzd57 Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz115a Qzefa Qz1a3 Qzd6c Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).


Lemma located_readable_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_indexes s bs tx ->separated_block_account_key bs target ->readable_block s bs target.
Proof.
intros R Reads Pos.
pose proof R as(hp & _ & _ & _ & H & Al & _).
destruct(block_read_target s bs target hp H Al (located_index_key s bs pl rows n bo arr tx log builder msg fence first target R (proj2 Reads) Pos))
as(tab & Slot & h & r & Ph & Addr & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(reusable_address_unique s h h0 r r0 (proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
Qed.

Theorem located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
separated_block_account_key bs target ->remaining_links h tx ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx /\
cache_placed x0 ws bs /\exists next,
cache_prefix x0 ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun u:state 64 HostMemory=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx /\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix & Px & row & Cx & Sx).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj (read_indexes_state_frame x y bs tx Eq Ix)
(conj (cache_placed_eq x y ws bs Eq Px) (ex_intro _ row(conj
(cache_frame_eq x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx) Sx)))))).
- intros x y Mx Op (Gx & Rx & Ix & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
2:{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z ->Inv z)
by(intros ((A & B) & F) Cz;exact(conj A(conj B(conj (F Ix) Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & L).
apply(Keep (conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)
as(Wz & _ & _ & _ & Cz).
split.
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ pose proof(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx) Ix Position)as Kx.
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
Qed.
End Qz255b.

Module Qz255c.
Import Qz1aa2.
Import Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz214b Qz2485 Qz1ef2 Qz1cc4 Qz1efd Qz1f40 Qz255a Qz2292 Qz255b Qz1d6f Qz20fd Qz1a55 Qz248f Qz24a0 Qz24a1 Qz1a59 Qz1a6b Qz24b3 Qz1f15 Qz1f39 Qz2132 Qz22a0 Qz2133 Qz2135 Qz214a Qz2136 Qz22a1 Qz2139 Qz2161 Qz1d6e Qz1f1f Qz1f1c Qz248b Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qz1ebf Qzd57 Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz50 Qz1a3 Qz1a51 Qzf0b Qz5 Qz9fd Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem located_reserved_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
separated_block_account_key bs target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
runtime_tables_owning h bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
G t /\runtime_tables_owning t bs tx msg fence first X /\exists L,R t L /\(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(RO:=fun u:state 64 HostMemory.HostMemory=>runtime_tables_owning u bs tx msg fence first X).
set(Inv:=fun u=>G u /\RO u /\exists L,R u L /\(forall q,List.In q L ->apart_from X q)).
refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(conj RH(ex_intro _ items(conj Rh Away0)))) Run Good Time).
- intros x y Mx Op (Gx & RX & L & Rx & Ax).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx) Ax)].
destruct Op as(Gl & Dm & B & W).
refine(runtime_tables_heap_frame x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & RX & L & Rx & Ax) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->preserves_reservations x z bs tx msg fence first ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia) Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(storage_warm_reservations head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v ltac:(lia) Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body X (preserve_reservations_frame x e bs tx msg fence first eq_refl X RX)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(proj2(readable_saved_original_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
apply Keep.
2:{ exact(proj2(saved_current_reservations input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix)). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & _).
destruct(set_storage_located_reserved input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg
(preserve_reservations_frame x y bs tx msg fence first eq_refl X RX) Away0 Kpl Older Above Packet Body Bound)as(RZ & next & Wz & SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz255c.

Module Qz255d.
Import Qz1aa2 Qzea5.
Import Qz9e3 Qz891.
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

Import extra.
Import Qz214b Qz1ef2 Qz1cc4 Qz21e4 Qz1f40 Qz22a2 Qz255c Qz2292 Qz255b Qz22a3 Qz1d7c Qz1efc Qz20fd Qz210f Qz228f Qz1a55 Qz1a59 Qz1a6b Qz1ef3 Qz22a8 Qz22b4 Qz1f39 Qz2132 Qz2129 Qz2133 Qz228a Qz22a1 Qz2139 Qz2161 Qz2122 Qz213a Qz1f23 Qz22b7 Qz22b8 Qz1d6e Qz1f1f Qz1cc1 Qz1f42 Qz2110 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f6 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qz1688 Qz1ebf Qzd57 Qz160d Qzf1e Qz17 Qz1aa8 Qz1aa4 Qz1aab Qz1aaa Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz1a3 Qz160c Qzf0b Qz5 Qz9fd Qz100d Qze5f Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
separated_block_account_key bs target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
startup_stack t ev rec /\runtime_tables_owning t bs tx msg fence first X /\
exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
(forall q,List.In q L ->apart_from X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0 Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>runtime_tables_owning t bs tx msg fence first X /\(forall q,List.In q items ->apart_from X q)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX & AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(located_readable_key h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (read_indexes_state_frame s h bs tx Eq Reads) Position)as QueryH.
destruct(located_reserved_exit input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell QueryH Ch Sep Position (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End
(preserve_reservations_frame s h bs tx msg fence first Eq X RX) Away0)
as(Gy & RY & L0 & Ry & Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top & _ & _ & _ & H & A & Lim & _).
refine(owning_heap_frame y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,state_frame x=state_frame s ->beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
read_indexes x bs tx ->account_key_phase true x tx target /\account_block_key x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(located_storage_keys x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx))) Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh (read_indexes_state_frame s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(located_current_word input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(sstore_write_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Position PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix & _).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\account_block_key c bs target).
{ pose proof(read_indexes_state_frame x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(located_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc))) Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(selected_stack_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right]) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update)as(St & Words).
split;[exact(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish) St)|].
rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qz255d.

Module Qz255e.
Import Qz1aa2.
Import Qz9e3 Qz891.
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
Import list.
Import pan_commonProps.
Import Qz214b Qz1ef2 Qz1ef1 Qz1cc4 Qz1efd Qz1f40 Qz255a Qz2292 Qz255b Qz1d6f Qz1efc Qz20fd Qz1a55 Qz20fc Qz248f Qz24a0 Qz2546 Qz1a6b Qz1f15 Qz1f39 Qz2132 Qz22a0 Qz2133 Qz2135 Qz214a Qz2136 Qz22a1 Qz2139 Qz2161 Qz1d6e Qz1f1f Qz1f1c Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qz1ebf Qzd57 Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem located_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
separated_block_account_key bs target ->remaining_links h tx ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\exists L,R t L /\cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (u:state 64 HostMemory) L=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\exists L,R u L /\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Good Time).
- intros x y Mx Op (Gx & L & Rx & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+ exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & L & Rx & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z items ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+ apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
+ apply W;right;lia.
+ apply W;left;destruct Order;lia. }

+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(readable_located_original_post input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh At Here En Body Bound).
* exact(readable_sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
pose proof(located_readable_key x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx) Ix Position)as Kx.
apply Keep.
2:{ exact(readable_sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(sstore_current_records input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell (located_index_key h bs pl rows n bo arr tx log builder msg fence first target (proj1 Links) (proj2 Ih) Position) Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post & CurIx & _);exact(conj Post (fun _=>CurIx)).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(located_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(located_write_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_located_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Position Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & next & Wz & Pz & Cz & Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz255e.

Module Qz255f.
Import Qz1aa2 Qzea5.
Import Qz9e3 Qz891.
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

Import extra.
Import Qz214b Qz1cb6 Qz1ef2 Qz1ef1 Qz1cc4 Qz21e4 Qz1f40 Qz22a2 Qz255e Qz2292 Qz255b Qz22a3 Qz1d7c Qz1efc Qz20fd Qz210f Qz228f Qz1a55 Qz20fc Qz1a6b Qz1ef3 Qz22a8 Qz22b4 Qz1f39 Qz2132 Qz2129 Qz2133 Qz228a Qz22a1 Qz2139 Qz2161 Qz2122 Qz213a Qz1f23 Qz22b7 Qz22b8 Qz1d6e Qz1f1f Qz1cc1 Qz1f42 Qz2110 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f6 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qz1688 Qz1ebf Qzd57 Qz160d Qzf1e Qz17 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz1a3 Qz160c Qz5 Qz100d Qze5f Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
separated_block_account_key bs target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
G t /\startup_stack t ev rec /\exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead HeadPath Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=> G x /\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items)).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W (Gx & H);split.
{ destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & (Gt & Qt)) & St).
split;[exact Gt|split;[exact St|]].
exists L;exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(located_readable_key h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (read_indexes_state_frame s h bs tx Eq Reads) Position)as QueryH.
destruct(located_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell QueryH Ch Sep Position (proj2(call_records_frame s h tx msg Eq)Marks) O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End)
as(Gy & L0 & Ry & Py & next & Cy & Sn & Locations & Carry).
split.
{ exists L0;split;[exact Ry|split;[exact Gy|]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

enough(startup_stack y ev rec /\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,state_frame x=state_frame s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
read_indexes x bs tx ->account_key_phase true x tx target /\account_block_key x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(located_storage_keys x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
(proj2(proj1(proj2 Gx))) Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh (read_indexes_state_frame s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(sstore_word_tables h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep OriginHead KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(located_current_word input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(sstore_write_records input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Position PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix & _).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\account_block_key c bs target).
{ pose proof(read_indexes_state_frame x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(located_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(selected_stack_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right]) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update)as(St & Words).
split;[exact(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish) St)|].
rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qz255f.

Module Qz2560.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz253f Qz254d Qz255d Qz255f Qz22b9 Qz2292 Qz1f53 Qz2247 Qz21b3 Qz2316 Qz1d7c Qz2089 Qz223c Qz21c8 Qz1a55 Qz2430 Qz254c Qz1f58 Qz228a Qz1f1f Qz1f41 Qz1f42 Qzd62 Qz1bf6 Qz3 Qz160b Qz1b19 Qz436 Qz191e Qz2016 Qz1f52 Qzd91 Qz1bf Qz46 Qz1b09 Qzd8a Qzd57 Qz1ad0 Qz17 Qz13a3 Qz1b00 Qz60f Qz7e Qz115a Qz1b90 Qz5 Qz1d Qz9ec Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem located_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->target_location s ev msg bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) Target)
as(cm & target & Ptr & Cell & SlotSafe & Lookup).
destruct Target as(pm & addr & Ep & Ec & K0 & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(proj2(located_sstore_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia) BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(active_cell_shape_hp s ev rec hp _ (full_pair s ev rec Full) Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(packet_headers_preserved s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(allocated_packet_ranges s bs tx msg fence first ev rec tail hp Hp C (Res ev E) _ _ Old))|].
exists(packet_allocations s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z (Stable region len Alloc) Seg).
- intros e Ae;rewrite(Id e Ae);destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exact(cache_carry_packet s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C (Res ev E)
(proj1 Prefix) Loc (Clear ev E) (Carry hp Hp) (proj1 Ct) Stable).
Qed.

Theorem readable_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E & _).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm & addr & Ptr & Cell & [K|K] & Place).

- refine(located_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.

- refine(created_sstore_log input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.
Qed.
End Qz2560.

Module Qz2561.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdb Qz3 Qz1 Qz1ac6 Qz1ac5 Qz1ac4 Qz17 Qz1b0a Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.

(* With no growth the three array pointers and the capacity agree.
   At a crossing the keys start at the incoming heap cursor. *)
Theorem deletion_array_origin {F}(s t:state 64 F)(tab okeys onodes oord b ev cursor:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at s cursor ->gas_cell s ev 136=Word tab ->gas_cell t ev 136=Word tab ->
forall base len,relocated_segment t ev base len ->relocated_segment s ev base len \/w2n cursor<=w2n base.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros Ptr Pub Out base len (d & k & n & o & c & Sl & K0 & N0 & O0 & C0 & Bound & Low & -> & End).
rewrite Out in Sl;injection Sl as <-.
assert(Back:forall pos' next' root' tag',
linked_post t tab keys nodes ord pos' next' root' size stride cap(fun i=>0<w2n i<w2n next')tag' ->
relocated_segment s ev k len).
{ intros pos' next' root' tag' (_ & Head' & Lay' & _).
destruct Post as(_ & Head & Lay & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Kt & Nt & _ & Ot).
exists tab,k,n,o,c;refine(conj Pub(conj _(conj _(conj _(conj _(conj Bound(conj Low(conj eq_refl End)))))))).
- rewrite(proj2 Ks),<-(proj2 Kt);exact K0.
- rewrite(proj2 Ns),<-(proj2 Nt);exact N0.
- rewrite(proj2 Os),<-(proj2 Ot);exact O0.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),<-(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));exact C0. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
left;exact(Back pos' next' root' tag' Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ left;exact(Back pos next root tag Same).
+ right;destruct Post' as(_ & _ & Lay' & _).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Kt & _).
rewrite(proj2 Kt)in K0;injection K0 as <-.
unfold heap_ptr_at in Ptr;rewrite Ptr in Hpg;injection Hpg as <-;lia.
Qed.
End Qz2561.

Module Qz2562.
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
Import Qz221e Qz2561 Qz2264 Qz2226 Qz221b Qz1af6 Qz101c Qz319 Qzdb Qz3 Qz1afd Qz1ab6 Qz1ac6 Qz352 Qz16f4 Qz46 Qze5 Qz1b09 Qzd8a Qz1c2b Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz1b0a Qz5 Qz1ab4 Qz100d Qz152 Qzda Qz162 Qz1a2 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem deletion_call_headers {F}(s h x t:state 64 F) ev rec tx msg hp site args body ls rt ret:
mapped h ->active_child h ev ->frame_record ev ->heap_ptr_at s hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
log_header_frame x t ev /\
(forall base len,relocated_segment t ev base len ->relocated_segment s ev base len \/w2n hp<=w2n base).
Proof.
intros M Ev Fr H (tab & ok & on & oo & oc & size & stride & Pub & R & Order &
(l & data & n & cap & L & Vec & Low & Gap & _) & BoundRec & Above & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101c.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(Sy hp H)as(z & Z & Le & Cover).
pose proof(heap_fold y cursor z Py Z)as Id;subst z.
assert(Ry:deletion_ready y tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s y tab ok on oo oc size stride R Dom).
- intros low(q & Q & Bound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists cursor;exact(conj Py(conj(N.le_trans _ _ _ Bound Le)Max)).
- intros p B;exact(Keep tab Pub p (or_intror(or_intror B))). }
specialize(Above l L).
assert(High:forall p,w2n tab+88<=w2n p ->memory t p=memory x p).
{ intros p Roof.
apply(deletion_step_keep y t tab ok on oo key p oc size stride (Word val) ret Ry My T K V Run).
- change(w2n heap_limit)with scratchStart;unfold scratch_table_order in Order;lia.
- unfold table_apart,seg_apart,scratch_table_order in *;lia. }
assert(Record:forall i,i<=136 ->gas_cell t ev i=gas_cell x ev i).
{ intros i Small;unfold gas_cell;apply High.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[apply Record;lia|].
intros q S i I;unfold gas_cell in S;rewrite(Keep tab Pub _ (or_introl eq_refl))in S.
unfold gas_cell in L;rewrite L in S;injection S as <-.
unfold gas_cell;apply High;rewrite frame_slot_offset by(pose proof(w2n_lt ev);cbn in I;lia);lia.
- intros base len Seg.
destruct(deletion_array_origin y t tab ok on oo key ev cursor oc size stride (Word val) ret
Ry My T K V Run Py Slot (eq_trans(Record 136 ltac:(lia)) Slot) base len Seg)as[Prev|Fresh];[left|right;lia].
destruct Prev as(d & keys & nodes & ord & c & S & K0 & N0 & O0 & C0 & Rest).
change(gas_cell x ev 136=Word d)in S;rewrite Slot in S;injection S as <-.
assert(Header:forall i,i<88 ->gas_cell y tab i=gas_cell s tab i).
{ intros i Small;unfold gas_cell;apply(Keep tab Pub);right;right;left.
pose proof(w2n_lt ev);rewrite frame_slot_offset by lia;lia. }
exists tab,keys,nodes,ord,c;rewrite <- !Header by lia;auto 8.
Qed.
End Qz2562.

Module Qz2563.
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
Import Qz221e Qz1af6 Qz319 Qzdb Qz3 Qz1 Qz1aec Qz1aef Qz1ab6 Qz1ac6 Qz16f4 Qz46 Qz17 Qz1b0a Qz5 Qz1ab4 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A setter can modify the scratch header and its old arrays, or
   allocate fresh arrays. This footprint is independent of the client
   protecting an older word. *)
Lemma deletion_old_clear {F}(s:state 64 F) ev hp tab ok on oo oc size stride a:
heap_ptr_at s hp ->gas_cell s ev 136=Word tab ->
scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
w2n a+8<=scratchStart ->
(forall base len,relocated_segment s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
deletion_arrays_clear s tab stride a.
Proof.
intros Ptr Pub (Lo & ON & NK & KT & _) R Low Clear keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n heap_limit)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold seg_apart;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(heap_fold s hp top Ptr Pt)as Id;subst top.
assert(Seg:relocated_segment s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _ (conj eq_refl _))))))));lia. }
specialize(Clear _ _ Seg).
unfold seg_apart;repeat split;lia.
Qed.

Theorem deletion_protected_word {F}(s x t:state 64 F)ev tx msg hp a tab ok on oo oc size stride key value ret:
heap_ptr_at s hp ->
gas_cell s ev 136=Word tab ->scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,bounded_deletion_cell s tab a ->memory x a=memory s a) ->
mapped x ->heap_in_range x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
(exists h,heap_ptr_at x h /\w2n a+8<=w2n h) ->
(forall base len,relocated_segment s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a.
Proof.
intros H Pub Order R Step Dom Keep M (h & P & Lo & Max & A) T K V Run (h' & P' & Bound) Clear.
pose proof(heap_fold x h h' P P')as Eq0;subst h'.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(heap_fold x h z P Z)as Id;subst z.
assert(Rx:deletion_ready x tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & PriorBound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ PriorBound Le)Max)). }
apply(deletion_step_low x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->gas_cell x tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite frame_slot_offset by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(deletion_old_clear s ev hp tab ok on oo oc size stride a H Pub Order R
(N.le_trans _ _ _ Bound Max) Clear keys nodes ord cap A1 A2 A3 A4 Small).
Qed.
End Qz2563.

Module Qz2564.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qz21c2 Qz1cc4 Qz21c5 Qz1f40 Qz1f53 Qz2247 Qz21b1 Qz21b3 Qz2089 Qz223c Qz2248 Qz223e Qz1f58 Qz1f1f Qz1f41 Qzd62 Qz2da Qz1b19 Qz1a85 Qz2016 Qz1f52 Qz46 Qzd8a Qz1c32 Qzd57 Qz1bed Qz13a3 Qz90 Qz1b00 Qz1b90 Qzf0b Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


(* Only the rows shared by the packet and the cache witnesses must
   survive. Neither witness needs to extend the other. *)
Definition packet_layout_step kb:Prop:=
forall ws item L,cache_placed s ws bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma common_packet_step start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_tail_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall a,copy_clear ev rec a ->(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
copy_watch s pre bs tx msg fence first ev rec a) ->
packet_layout_step kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((Res & Pack) & Clear & Capacity) Tail Watch Step.
pose proof(proj1(proj1 X))as(E & R & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
preserves_regions s t bs tx msg fence first /\memory t x=memory s x /\active_child t ev /\
(forall L,floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,cache_prefix pre w q k bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(_ & Hand & _).
exact(Tail rec x Fr Gap Cls Away Hand (Watch x Cls Away Hand Cell)). }
assert(Header:owned_packet_cell s ev (ev+n2w 88)%w).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer & _ & Et & Row & CacheEnd).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj1(proj2(Keep x A H))))as Stable.
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(SubGap:storage_cache_gap bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
destruct(Step ws item L Placed SubGap Common Prefix)as(Preserved & Cached).
pose proof(CacheEnd ws item kb Cached)as Ct.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full (fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
+ exact(Row L Preserved).
+ intros r I b len c z Alloc Seg;exact(Apart r (proj2(Sub r I)) b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Ct) Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj (proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Prefix.
End Qz2564.

Module Qz2565.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cc4 Qz1f40 Qz21b3 Qz1f58 Qz1f1f Qz1f41 Qzd62 Qz1a85 Qz2016 Qz1f52 Qzd8a Qz90 Qz5 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

(* The row registry allows extra tables. Restrict its transport to
   rows disjoint from the initial log vector and deletion arrays. *)
Definition destruct_gap {F}(s:state 64 F) bs pl bo tx log msg fence L item:Prop:=
storage_cache_gap bs pl bo tx log msg fence L item /\
forall ev,active_child s ev ->forall r,List.In r L ->apart_from(packet_allocations s ev)r.

Section Prefix.
Context {F:Type}(s pre:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition destruct_layout_step kb:Prop:=
forall ws item L,cache_placed s ws bs ->
destruct_gap s bs pl bo tx log msg fence L item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma destruct_common_rows start ev kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->
exists ws item L,cache_placed s ws bs /\destruct_gap s bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((_ & Pack) & Clear & _) E.
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(SubGap:storage_cache_gap bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
exists ws,item,L;refine(conj Placed(conj (conj SubGap _) (conj Common Prefix))).
intros parent A r I.
assert(parent=ev)by(unfold active_child in A,E;rewrite E in A;now injection A).
subst parent;exact(Apart r (proj2(Sub r I))).
Qed.
End Prefix.
End Qz2565.

Module Qz2566.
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
Import Parameters.
Import Qz1cb6 Qz1ef1 Qz2564 Qz2226 Qz1d6f Qz1ef3 Qz1d6e Qzd62 Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz2d9 Qz352 Qz1bf Qz2b2 Qze5 Qzd8a Qzd57 Qz45b Qz17 Qz90 Qz2ff Qz10 Qzef9 Qz31f Qz7e Qz9ff Qz50 Qz13e8 Qz1919 Qz5 Qz1cd2 Qz1cd3 Qz100d Qzc Qz162.
Import Qz2565.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma layout_move (x y:state 64 F):operand_heap x y ->Step x ->Step y.
Proof.
intros (G & D & B & W) Old ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
split.
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+ intros;now rewrite G.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);
intros;now rewrite G.
Qed.

Lemma layout_same (x y:state 64 F):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq;apply layout_move;apply(operand_heap_frame x x y Eq);repeat split;intros;reflexivity.
Qed.

Definition destruct_sites main (start:state 64 F) lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.

Theorem destruct_layout main (start t:state 64 F) lower ev rec:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->destruct_sites main start lower ->
evaluate(frame_dispatch_call,s)=(None,t) ->Step t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_flow h y ev Step r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _;exact(layout_move x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- apply(layout_same s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
set(Q:=fun y:state 64 F=>Step y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(layout_same x y SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code s);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(layout_same z (set_locals(locals s)z) eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(layout_same last t Fin).
intros ws item L Placed Sep Seed Prefix.
destruct(layout_same z entry eq_refl Qz ws item L Placed Sep Seed Prefix)as(Rows & Cache).
split.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last exception_fn _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros;apply Words;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
* intros key I;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros;apply Words;lia.
Qed.
End Layout.
End Qz2566.

Module Qz2567.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz464 Qz1d6c Qz2564 Qz2566 Qz2233 Qz21b1 Qz2368 Qz212c Qz1f41 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz46 Qz22 Qzd57 Qz1192 Qz17 Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz1a3 Qz5 Qz100d Qz1d Qz4b.
Import Qz2565.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem alive_layout input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
assert(Mid:C y).
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Layout as(w & row & _ & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
split.
- exact(optional_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows).
- exact(optional_paid_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Work Sponge target Kp Kb eq_refl Cache). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(layout_move o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem destruct_alive_layout input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz7e.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(alive_layout input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) Run).
Qed.
End Qz2567.

Module Qz2568.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1d6c Qz1ef0 Qz22b1 Qz2564 Qz2566 Qz24bb Qz2186 Qz21b1 Qz225b Qz242d Qz1a59 Qz253a Qz253b Qz1f41 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz100d Qz1d.
Import Qz2565.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_getter_layout input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.
intros ws item items Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
destruct Layout as(w & row & _ & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(key_facts_of_lookup y bs tx key (proj2(proj2 I)) Mode)as(Kp & Kb).
split.
+ exact(get_account_rows input ctxt s0 k y z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound Sponge Before After key Kp Kb A Rows).
+ exact(get_account_cache input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run Bound Work Sponge key Kp Kb A Cache).
- assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I)))as(Tx & Bl).
split.
+ exact(resident_getter_rows input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v
D M0 Sys Path U P Rows Before After Sponge Tx Bl A Run Bound).
+ exact(resident_getter_cache input ctxt s0 k lower sys y z ws item kb bs pl rows n bo arr tx log builder msg fence first key v
D M0 Sys Path U P Cache Work Sponge Tx Bl A Run Bound).
Qed.
End Qz2568.

Module Qz2569.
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
Import Qz1d6c Qz2193 Qz2564 Qz2566 Qz2233 Qz218e Qzd62 Qzdb Qz3 Qz1 Qzd91 Qz46 Qzd57 Qz17 Qz13a3 Qz2ff Qz31f Qz7e Qz1a70 Qz5 Qz9fd Qz100d Qz4b.
Import Qz2565.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_layout (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
assert(Key:has_word y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
intros ws item items Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rs & Cs).
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit) Before After Rs).
- exact(warm_address_prefix y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v
Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End Qz2569.

Module Qz256a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qzd6b Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz254e Qz2551 Qz251c Qz1a77 Qz2127 Qz1f1f Qzdb Qz3 Qz2f5 Qz1 Qz1715 Qz171f Qz16f2 Qz1718 Qz171d Qz1a85 Qz46 Qzd57 Qz183 Qz11fa Qz17 Qzded Qz2ff Qz7e Qzefa Qz1a0e Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz162 Qze1d Qz4b.
Import Qz1714.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.

(* A relocated cache can lie between the journal and the fence. Only the
   journal bytes and the registered inner tables need static separation. *)
Definition journal_cache_gap (log:word 64) L item:=
apart_from(fun b len=>(b=log /\len=journal_bytes) \/
exists r,List.In r L /\instance_segments r b len)item.

Lemma journal_cache_of_storage bs pl bo tx log msg fence L item:
storage_cache_gap bs pl bo tx log msg fence L item ->journal_cache_gap log L item.
Proof.
intros Gap b len c k [J|I];apply(Gap b len c k);[do 3 right;left;exact J|do 7 right;exact I].
Qed.

Lemma storage_cache_gap_at_runtime {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hq o2 f2 w2 ws item kb:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hq o2 f2 w2 ->
forall r,List.In r((o2++f2)++w2) ->forall b len c k,instance_segments r b len ->
instance_segments item c k ->segment_apart b len c k.
Proof.
intros (_ & _ & _ & hp & old & fresh & warm & Lay & Sep) Lay2 r I b len c k Sg Seg.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(rows_unique s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(rows_unique s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(rows_unique s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len (or_intror Seg) Sg)as Away.
unfold segment_apart in *;tauto.
Qed.

(* The placement at the driver head gives the two numeric bounds on ws.
   Requiring the entire witness forest at each nested call is unnecessary. *)
Lemma slot_write_group {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb:
let owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->w2n ws+40<=w2n bs ->journal_cache_gap log items item ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first items ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group s hp owns(items++(old++fresh)++warm) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
Proof.
intros owns C Low Span Gap Ext Lay.
destruct(Ext hp old fresh warm Lay)as((Items & Pair) & _).

split.
- split;[|exact Pair].
intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k [Orig|[(-> & ->)|S]] Seg.
+ exact(A b len c k Orig Seg).
+ assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(A _ _ _ _ Early Seg);unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in A;lia.
+ assert(Away:segment_apart c k b len).
{ apply List.in_app_or in I as[Inner|Rest].
- apply(Gap c k b len);[right;exists q;auto|exact S].
- apply(storage_cache_gap_at_runtime s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item kb C Lay q Rest c k b len Seg S). }
unfold segment_apart in *;tauto.
- pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj1 C)as(h & P & _ & _ & Base & Ready).
unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
intros b len [I|I];[exact(Bounds b len I)|exact(cache_regions_fit s h ws item Base Ready b len I)].
Qed.
Theorem slot_after_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated ws item kb prior:
let full:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->w2n ws+40<=w2n bs ->journal_cache_gap log prior item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
w2n hp<=w2n top ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->heap_ptr_at t top ->
(forall b len a,full b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
reusable_instance_group t top full(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated /\table_address q=table_address m) ->
(forall r m,List.In r next ->List.In m items ->table_address r<>table_address m) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros full owns items Lay Cache Low Span Gap (h & os & fs & warm2 & Post) Ws D B Grow Before After Pt Hold Group Cover Ne.
assert(Keep:forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a)by(intros b len a I;exact(Hold b len a (or_introl I))).
pose proof Lay as(_ & _ & _ & _ & Tx & Fm & Mf & Fh & _ & _ & Bl & Tl & Wl & _).
pose proof Post as(Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr & _).
unfold heap_ptr_at in Pt,Ph;rewrite Pt in Ph;injection Ph as <-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
gas_cell t(owner_record o bs tx msg)(record_offset spec)=gas_cell s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(owner_offset_fits o spec I)as Fit.
pose proof(w2n_lt hp);unfold gas_cell;destruct o;cbn[owner_record]in *.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(From:forall q,List.In q((os++fs)++warm2) ->exists m,List.In m items /\table_address q=table_address m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+ destruct(bound_row_address_origin s t bs _ _ _ Bl Bo (Cells block_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+ destruct(bound_row_address_origin s t tx _ _ _ Tl To (Cells transaction_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(bound_row_address_origin s t msg _ _ _ Wl Wo (Cells warm_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
destruct Cache as((h & H & A & Cap & Base & Ready) & Key & Buf & _).
pose proof(proj1 Lay)as P.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
split.
- exists top;split;[exact Pt|].
pose proof Post as(_ & Al & Max & _).
refine(conj Al(conj Max(conj Base _))).
refine(cache_regions_frame s t hp top ws item Ready Grow Ws D B _).
intros b len a Reg Cell;apply(Hold b len a (or_intror Reg));[|exact Cell].
destruct Reg as[(-> & ->)|Seg];[left;lia|].
pose proof(Gap log journal_bytes b len ltac:(tauto) Seg);unfold segment_apart in *;tauto.
- split;[exact Key|split;[exact Buf|]].
exists top,os,fs,warm2;split;[exact Post|].
intros q I b len c k Reg Seg.
destruct(From q I)as(m & Im & E);destruct(Cover m Im)as(r & Ir & Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
pose proof(reusable_address_unique t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)))as ->.
exact(proj2(proj1 Group r Ir') b len c k (or_intror Reg) Seg).
Qed.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem mixed_jset_group {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(js,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:apart_from(fun b n=>b=log /\n=journal_bytes)target).
{ intros b n c k [-> ->] D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_ & _ & End).
destruct(mixed_journal_linked_table_frame s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap Away Q M T K V Run)
as(top & row & P & A & Grow & Id & Width & Done & Apart & Keep).
assert(Each:forall q b len,List.In q peers ->instance_segments q b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\segment_apart b len log journal_bytes /\
apart_from(fun c k=>c=b /\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base & W & Wide & Rep) & Gap).
split;[exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold segment_apart in *;tauto|].
intros x n c k [-> ->] D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L & N & E) & Gap & S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply group_cons.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(runtime_group_data_frame s t hp top owns peers
(group_sub s hp owns (target::peers) peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+ exact(proj1 Done).
+ intros b n c k O D.
refine(Apart b n (proj2(proj2(Bounds _ _ O))) _ b n c k (conj eq_refl eq_refl) D).
intros x m d l [-> ->] S;exact(Safe _ _ _ _ O S).
+ intros q I _.
assert(Gap:apart_from(instance_segments q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_ & _ & E) & _ & S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L & N & E).
refine(Keep b len a L N E Gap _ W);intros x m c k [-> ->] S;exact(Safe _ _ _ _ O S).
Qed.

Theorem owner_jset_cache_slot {F}(start s t:state 64 F) off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
List.In off [16;48;64] ->leaf_table_slot s tx off tab ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
journal_cache_gap log L item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "value")value ->reached Qz1d.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
(forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
mixed_query s hp r key) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K Ioff Slot (prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & _) & _) Base Span Cache Gap RM V At Run Q.
pose proof Lay as(H & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
destruct(O hp rn H N off Ioff)as(r & Sr & Tr & _).
assert(Ar:table_address r=tab)by(rewrite(proj2 Slot)in Sr;injection Sr;auto).
subst tab.
destruct(slot_write_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Base Span Gap Ext Lay)as(Gr & Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
set(active:=(old++fresh)++warm)in *.
set(rest:=remove_address r active).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:reusable_instance_group s hp owns(r::(L++rest))).
{ apply(group_sub s hp owns(L++active));[|exact Gr].
intros q [<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(remove_spec _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->table_address r<>table_address q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I)))]. }
assert(Post:forall top row,heap_ptr_at t top ->w2n hp<=w2n top ->table_address row=table_address r ->
reusable_instance_group t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\table_address q=table_address m).
{ intros m I;destruct(classic(table_address m=table_address r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply remove_spec;auto|reflexivity]. }
assert(G:reusable_instance_group t top owns(L++row::rest)).
{ apply(group_sub t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
exact(slot_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L (row::rest) ws item kb L
Lay Cache Base Span Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne). }
pose proof(Q hp r H eq_refl Tr)as Query.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(mixed_jset_group s t hp log r key value ret owns (L++rest) Ms H Fit J Cap Tr Query T K V Group Diff Bounds Log Run)
as(top & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top row Pt (proj1 Grow) Id Gt Keep (run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_jset,s)(proj1 Ms) eq_refl _ _ Run) Dom Byte).
Qed.

Theorem query_jset_cache_rows {F}(start s t:state 64 F) off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
let Rows:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:state 64 F=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.In off [16;48;64] ->leaf_table_slot s tx off tab ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
journal_cache_gap log L item ->
reached Qz1d.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n log+journal_bytes<=w2n tab ->
(forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->read_query hp r key) ->
Rows t /\Cache t /\
(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After T K V Off Slot R Base Span C Gap Site Run Floor Q.
destruct(query_jset_rows start s t off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia) Low Before After Site Run T K V Off Slot R Floor Q)as(Rt & Keep).
pose proof Rt as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(conj Rt(conj _ Keep)).
refine(owner_jset_cache_slot start s t off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K Off Slot R Base Span C Gap RM V Site Run _).
intros hp r H A Tr;destruct(Q hp r H A Tr)as[High|Res];[now right|left;now right].
Qed.
End Qz256a.

Module Qz256b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz21c2 Qz22b0 Qz1a59 Qzdb Qz16f4 Qz1ebf Qz17c6 Qz115a Qzefa Qz1a5a Qz2041 Qzd6c Qzf0b Qz9fd Qz6b0 Qz162 Qzd66 Qz889.
Open Scope N_scope.




(* The transaction sender is allocated before the message. An aligned,
   reserved address suffices for queries and reservation transport. *)
Definition reserved_address_key {F}(x:state 64 F)bs tx msg fence first ca:Prop:=
aligned 3 ca /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24.

Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>reserved_address_key z bs tx msg fence first ca).

Lemma reserved_address_key_keep:preserves_reservations x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass (Al & owns & R & Own);split;[exact Al|exists owns;auto].
Qed.

Lemma reserved_address_key_reads:Key x ->read_indexes x bs tx ->
table_resident_key_at x tx 8 20 ca /\table_resident_key_at x bs 72 20 ca.
Proof. intros(Al & R) Ix;exact(address_queries x bs tx msg fence first ca R Al Ix). Qed.

(* Includes the account, storage directory and created-account rows. *)
Lemma reserved_address_key_row spec hp row:
Key x ->List.In spec tx_rows ->record_key_size spec=20 ->
gas_cell x tx(record_offset spec)=panSem.Word(table_address row) ->
heap_ptr_at x hp ->reusable_instance_ready x hp row ->resident_read_key hp row ca.
Proof.
intros(Al & owns & (top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _ & Group & _ & Bounds) & Own)
Member Size Slot H Ready.
pose proof(heap_fold x hp top H Ptr)as Eq;subst top.
destruct(row_binding_member x tx tx_rows fresh spec T Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R & Apart).
assert(Eq:row=actual)by(apply(reusable_address_unique x hp hp row actual Ready R);
pose proof(proj2 Field)as B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_ & _ & End).
refine(allocated_region_supplies_resident_query hp row ca 3 Al ltac:(lia) End _).
intros b len c n [-> ->] Seg;exact(Apart ca 24 c n Own Seg).
Qed.
End Keys.
End Qz256b.

Module Qz256c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qzd6b Qz1cc4 Qz22b1 Qz256a Qz242d Qz1f1f Qzdb Qz3 Qz18f1 Qz18f2 Qz1 Qz16f4 Qz1a85 Qzd57 Qz17 Qz2ff Qz7e Qzefa Qzf11 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz1175 Qzd66 Qz889.
Import Qz1ebf Qz256b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.

Lemma readable_reserved bs tx msg fence first (s:S) key:
readable_key bs tx msg fence first s key ->
separated_block_account_key bs key \/reserved_address_key s bs tx msg fence first key.
Proof. intros [K|(Al & _ & O)];[now left|right;exact(conj Al O)]. Qed.

Theorem account_journal_preserves_local_reserved (start en s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key:
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1d.entry_call start commit en ->has_word en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->(separated_block_account_key bs key \/reserved_address_key s bs tx msg fence first key) ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
journal_cache_gap log L item ->
Rows t /\Cache t /\
(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After At Addr Site Run Fields Read R Base Span C Gap.
pose proof R as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(H & Al & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & Gr & _).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(commit_jset_operands en s tx Code Site Ts)as(tab & arg & value & Dom & Slot & T & K & V).
pose proof(modify_state_commit_journal_key en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
refine(query_jset_cache_rows start s t 16 tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K V (or_introl eq_refl) (conj Dom Slot) R Base Span C Gap (reached_trans _ _ _ _ _ _ At Site) Run ltac:(lia) _).
intros top r P Id Tr.
pose proof(heap_fold s hp top H P)as Eq;subst top.
subst tab.
destruct Read as[Sep|Created].
2:{ right;exact(reserved_address_key_row s bs tx msg fence first key spec hp r Created Member eq_refl Slot H (proj1 Tr)). }
destruct(row_binding_member s tx tx_rows fresh spec Bind Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(reusable_address_unique s hp hp r actual (proj1 Tr)(proj1(proj1 Gr actual I)));
pose proof(proj2 Field)as B;change(gas_cell s tx 16=Word(table_address actual))in B;rewrite Slot in B;now injection B).
subst actual;change(table_bytes r=20)in Bytes.
destruct Sep as[Small|High].
- right;pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Layout & _) & _).
assert(SmallKey:w2n key+table_bytes r+7<=w2n(table_address r))by lia.
exact(proj2(relative_key_query s (table_address r) hp _ _ _ pos _ key _ _ Layout End Al (or_introl SmallKey))).
- left;rewrite Bytes;exact High.
Qed.

Theorem account_journal_preserves (start en s t:S) ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key:
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached Qz1d.entry_call start commit en ->has_word en(strlit "addr")key ->
reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->readable_key bs tx msg fence first s key ->
Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->
storage_cache_gap bs pl bo tx log msg fence L item ->
Rows t /\Cache t /\
(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After At Addr Site Run Fields Read R Base Span C Gap.
exact(account_journal_preserves_local_reserved start en s t ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key
M Before Low After At Addr Site Run Fields (readable_reserved _ _ _ _ _ _ _ Read) R Base Span C (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)).
Qed.
End Qz256c.

Module Qz256d.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz162 Qzd66 Qz889 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Definition runtime_cells {F}(s t:state 64 F)bs tx msg hp owns:=
(forall addr,contained_word bs 80 addr \/contained_word tx 72 addr \/contained_word msg 176 addr ->memory t addr=memory s addr) /\
forall old fresh warm,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall r b n addr,List.In r ((old++fresh)++warm) ->instance_segments r b n ->
contained_word b n addr ->memory t addr=memory s addr.

Lemma runtime_cells_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->runtime_cells s t bs tx msg hp (message_table_regions bs pl rows n bo arr tx log builder fence first) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte (Keep & Group).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;left;split;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;right;left;split;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;right;right;split;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
exact(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte (Group old fresh warm Block Tx Warm Gr)).
Qed.
End Qz256d.

Module Qz256e.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz162 Qzd66 Qz889 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.

Import Qz6b0 Qz256d Qzefc Qzf0a Qzefa Qz843 Qze5 Qz46 Qzdb.
Import List.
Import ListNotations.

Import Qzd78 Qzde9 Qz183 Qz1a51.
Definition stable_warm {F}(s t:state 64 F)msg:=
memaddrs t=memaddrs s /\be t=be s /\
(forall i,i=152 \/i=160 ->gas_cell t msg i=gas_cell s msg i) /\
forall hp,heap_ptr_at s hp ->exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop /\
forall ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->
(forall r,List.In r ws ->reusable_instance_ready s hp r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.

Lemma stable_warm_trans {F}(s t u:state 64 F)msg:
stable_warm s t msg ->stable_warm t u msg ->stable_warm s u msg.
Proof.
intros(D & B & H & A)(E & C & J & W).
refine(conj(eq_trans E D)(conj(eq_trans C B)(conj (fun i I=>eq_trans(J i I)(H i I)) _))).
intros hp P;destruct(A hp P)as(top & Pt & Le & Keep);destruct(W top Pt)as(stop & Ps & Le' & Last).
exists stop;split;[exact Ps|split;[lia|]].
intros ws Rows Live.
specialize(Keep ws Rows Live).
assert(Rows':List.Forall2(represents_block_row t msg)message_access_rows ws).
{ inversion Rows as[|? a ? ? Ha Tail];subst;inversion Tail as[|? b ? ? Hb End];subst;inversion End;subst.
constructor;[|constructor;[|constructor]];unfold represents_block_row,leaf_table_slot in *;
rewrite D,H by (cbn;auto);assumption. }
assert(Ready:forall r,List.In r ws ->reusable_instance_ready t top r).
{ intros r I;destruct(Live r I)as(Base & Width & Wide & Rep).
refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Rep Le Width eq_refl D B (Keep r I)). }
intros r I b len a Seg Cell;exact(eq_trans(Last ws Rows' Ready r I b len a Seg Cell)(Keep r I b len a Seg Cell)).
Qed.

Lemma stable_warm_data {F}(s t:state 64 F)msg:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->stable_warm s t msg.
Proof.
intros E G D B;refine(conj D(conj B(conj _ _))).
- intros i _;unfold gas_cell;now rewrite E.
- intros hp P;exists hp;split;[unfold heap_ptr_at;rewrite G;exact P|split;[lia|intros;now rewrite E]].
Qed.

Lemma stable_warm_heap {F}(s t:state 64 F)msg hp stop:
table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->stable_warm s t msg.
Proof.
intros[Ptr Pt Al Span BG TG D B K] Fit.
refine(conj D(conj B(conj _ _))).
- intros i I;unfold gas_cell;apply K;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h P;unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr as <-.
exists stop;split;[exact Pt|split;[lia|]].
intros ws Rows Live r InR b len a Seg [Low End].
pose proof(ready_segments_below s h r b len (Live r InR) Seg);apply K;lia.
Qed.
End Qz256e.

Module Qz256f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz6b5 Qz18eb Qzdb Qz3 Qz1 Qz46 Qz17 Qzefd Qzf0b Qz67b Qz9fd Qz657 Qz256e Qz6b0 Qz162 Qzd66 Qz889 Qz1e23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import lemmas.
Theorem stable_warm_set {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->owns fence (w2n first-w2n fence) ->
((List.In spec tx_rows /\gas_cell s tx(record_offset spec)=Word dst) \/
(List.In spec(block_rows++[account_index_table]) /\gas_cell s bs(record_offset spec)=Word dst)) ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->stable_warm s t msg.
Proof.
intros R Owner Hit M T K V Run.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(conj Dom(conj Byte(conj _ _))).
- assert(Target:exists q,List.In q((old++fresh)++warm) /\dst=table_address q).
{ destruct Hit as[(I & Slot)|(I & Slot)].
- destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (_ & Field) & _).
exists q;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|congruence].
- destruct(row_binding_member s bs _ _ spec Block I)as(xs & q & ys & Eq & (_ & Field) & _).
exists q;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|congruence]. }
destruct Target as(q & I & ->).
destruct(Bounds _ _ Owner)as(Lo & Size & Hi).
intros i Off;apply(reusable_set_segment s t hp q key value ret (proj1(proj1 Gr q I)) Ptr Max M T K V Run fence _ _ Lo Size Hi
(proj1(apart_as_segments owns q)(proj2(proj1 Gr q I)) _ _ Owner)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(setter_keeps_frontier (w2n hp)s t _ M (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
exists top;split;[exact Pt|split;[exact More|]].
destruct Hit as[(I & Slot)|(I & Slot)].
+ exact(transaction_set_keeps_warm_rows s t bs tx msg fence first owns spec dst key value ret R I Slot M T K V Run hp).
+ exact(block_set_keeps_warm_rows s t bs tx msg fence first owns spec dst key value ret R I Slot M T K V Run hp).
Qed.
End Qz256f.

Module Qz2570.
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
Import Qz993 Qzd6b Qz6b5 Qzdb Qz3 Qz1 Qz994 Qz17 Qzf17 Qz50 Qzd6c Qz5 Qz9fd Qz256e Qz256f Qz6b0 Qzd66 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma stable_warm_frame {F}(s t:state 64 F)msg:
state_frame t=state_frame s ->stable_warm s t msg.
Proof.
intro E;exact(stable_warm_data s t msg(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.

Lemma stable_account_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->has_word s(strlit "addr")addr ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
stable_warm s t msg.
Proof.
intros R0 M K Run.
pose proof R0 as(h0 & os & fs & ws & H0 & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx0 & _).
destruct(row_binding_member s tx tx_rows fs (Build_record_table 8 20 24 32) Tx0 (or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) TG Slot K Run)
as(en & fin & rv & Tab & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 8=Word(table_address item)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address item));rewrite Entry;exact(proj2 Slot). }
refine(stable_warm_trans s en t msg (stable_warm_frame _ _ _ Entry)
(stable_warm_trans en fin t msg _ (stable_warm_frame _ _ _ Exit))).
refine(stable_warm_set en fin bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
(Build_record_table 8 20 24 32) _ addr (n2w 1) rv
(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first Entry R0) _
(or_introl(conj (or_introl eq_refl) Cell)) Me Tab Key V Body).
right;auto.
Qed.

Lemma stable_block_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
stable_warm s t msg.
Proof.
intros R M Run.
pose proof R as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Bl & _).
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ os account_index_table Bl Mem)as(pre0 & item0 & post0 & _ & (Slot & _)).
destruct(returning_block_mark s t bs _ ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en bs 72=Word(table_address item0)).
{ change(gas_cell(state_frame en)bs 72=Word(table_address item0));rewrite Entry;exact(proj2 Slot). }
refine(stable_warm_trans s en t msg (stable_warm_frame _ _ _ Entry)
(stable_warm_trans en fin t msg _ (stable_warm_frame _ _ _ Exit))).
refine(stable_warm_set en fin bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
account_index_table _ key (n2w 1) rv
(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first Entry R) _
(or_intror(conj Mem Cell)) Me T K V Body).
right;auto.
Qed.
End Qz2570.

Module Qz2571.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qzd6b Qzdb Qz3 Qz18f1 Qz1 Qz46 Qzd57 Qz17 Qz1174 Qz2ff Qzd63 Qz7e Qz115a Qz1553 Qzddf Qz1eae Qzd6c Qz1705 Qz1a51 Qz67b Qz9fd Qz256e Qz2570 Qz256f Qz6b0 Qz162 Qz1175 Qz1173 Qz889.
Open Scope N_scope.
Lemma stable_warm_owned {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop buf bytes:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
message_table_regions bs pl rows n bo arr tx log builder fence first buf bytes ->
w2n buf+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+bytes<=w2n a) ->memory t a=memory s a) ->stable_warm s t msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & Warm & Gr & _) H P Le Own Before D B Keep.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(conj D(conj B(conj _ _))).
- intros off [->| ->];unfold gas_cell;apply Keep;try right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg [Low End].
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s hp hp msg _ _ _ Binding Warm Live (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _ (or_intror I)))as(Ready & Apart).

specialize(Apart buf bytes base len Own Seg).
pose proof(ready_segments_below s hp r base len Ready Seg).
unfold segment_apart in Apart;apply Keep;lia.
Qed.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem stable_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
stable_warm s t msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).

refine(stable_warm_trans s z t msg _ (stable_warm_trans z last t msg _ (stable_warm_frame last t msg End))).
- exact(stable_warm_owned s z bs pl rows n bo arr tx log builder msg fence first hp stop log journal_bytes Tables Ptr Stop (proj1 Span)
Own After Domain Byte (fun a Low Outside=>Write a (or_introl Low) ltac:(lia))).
- refine(stable_warm_set z last bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
account_row tab key value rv (proj1 Layout) _ (or_introl(conj Member Slot))
(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Visit) At) Tab Key Value Eval).
right;auto.
Qed.
End Qz2571.

Module Qz2572.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd6b Qz22b1 Qz2273 Qz1a59 Qz23fc Qz1a5b Qzdb Qz3 Qz18f1 Qz18f2 Qz1 Qzd57 Qz183 Qz17 Qzded Qz1174 Qz2ff Qzd63 Qz7e Qz115a Qzf17 Qz50 Qz51 Qzefa Qz18bb Qzddf Qz1eae Qzd6c Qz1172 Qz1ea9 Qz67b Qz9fd Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qze1d.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import Qz256b Qz256e Qz2570 Qz2571 Qz256f.
Theorem reserved_address_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
has_word en(strlit "addr")ca ->reserved_address_key s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations s t bs tx msg fence first /\
stable_warm s t msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(modify_state_commit_journal_key en s ca (proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:preserves_reservations s z bs tx msg fence first).
{ intros X RX;refine(proj1(relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(reserved_address_key_row z bs tx msg fence first ca account_row stop row
(reserved_address_key_keep s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot z base off(table_address q) ->truncate_row z stop q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(resident_tx_indexes z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(resident_tx_fields z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(runtime_msg_state_frame last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(read_indexes_state_frame last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(transaction_field_floor_frame s t tx Floor);intros spec MemberSpec.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell s tx(record_offset spec)).
rewrite End;change(gas_cell last tx(record_offset spec)=gas_cell s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(linked_transaction_field_data last t tx spec(f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key z (table_address row) ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & _).
exact(preserve_reservations_frame last t _ _ _ _ _ End X
(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- refine(stable_warm_trans s z t msg _ (stable_warm_trans z last t msg _ (stable_warm_frame last t msg End))).
+ exact(stable_warm_owned s z bs pl rows n bo arr tx log builder msg fence first hp stop log journal_bytes Tables Ptr Stop (proj1 Span)
Own After Domain Byte (fun a Low Outside=>Write a (or_introl Low) ltac:(lia))).
+ refine(stable_warm_set z last bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
account_row (table_address row) ca value rv (proj1 Layout) _ (or_introl(conj Member Slot))
MapZ Tab Key Value Eval).
right;auto.
Qed.
End Qz2572.

Module Qz2573.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz1ef1 Qz1cc4 Qz2276 Qz22b1 Qz256c Qz23fd Qz242d Qz1d6e Qz1f1f Qz2272 Qzdb Qz3 Qz18f2 Qz1eaf Qz1 Qz1a85 Qzd57 Qz17 Qzdfe Qz2ff Qz1179 Qz7e Qz115a Qz50 Qz51 Qz65a Qz1eb5 Qz1eb4 Qzd6c Qz1705 Qz5 Qz9fd Qz1d Qz9ec Qz6b7 Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qz18f4.
Import Qz256a.
Import Qz1ebf Qz256b Qz2572.
Open Scope N_scope.


Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem commit_journal_layout_local_reserved (start en t:S) floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached Qz1d.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->read_indexes u bs tx ->transaction_fields_after_record u tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
Rows v /\Cache v) ->
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->(separated_block_account_key bs ca \/reserved_address_key en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
(separated_block_account_key bs ca \/reserved_address_key st bs tx msg fence first ca) /\Rows st /\Cache st).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Read & Ru & Cu);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(transfer_data u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Read & Ru & Cu).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(account_journal_preserves_local_reserved start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv & Cv & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
destruct Read as[Sep|Created].
+ assert(Supported:forall z hp row key,has_word u(strlit "key")key ->
reached jset u (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold has_word in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+ destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & _).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(reserved_address_key_keep u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)].
destruct Read as[Sep|Created];[now left|right].
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0)))))))as(_ & _ & _ & _ & _ & Result).
exact Result.
Qed.

Theorem commit_journal_layout (start en t:S) floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached Qz1d.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
Rows en -> Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->read_indexes u bs tx ->transaction_fields_after_record u tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
Rows v /\Cache v) ->
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->readable_key bs tx msg fence first en ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap.
intros R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
exact(commit_journal_layout_local_reserved start en t floor kbuf address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M At Low Base Span (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)
R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr (readable_reserved _ _ _ _ _ _ _ CK) Run).
Qed.
End Qz2573.

Module Qz2574.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qz1cb6 Qz1eef Qz1cc4 Qz256a Qz2170 Qz2127 Qz1f1f Qz3 Qz2f5 Qz1 Qz17c0 Qz1718 Qz16f4 Qz1a85 Qzd57 Qz17 Qz2ff Qz7e Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Theorem directory_delete_cache_local {F}(start s t:state 64 F) key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")address ->has_word s(strlit "key")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
journal_cache_gap log L item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
reached Qz1d.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K (prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & _) & _) Base Span Cache Gap RM At Run.
pose proof Lay as(H & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct D as(h0 & r & rws & _ & _ & OuterId & Dir & _).
pose proof Dir as(_ & Slot & _ & _ & H0 & _ & J & Cap & (Tr & _) & _).
pose proof(heap_fold s hp h0 H H0)as ->.
assert(Tout:has_word s(strlit "t")(table_address r))by(rewrite OuterId;exact T).
pose proof(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 r Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 Tr))as Ir.
destruct(slot_write_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Base Span Gap Ext Lay)as(Gr & Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
set(active:=(old++fresh)++warm)in *.
set(rest:=remove_address r active).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:reusable_instance_group s hp owns(r::(L++rest))).
{ apply(group_sub s hp owns(L++active));[|exact Gr].
intros q [<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(remove_spec _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->table_address r<>table_address q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I)))]. }
assert(Post:forall top row,heap_ptr_at t top ->w2n hp<=w2n top ->table_address row=table_address r ->
reusable_instance_group t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\table_address q=table_address m).
{ intros m I;destruct(classic(table_address m=table_address r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply remove_spec;auto|reflexivity]. }
assert(G:reusable_instance_group t top owns(L++row::rest)).
{ apply(group_sub t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
exact(slot_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L (row::rest) ws item kb L
Lay Cache Base Span Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne). }
destruct(jdel_group Qz1d.entry_call start s t hp log r key rn ret owns (L++rest) M At H Fit J Cap N Tr Tout K Group Diff Bounds Log Run)
as(top & Pt & Grow & Gt & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top r Pt Grow eq_refl Gt Keep (run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_jdel,s)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run) Dom Byte).
Qed.

Theorem directory_delete_cache {F}(start s t:state 64 F) key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")address ->has_word s(strlit "key")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
88<=w2n ws ->w2n ws+40<=w2n bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
reached Qz1d.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K R Base Span C Gap.
exact(directory_delete_cache_local start s t key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K R Base Span C (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)).
Qed.
End Qz2574.

Module Qz2575.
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
Import alignment.
Import extra.
Import panProps.
Import Qzd6b Qzdb Qz3 Qz2f5 Qz1 Qzd68 Qzd5c Qz172e Qz172b Qz17bf Qz17c0 Qz17b5 Qz171c Qz16f4 Qz177e Qz1a85 Qzd64 Qzd57 Qz1614 Qz17aa Qz1622 Qz1639 Qze15 Qz17 Qz2ff Qzd63 Qz7e Qzefa Qzdeb Qz1633 Qz15f0 Qz11a1 Qzdee Qzdea Qz5 Qz67b Qz9fd Qz1612 Qz162 Qze55 Qze1d Qz4b.
Import lemmas.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Theorem jdel_directory_rows {F} root(start s t:state 64 F) addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached root start(function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")address ->has_word s(strlit "key")addr ->P s ->
(forall hp outer rws,transaction_storage_directory s tx hp log kbuf outer rws ->
w2n tx+72<=w2n(table_address outer) /\ordered_journal_updates(function_body guestFn_jdel)s log) ->
P t.
Proof.
intros P Ms Tx Low Before After At Run T K Live Ext.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & FloorKeep).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & Slot & _ & _ & H0 & _ & Jl & Jc & Sd & _).
pose proof(heap_fold s hp h0 H H0)as ->.
destruct(Ext hp outer rws Dir)as(TxO & Ord).
pose proof Sd as(TrO & LogO & _).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
set(G:=L++items)in *.
assert(Io:List.In outer items)by exact(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO)).
assert(IoG:List.In outer G)by(apply in_or_app;right;exact Io).
assert(Fit1:w2n rn+1<dimword 64)by(change journal_capacity with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Tout:has_word s(strlit "t")(table_address outer))by(rewrite Id;exact T).
assert(TgO:journal_targets s log(w2n rn)(known_journal_table s tx(table_address outer)rws)).
{ rewrite Id;apply(jt_registry s tx log address prior rws);[intros p0 Rp;apply Reg;exact Rp|exact Tg]. }
destruct(journal_delete_rollback_directory s t bs pl rows n bo arr tx log builder msg fence first hp outer rws kbuf addr ret rn
R Before After TxO M Tout K Dir N Cap TgO Ptr Keys Inner Low Ord Run)
as(top & c & Ht & Le & Nt & Capt & _ & Dir' & Tgt & Ptrt & Keyst & Innert).
set(Region:=fun b len=>(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q G /\table_address q<>table_address outer /\instance_segments q b len).
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,instance_segments q c0 k ->88<=w2n c0 /\24<=k /\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->contained_word b len x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_ & _ & B3);unfold contained_word in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_ & _ & B3).
pose proof(proj2(proj1 Gr q I)log journal_bytes b len Ol Sg)as Sp.
unfold contained_word,segment_apart in *;split;lia. }
assert(OutO:forall b len x,Region b len ->contained_word b len x ->~instance_cell outer x).
{ intros b len x Rg Cx(b' & n' & Sg & C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sq)]]].
- pose proof(proj2(proj1 Gr outer IoG)bs 80 b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)tx 72 b' n' Otx Sg)as Sp;unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr outer IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2 Gr outer q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold contained_word,segment_apart in *;lia. }
destruct(tx_dir_rows s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & NDa).
assert(Eo32:table_address outer=table_address f32)by(pose proof(proj2 Slot)as Sl;rewrite S32 in Sl;injection Sl as E0;exact(eq_sym E0)).
set(Q:=fun u:state 64 F=>owner_hist u tx log /\(forall b len x,Region b len ->contained_word b len x ->memory u x=memory s x) /\
exists stop,heap_ptr_at u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\truncate_row u stop outer).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox & Kx & stop & Px & Ax & Sx & Trx);split;[exact(hist_eqs x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold heap_ptr_at;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(truncate_row_data x y stop outer Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)TrO)))]]).
destruct(jdel_hist_actual_gen2 Q root start s t bs pl rows n bo arr tx log builder msg fence first hp rn address addr ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)
as(Ot & Kt & stop & Pt & At' & Span & Trt).
{ intros en u v Ncap OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:truncate_row en top0 outer).
{ apply(truncate_row_raise_bound en hp top0 outer);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp outer TrO DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp outer b len TrO Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(journal_before_linked_row s hp log outer TrO LogO log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Tn':has_word en(strlit "t")(table_address outer))by(rewrite Id;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+journal_bytes<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=journal_capacity).
{ rewrite<-(n2w_w2n rn)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;change journal_capacity with 524288 in Ncap;lia]. }
assert(TxCell:forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off).
{ intros off Lo;unfold gas_cell.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Wa:w2n(tx+n2w off)%w=w2n tx+off)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(Own:forall off r0,List.In off[16;48;64] ->gas_cell en tx off=Word(table_address r0) ->truncate_row en top0 r0 ->apart_from(instance_segments r0)outer).
{ intros off r0 Iof Gc Tr0.
assert(Ex:exists f,List.In f fresh /\gas_cell s tx off=Word(table_address f) /\table_address f<>table_address outer).
{ rewrite Eo32;cbn[List.In]in Iof;destruct Iof as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];
(split;[assumption|split;[assumption|]]);intro E0;rewrite E0 in NDa;
inversion NDa as[|x1 l1 N1 NDb];subst;inversion NDb as[|x2 l2 N2 NDc];subst;inversion NDc as[|x3 l3 N3 NDd];subst;
inversion NDd as[|x4 l4 N4 NDe];subst;cbn in *;tauto. }
destruct Ex as(f & If & Sf & Nf).
assert(IfG:List.In f G)by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;exact If).
destruct(O hp rn H N off Iof)as(r & Sr & Trw & Apl & _).
assert(Erf:r=f).
{ rewrite Sf in Sr;injection Sr as E0;exact(reusable_address_unique s hp hp r f(proj1 Trw)(proj1(proj1 Gr f IfG))(eq_sym E0)). }
subst r.
assert(Trf:truncate_row en top0 f).
{ apply(truncate_row_raise_bound en hp top0 f);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp f Trw DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp f b len Trw Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(Apl log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
rewrite TxCell in Gc by(cbn in Iof;destruct Iof as[<-|[<-|[<-|[]]]];lia).
rewrite Sf in Gc;injection Gc as Ea.
rewrite(reusable_address_unique en top0 top0 r0 f(proj1 Tr0)(proj1 Trf)(eq_sym Ea)).
exact(proj2 Gr outer f IoG IfG(fun E0=>Nf(eq_sym E0))). }
assert(ApTx:apart_from(fun b n0=>b=tx /\n0=72)outer)by(intros b n0 c0 k[-> ->]Sg;exact(proj2(proj1 Gr outer IoG)tx 72 c0 k Otx Sg)).
split;[|split].
- exact(nonowner_hist_fwd en u tx log(rn+n2w 1)%w top0 outer addr v true OHen H0e A0e(proj2 S0e)Cen Men(proj1 Tre)Tn' Kn
(fun Hf=>ltac:(discriminate Hf))Tx TxTop Low LogTop Cc
ApTx
(journal_before_linked_row s hp log outer TrO LogO)Own Run2 Cu).
- pose proof(runtime_delete_writes en u outer top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x Rg Cx;rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1 & B2);exact(OldEn x B1 B2).
- destruct(linked_member_delete en u top0 outer v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct & Lt).
exists top0;split;[unfold heap_ptr_at in *;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq & Wq & Wide & _);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
pose proof Dir' as(Ts' & _ & _ & Atp & Htp & Ltp & _).
pose proof(heap_fold t stop top Pt Htp)as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qz2f5.run_keeps_key _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ts,Ts';reflexivity).
destruct(rt_member_replace3 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L outer outer top Lay Gr Ne Io Pt At' Span Gbs Gts Dom Byt Kt
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt & Et).
exists prior;split;[exists c|exact FloorKeep];refine(conj Nt(conj Capt(conj _(conj _(conj Rt(conj Ot(conj Et Cv))))))).
- exists top,outer,rws;split;[exact Reg|split;[lia|split;[exact Id|split;[exact Dir'|split;[exact Ptrt|split;[exact Keyst|exact Innert]]]]]].
- rewrite<-Id;apply(jt_registry t tx log(table_address outer)rws prior);[intros p0 Rp;apply Reg;exact Rp|exact Tgt].
Qed.
End Qz2575.

Module Qz2576.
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
Import Qzd6b Qz1eef Qz1cc4 Qz1a80 Qz1a87 Qz1a56 Qzdb Qz3 Qz2a5 Qz1 Qz1713 Qz171d Qz16f4 Qz1a85 Qzd57 Qz260 Qz17 Qzdfe Qzded Qz1aa7 Qz390 Qzefa Qzefd Qz1a52 Qzdea Qzf0b Qz1172 Qz5 Qz67b Qz1181 Qz9fd Qz9ec Qz1a91 Qz6b0 Qzf80 Qz162 Qz9f7 Qz1175 Qzd66 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma scan_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_htab_set,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_htab_set)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.




Lemma scan_mutable {F}(s t:state 64 F) bs tx msg fence first(owns:word 64->N->Prop) hp0 row key tab ret:
runtime_tables_owning s bs tx msg fence first owns ->List.In row tx_rows ->
mapped s ->has_word s(strlit "t")tab ->gas_cell s tx(record_offset row)=Word tab ->
has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
List.In (record_offset row) [8;24;40;56] -> heap_ptr_at s hp0 ->mutable_cells s t tx hp0.
Proof.
intros Tables Member M T Field Key V Body.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
pose proof(proj2 Slot)as WordAt;rewrite Field in WordAt;injection WordAt as ->.
pose proof(proj1(proj1 Group item In))as Re.
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(heap_fold s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(reusable_address_unique s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
assert(Ne:table_address item<>table_address q).
{ rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite <-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(reusable_set_segment s t hp item key (n2w 1) ret Re H Limit M T Key V Body b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Theorem scan_mark_layout {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws row kb tab ret:
let buf:=block_key_address bs in
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>cache_prefix st ws row kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->storage_key_order bs tx ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s tx 24=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")buf ->
has_word s(strlit "value")(n2w 1) ->Rows s ->Cache s ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Rows t /\Cache t.
Proof.
intros buf RowsP Cache M Order After (Ready & Index & Floor & Links) Field T K V Rows Prefix Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;now left).
destruct(Links spec Member)as(hp & item & H & Slot & Row).
change(gas_cell s tx 24=Word(table_address item))in Slot.
rewrite Slot in Field;injection Field as <-.
pose proof Ready as(h & _ & _ & _ & Ptr & Al & Limit & _).
pose proof(heap_fold s hp h H Ptr)as E;subst h.
assert(Size:table_bytes item=52).
{ destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first spec (table_address item) Ready Member Slot)
as(h & actual & Hp & _ & Addr & Binding & Actual & _).
pose proof(heap_fold s hp h H Hp)as E;subst h.
rewrite <-(reusable_address_unique s hp hp actual item Actual (proj1 Row) Addr).
exact(proj1(proj2 Binding)). }
assert(Query:supported_set_key(table_address item)(array_order(table_arrays_at item))
(array_capacity(table_arrays_at item))buf hp(table_bytes item)).
{ left;left;apply(installed_storage_key_below_transaction_field s bs tx spec item Floor Member (proj2 Order) Slot);lia. }
split.
2:{ exact(cache_supported_set s t ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields spec item hp buf (n2w 1) ret
Prefix Member Slot Row H Al Limit Query M T K V Run). }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first O transaction_fields spec item hp buf (n2w 1) ret
Tables BsR TxR MsgR Member Slot Row H Al Limit Query M T K V Run)
as(stop & target & Stop & (Grow & _) & _ & _ & _ & Own & Keep).
pose proof(scan_mutable s t bs tx msg fence first O hp spec buf _ ret Tables Member M T Slot K V Run
(or_intror(or_introl eq_refl)) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Stop Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
clear Al.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Stop Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(scan_journal_globals s t _ (proj1 M) Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz2576.

Module Qz2577.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz1f1b Qz1cc4 Qz1d6f Qz1f0f Qzdb Qz3 Qz1ead Qz17ad Qz1 Qz2f4 Qz17e Qz1a85 Qz117a Qzd57 Qz17 Qzdfe Qz942 Qz944 Qz945 Qz19d Qz31f Qzeaf Qz7e Qz1eab Qz51 Qz5 Qz1181 Qz9ec Qz1eb3 Qz6b7 Qz1a2 Qz18f4.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.


Theorem scan_prefix_layout {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L ws item kb:
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>cache_prefix st ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Rows en ->Cache en ->reached clear_storage en storage_clear_delete_call caller ->
(forall z t ret tab,reached clear_storage en table_set z ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
gas_cell z tx 24=Word tab ->has_word z(strlit "t")tab ->has_word z(strlit "key")(block_key_address bs) ->
has_word z(strlit "value")(n2w 1) ->Rows z ->Cache z ->
evaluate(table_set,z)=(Some(panSem.Return ret),t) ->Rows t /\Cache t) ->
Rows caller /\Cache caller.
Proof.
intros Rows Cache Map (Ready & Reads & Floor & Linked) Order Key High After R0 C0 At Setter.
set(P:=fun s=>Rows s /\Cache s).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Rs & Cs);split.
- refine(operand_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rs).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- exact(cache_data_eq s t ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Cs). }
assert(Seed:P en)by exact(conj R0 C0).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site storage_clear_delete_call=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en storage_clear_delete_call caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables & Indexes & Ordered & Links & _).
pose proof(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl (conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Rz & Cz).
exact(Setter z t ret tab Entered Tz Field T (clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter) V Rz Cz Run).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Rz & Cz).
split.
* exact(key_buffer_rows z t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
(proj1 Order) High After Names Domain Byte Words Rz).
* exact(cache_code_key_frame z t ws item kb bs pl rows n bo arr tx log builder msg fence first Cz Order Names Domain Byte Words).
Qed.
End Qz2577.

Module Qz2578.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1f1b Qz1cc4 Qz2573 Qz2574 Qz2575 Qz2576 Qz2577 Qz1d6f Qz242d Qz1f1f Qzd62 Qzdb Qz3 Qz17a7 Qz1ead Qz1 Qz2527 Qz1a85 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz1eb3 Qz6b7 Qz6b0.
Import Qz256a.
Import Qz1ebf Qz256b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L (x:S)=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb (x:S)=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(function_body guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).



(* Also used by the direct destroy_storage call in the child prelude,
   where there is no enclosing modify_state_commit. *)
Theorem clear_layout_local start u t ret L ws item kb:
mapped start ->reached Qz1d.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall a b:S,memory_globals b=memory_globals a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte (Ra & Ca);split.
- refine(operand_rows a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- exact(cache_data_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(returning_storage_clear_cut u t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same u t Early Domain Byte(conj Ru Cu)).
- assert(Pre:P caller).
{ refine(scan_prefix_layout u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(scan_mark_layout x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered) Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z (f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz & Cz).
refine(Same last t(f_equal (@memory_globals _) Exit)(f_equal memaddrs Exit)(f_equal be Exit)_).
pose proof Init as(Ready & Reads & Floor & Links).
destruct(indexed_storage_clear_reached_call_with_message u caller storage_clear_delete_call(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
pose proof(indexed_transfer_tables_same_data caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:gas_cell z tx 32=gas_cell u tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_delete_operands u z tx (proj1(path_mapped _ _ _ _ M Visit)) Seen Ts)
as(tab & addr & _ & Slot & T & K).
rewrite <-Eq in Slot.
pose proof Rz as(prior & (rn & State) & _).
pose proof State as(_ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Field) & _) & _) & _).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
destruct(directory_delete_facts z addr bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(path_mapped _ _ _ _ M Path) Before After High T K (ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))
as(_ & _ & _ & Updates).
pose proof(jdel_directory_rows Qz1d.entry_call start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
M ltac:(lia) ltac:(lia) Before After Path Eval T K Rz Updates)as Last.
split;[exact Last|].
pose proof Last as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(directory_delete_cache_local start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb
M Before ltac:(lia) After T K Rz Base Span Cz Gap RM Path Eval).
Qed.

Theorem clear_layout start u t ret L ws item kb:
mapped start ->reached Qz1d.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap.
exact(clear_layout_local start u t ret L ws item kb
M Visit Base Span (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)).
Qed.

Theorem commit_layout_local_reserved start u t ret ca L ws item kb:
mapped start ->reached Qz1d.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->(separated_block_account_key bs ca \/reserved_address_key u bs tx msg fence first ca) ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After (RM & Index & Floor & All) Key Ru Cu Arg Read Run.
pose proof Ru as(_ & (_ & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(commit_journal_layout_local_reserved start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M Visit ltac:(lia) Base Span Gap Ru Cu _ (path_mapped _ _ _ _ M Visit) RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
exact(clear_layout_local start x y v L ws item kb M (reached_trans _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After (conj R(conj I(conj F Links))) Installed Rx Cx Eval).
Qed.

Theorem commit_layout_local start u t ret ca L ws item kb:
mapped start ->reached Qz1d.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
journal_cache_gap log L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->readable_key bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After Live Key Ru Cu Arg Read Run.
exact(commit_layout_local_reserved start u t ret ca L ws item kb M Visit Base Span Gap Order High After Live Key Ru Cu Arg
(Qz256c.readable_reserved _ _ _ _ _ _ _ Read) Run).
Qed.

Theorem commit_layout start u t ret ca L ws item kb:
mapped start ->reached Qz1d.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L u ->Cache ws item kb u ->
has_word u(strlit "addr")ca ->readable_key bs tx msg fence first u ca ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
Rows L t /\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap.
exact(commit_layout_local start u t ret ca L ws item kb
M Visit Base Span (journal_cache_of_storage bs pl bo tx log msg fence L item Gap)).
Qed.
End Loss.
End Qz2578.

Module Qz2579.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qzd6b Qz1cc4 Qz2348 Qz2345 Qz20b9 Qzd62 Qz1714 Qz16f4 Qz436 Qz1a85 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma fresh_row_frame {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,log_row_cell bs tx msg log (L++(old++fresh)++warm) a ->memory t a=memory s a) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep (stop & Pt & At & Span).
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r & b & len & I & Seg & Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r (in_or_app _ _ _(or_intror I)) b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(cold_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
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

(* The fresh allocator proof only needs the bounds on old cells. It does
   not need an active stack while the child message is being built. *)
Theorem fresh_layout {F}(x z:state 64 F)hp stop bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb:
let builder:=BuilderKeyBuffer buf in
fresh_output x z hp stop ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Out Floor WsLow Before After Rows Cache.
split.
2:{ exact(fresh_cache x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor ws item kb WsLow Cache). }
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After (fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out) _ (fresh_globals _ _ _ _ Out (strlit "bs")ltac:(discriminate)) (fresh_globals _ _ _ _ Out (strlit "ts")ltac:(discriminate)) _ (ex_intro _ stop(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))))).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(fresh_low _ _ _ _ Out);
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qz2579.

Module Qz257a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzd6b Qz1ef0 Qz1cc4 Qz22b1 Qz2186 Qz242d Qz253a Qz253b Qz6b5 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz22 Qzd57 Qz1192 Qz183 Qz17 Qzc30 Qz60f Qzd63 Qz7e Qz12f9 Qz115a Qzefa Qz1a3 Qz116a Qzd6c Qz5 Qz1181 Qz9fd Qz1d Qz6b0 Qz162 Qzd66 Qz889 Qze1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.

Import ListNotations.
Local Opaque evaluate guestAst guest_table.
Lemma transfer_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\ read_indexes s bs tx ->w2n key+27<=w2n bs+80 ->lookup_key s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Theorem transfer_getter_layout input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo items key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
let C:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables y bs pl rows n bo arr tx log builder msg fence first ->
has_word y(strlit "addr")key ->readable_key bs tx msg fence first y key ->
R y ->C y ->R z /\C z.
Proof.
intros D start main builder R C Sys Path U P Run Bound Work Sponge Before After (Tables & Ix & _) A Key Rows Cache.
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key (conj Tables Ix) Low)|now left]. }
destruct(key_facts_of_lookup y bs tx key Ix Mode)as(Kp & Kb).
split.
+ exact(get_account_rows input ctxt s0 k y z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run Bound Sponge Before After key Kp Kb A Rows).
+ exact(get_account_cache input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run Bound Work Sponge key Kp Kb A Cache).
- assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(created_key_reads y bs tx msg fence first key
New Ix)as(Tx & Bl).
split.
+ exact(resident_getter_rows input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v
D M0 Sys Path U P Rows Before After Sponge Tx Bl A Run Bound).
+ exact(resident_getter_cache input ctxt s0 k lower sys y z ws item kb bs pl rows n bo arr tx log builder msg fence first key v
D M0 Sys Path U P Cache Work Sponge Tx Bl A Run Bound).
Qed.
End Qz257a.

Module Qz257b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz117d Qz123 Qz464 Qz2a0 Qzdb Qz3 Qz1 Qz1176 Qz17 Qzc43 Qz2ff Qz50 Qz51 Qz19d Qz7e Qz684 Qz5 Qz1181 Qz130 Qz162 Qzde9 Qz1a2 Qz117e Qz8c Qz4b.

Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem receiver_balance_heap_keys {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);intros name Diff;rewrite Names,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
exact Exit.
Qed.
End Qz257b.

Module Qz257c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1099.
Import Qz3 Qz1eb6 Qz1 Qz1eba Qz1eb9 Qzd57 Qz797 Qz191 Qz17 Qzdfe Qz2ff Qz321 Qz945 Qz51 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz9ec Qz6b7 Qz1a2.

Import Qz257b.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qz109a Qz1eb7 Qz1180 Qz117f Qzde9 Qz162 Qz4b Qz12c7 Qz944 Qz45b.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qzd95 Qz50.
Local Opaque guest_table.
Theorem transfer_heap_keys {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(receiver_balance_heap_keys s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qz257c.

Module Qz257d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qz1cc4 Qz2223 Qz226f Qz221e Qz24bf Qz22b1 Qz24c1 Qz2578 Qz2579 Qz2564 Qz2420 Qz2566 Qz2345 Qz21b1 Qz242d Qz221d Qz2275 Qz2222 Qz1a59 Qz1f41 Qz257a Qz257c Qz2272 Qz2157 Qzd62 Qz3 Qz1eb6 Qz1 Qz12c7 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz12f9 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz18f4 Qz1eb8 Qz1ec3.
Import Qz2565.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem transfer_layout input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->Step en ->R en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
Step fin.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>Step x /\ R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qz1cc4.cache_prefix origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qz12f9.witness_cache_after_workspaces start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
refine(proj1 (_:P fin)).
apply(transfer_heap_keys en fin P value M (conj Initial(conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Old & Tables & Word);split.
{ apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x (_ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My (Old & (Tables & Idx & Floor & Links) & Word) Frame Upper Keys;split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte (fun a _=>Below a) Upper)
Sponge (proj1(Work ws item Prefix)) Before After Rows Cache). }
split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(transfer_trans en x y bs tx msg fence first Word (conj _ (relocation_heap x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(covered_frame x y tx msg hp top Ptr Pt (proj1 Span)
Dom Byte (marked_links x tx Links) _).
exact(record_frame_heap x y bs pl rows n bo arr tx log builder msg fence first hp Tables (proj1 Post)
Ptr Dom Byte (fun a _=>Early a)).
- intros site args Here x body ls rt r y At (Old & Tables & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\transfer_step z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ exact(conj(covered_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(getter_relocation input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(created_getter_transfer input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(transfer_getter_layout input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time (Work ws item Prefix) Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(transfer_trans en x y bs tx msg fence first Word
(transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen (Old & Ready & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K)]. }
destruct(readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
split.
{ pose proof(transfer_table_bindings_at_reached en u move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,has_word u(strlit "addr")key /\readable_key bs tx msg fence first u key).
{ destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)]. }
destruct Addr as(key & A & Read).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run). }
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End Qz257d.

Module Qz257e.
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
Import Qz1e66 Qz1d6c Qz2564 Qz2566 Qz2437 Qz226a Qz24bd Qz242d Qz1a59 Qz1f41 Qz257d Qz109f Qz1502 Qzd59 Qzd62 Qz3 Qz2f5 Qz1 Qz437 Qz436 Qz1bf Qz46b Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz17 Qzdfe Qz2ff Qz60f Qz9e5 Qz19d Qz31f Qz1db0 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec Qz6b7.
Import Qz2565.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_packet_layout input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->Step t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(transfer_layout input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem destruct_move_layout input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Step z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(move_packet_layout input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)).
Qed.
End Qz257e.

Module Qz257f.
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
Import Qz1cb5 Qz1d6c Qz2265 Qz226f Qz24bf Qz22b1 Qz2233 Qz24c3 Qz24bb Qz2267 Qz2260 Qz225e Qz24bd Qz242d Qz2275 Qz2286 Qz2222 Qz2287 Qz1a59 Qz2272 Qz109f Qz3 Qz1 Qz436 Qz1bf Qz46 Qz1ebf Qz1192 Qz191 Qz17 Qz946 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1b0a Qz1a3 Qz5 Qz67b Qz1181 Qz100d Qz1d Qz162 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem emit_relocation_step input ctxt initial k main start (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark emit_phrase x opcode h ->
relocation_step o x bs tx msg fence first.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(indexed_transfer_tables_same_data o h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Io)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
set(Pred:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u /\relocation_step o u bs tx msg fence first).
refine(proj2(before_destruct_emit h x ev J M (proj1(proj1(proj1(proj2(proj2 B))))) Fr
(conj Init (relocation_frame o h _ _ _ _ _ Eq)) _ _ _ At)).
- intros u z E (T & A);split.
* exact(indexed_transfer_tables_same_data u z _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)T).
* exact(relocation_trans o u z _ _ _ _ _ A (relocation_frame u z _ _ _ _ _ E)).
- intros u z Op _ (T & A);split;[exact(transfer_operand u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G & Dm & Byte & W).
pose proof(proj1 T)as(hp & _ & _ & _ & H & Al & Cap & _).
refine(relocation_trans o u z _ _ _ _ _ A (relocation_heap u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
* unfold heap_ptr_at;now rewrite G.
* split;[apply N.le_refl|exact Cap].
* intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.

intros site x f args body ls rt z v At Here Name En Call (Tables & Prev).
enough (Both:Pred z /\relocation_step x z bs tx msg fence first)
by exact(conj(proj1 Both)(relocation_trans o x z _ _ _ _ _ Prev (proj2 Both))).
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Into) R Call)). }
destruct Name as[<-|Name].
{ destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj T (proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
split;[exact(destruct_warm_transfer x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
split.
* exact(alive_transfer_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Sep eq_refl
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
* pose proof(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _ (proj1 Ty) (proj1(proj2 Ty)) Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj1(proj2 Ty)) Mode)as(Tx & Bl).
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty)).
+ destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
split.
* exact(readable_getter_transfer input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D (reached_trans _ _ _ _ _ _ Visit Atx) Here U P Mx Tables Ax Key Floor En Call Bound).
* destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:transfer_step c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(covered_getter input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl K Tc)
(getter_relocation input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(created_getter_transfer input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor eq_refl
(created_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) K) Tc)). }
exact(relocation_trans x c z _ _ _ _ _ (relocation_frame x c _ _ _ _ _ eq_refl) (proj2 Cov)).
Qed.
End Qz257f.
