module

public import LiebMasterReductionLean.LowTimeCert

@[expose] public section
noncomputable section
namespace Lieb
namespace Low
namespace Cert

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem chunk_1 : Box.Covered Ufn ⟨0, 170000000000, 12500000000, 25000000000, 0, 25000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 12500000000
    (.cutY 6250000000
     .empty
     (.cutY 9375000000
      .empty
      (.cutY 10937500000
       .empty
       (.cutY 11718750000
        .empty
        (.cutY 12109375000
         .empty
         (.cutX 18750000000
          (.cutY 12304687500
           .empty
           (.cutY 12402343750
            .empty
            (.cutY 12451171875
             .empty
             (.cutY 12475585937
              .empty
              (.cutX 15625000000
               (.cutY 12487792968
                .empty
                (.cutY 12493896484
                 .empty
                 (.cutX 14062500000
                  (.cutY 12496948242
                   .empty
                   (.cutY 12498474121
                    .empty
                    (.cutX 13281250000
                     (.cutY 12499237060
                      .empty
                      (.cutY 12499618530
                       .empty
                       (.cutX 12890625000
                        (.cutY 12499809265
                         .empty
                         (.cutY 12499904632
                          .empty
                          (.cutX 12695312500
                           (.cutY 12499952316
                            .empty
                            (.cutY 12499976158
                             .empty
                             (.cutX 12597656250
                              (.cutY 12499988079
                               .empty
                               (.cutY 12499994039
                                .empty
                                (.cutX 12548828125
                                 (.cutY 12499997019
                                  .empty
                                  (.cutY 12499998509
                                   .empty
                                   (.cutX 12524414062
                                    (.cutY 12499999254
                                     .empty
                                     (.cutX 12512207031
                                      (.cutX 12506103515
                                       (.cutX 12503051757
                                        (.cutX 12501525878
                                         (.cutX 12500762939
                                          (.cutX 12500381469
                                           (.cutX 12500190734
                                            (.cutX 12500095367
                                             (.cutX 12500047683
                                              (.cutX 12500023841
                                               (.cutX 12500011920
                                                (.cutX 12500005960
                                                 (.cutX 12500002980
                                                  (.cutX 12500001490
                                                   (.cutX 12500000745
                                                    (.cutT 85000000000
                                                     (.cutT 42500000000
                                                      (.constLeaf none 7 0 0 0 0)
                                                      (.constLeaf none 8 0 0 0 0))
                                                     (.cutT 127500000000
                                                      (.constLeaf none 9 0 0 0 0)
                                                      (.constLeaf none 10 1 0 1 0)))
                                                    .empty)
                                                   .empty)
                                                  .empty)
                                                 .empty)
                                                .empty)
                                               .empty)
                                              .empty)
                                             .empty)
                                            .empty)
                                           .empty)
                                          .empty)
                                         .empty)
                                        .empty)
                                       .empty)
                                      .empty))
                                    .empty)))
                                 .empty)))
                              .empty)))
                           .empty)))
                        .empty)))
                     .empty)))
                  .empty)))
               .empty)))))
          .empty))))))
    (.cutT 85000000000
     (.cutX 18750000000
      (.cutY 18750000000
       (.cutT 42500000000
        (.linLeaf none 8 0 0 0 0 1064343750000)
        (.linLeaf none 8 0 0 0 0 1064343750000))
       (.linLeaf none 9 0 0 0 0 1077212500000))
      (.linLeaf none 9 0 0 0 0 1083646875000))
     (.cutT 127500000000
      (.cutX 17775000000
       (.cutY 17775000000
        (.linLeaf none 9 0 0 0 0 1062336225000)
        (.linLeaf none 10 0 0 1 0 1075204975000))
       (.cutY 17775000000
        (.linLeaf none 10 1 0 0 0 1075204975000)
        (.linLeaf none 10 1 0 1 0 1088073725000)))
      (.linLeaf none 11 1 0 1 0 1077212500000))))
    (by decide +kernel)

theorem chunk_11 : Box.Covered Ufn ⟨170000000000, 285000000000, 31100000000, 490000000000, 0, 25000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    .empty
    (by decide +kernel)

theorem chunk_12 : Box.Covered Ufn ⟨170000000000, 285000000000, 31100000000, 76100000000, 25000000000, 60000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 227500000000
    (.cutX 60000000000
     (.cutT 198750000000
      (.cutY 31100000000
       (.linLeaf (some 1) 16 2 1 1 1 1148862196788)
       (.linLeaf (some 1) 18 2 1 2 1 1184168414322))
      (.linLeaf (some 2) 19 2 1 2 1 1171715804665))
     (.cutY 31100000000
      .empty
      (.cutY 45550000000
       .empty
       (.linLeaf (some 2) 23 2 1 2 2 1235177645348))))
    (.cutT 256250000000
     (.cutX 60000000000
      (.cutY 53243750000
       (.cutX 53243750000
        (.cutT 241875000000
         (.linLeaf (some 2) 19 2 1 2 1 1155629954401)
         (.cutY 46496484375
          (.cutX 46496484375
           (.linLeaf (some 3) 19 2 1 2 1 1139986043457)
           (.linLeaf (some 3) 21 3 1 2 1 1160612532722))
          (.cutX 46496484375
           (.linLeaf (some 3) 21 2 1 3 1 1166334065211)
           (.constLeaf (some 3) 23 3 1 3 1))))
        (.cutX 56621875000
         (.linLeaf (some 3) 21 3 1 2 1 1176040218522)
         .empty))
       (.cutX 53243750000
        (.linLeaf (some 2) 22 2 1 3 1 1184816899799)
        (.linLeaf (some 2) 24 3 1 3 1 1211762356632)))
      (.cutY 53243750000
       .empty
       (.linLeaf (some 2) 25 3 1 3 2 1232905252340)))
     (.cutX 60000000000
      (.cutY 39335937500
       (.cutX 39335937500
        (.cutT 270625000000
         (.linLeaf (some 4) 19 2 1 2 1 1124872966042)
         (.cutY 31762109375
          (.cutX 31762109375
           (.constLeaf (some 6) 20 2 1 2 1)
           (.linLeaf (some 6) 20 3 1 2 1 1117092007710))
          (.cutX 31762109375
           (.constLeaf (some 6) 21 2 1 3 1)
           (.linLeaf (some 5) 21 3 1 3 1 1129642946599))))
        (.cutY 32167968750
         .empty
         (.cutT 270625000000
          (.linLeaf (some 4) 21 3 1 2 1 1157324929752)
          (.linLeaf (some 4) 22 3 1 3 1 1154850924868))))
       (.cutX 39335937500
        (.cutT 270625000000
         (.linLeaf (some 4) 21 2 1 3 1 1156341446597)
         (.cutX 31762109375
          (.linLeaf (some 4) 22 2 1 3 1 1147315293520)
          (.linLeaf (some 4) 22 3 1 3 1 1154483049914)))
        (.cutT 270625000000
         (.linLeaf (some 3) 23 3 1 3 1 1182166127271)
         (.linLeaf (some 4) 24 3 1 3 1 1179084348544))))
      (.cutY 39335937500
       .empty
       (.cutT 270625000000
        (.linLeaf (some 3) 25 3 1 3 2 1215400797861)
        (.linLeaf (some 4) 26 3 1 3 2 1211306167999))))))
    (by decide +kernel)

theorem chunk_17 : Box.Covered Ufn ⟨170000000000, 285000000000, 76100000000, 490000000000, 25000000000, 60000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    .empty
    (by decide +kernel)

theorem chunk_18 : Box.Covered Ufn ⟨170000000000, 285000000000, 76100000000, 490000000000, 60000000000, 105000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 131100000000
    (.cutT 227500000000
     (.cutX 105000000000
      (.cutY 76100000000
       (.linLeaf (some 1) 27 3 2 2 2 1307867272343)
       (.linLeaf (some 1) 29 3 2 3 2 1351413075594))
      (.cutY 76100000000
       .empty
       (.linLeaf (some 1) 32 3 2 3 3 1404709699540)))
     (.cutX 108243750000
      (.cutX 105000000000
       (.cutT 256250000000
        (.linLeaf (some 2) 30 3 2 3 2 1322060546751)
        (.cutY 94335937500
         (.cutX 94335937500
          (.cutT 270625000000
           (.linLeaf (some 2) 30 3 2 3 2 1295487222971)
           (.cutY 86762109375
            (.cutX 86762109375
             (.linLeaf (some 3) 30 3 2 3 2 1276076937449)
             (.linLeaf (some 3) 31 4 2 3 2 1292089608100))
            (.cutX 86762109375
             (.linLeaf (some 3) 32 3 2 4 2 1306433048743)
             (.constLeaf (some 3) 34 4 2 4 2))))
          (.cutY 77167968750
           .empty
           (.linLeaf (some 3) 33 4 2 3 2 1329927226591)))
         (.cutX 94335937500
          (.linLeaf (some 3) 33 3 2 4 2 1328977080662)
          (.linLeaf (some 3) 35 4 2 4 2 1354688710654))))
       (.cutY 82500000000
        .empty
        (.cutY 93750000000
         .empty
         (.cutT 256250000000
          (.constLeaf (some 2) 34 3 2 3 3)
          (.cutT 270625000000
           (.constLeaf (some 2) 35 4 2 3 3)
           (.constLeaf (some 3) 36 4 2 4 3))))))
      .empty))
    .empty)
    (by decide +kernel)

theorem chunk_23 : Box.Covered Ufn ⟨170000000000, 285000000000, 191100000000, 490000000000, 160000000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 220000000000
    (.cutX 256100000000
     (.cutT 227500000000
      (.cutY 191100000000
       (.cutX 220000000000
        (.constLeaf (some 1) 55 5 4 4 4)
        .empty)
       (.cutT 198750000000
        (.constLeaf (some 1) 60 5 4 5 4)
        (.constLeaf (some 1) 62 5 4 5 4)))
      (.cutX 233243750000
       (.cutY 168243750000
        .empty
        (.cutX 220000000000
         (.linLeaf (some 3) 57 5 4 5 4 1709181956254)
         (.linLeaf (some 3) 59 5 4 5 5 1746572111702)))
       .empty))
     .empty)
    (.cutX 256100000000
     (.cutY 285000000000
      (.cutT 227500000000
       (.cutX 220000000000
        (.cutT 198750000000
         (.constLeaf (some 1) 64 5 5 5 4)
         (.constLeaf (some 1) 65 5 5 5 4))
        (.constLeaf (some 1) 69 5 5 5 5))
       (.cutX 233243750000
        (.cutT 256250000000
         (.cutT 241875000000
          (.constLeaf (some 2) 67 5 5 5 4)
          (.constLeaf (some 2) 68 5 5 5 4))
         (.cutX 219335937500
          (.cutT 270625000000
           (.constLeaf (some 2) 67 5 5 6 4)
           (.constLeaf (some 3) 68 5 5 6 4))
          (.constLeaf (some 3) 70 6 5 6 4)))
        (.cutT 256250000000
         (.constLeaf (some 2) 70 6 5 5 5)
         (.constLeaf (some 3) 72 6 5 6 5))))
      (.cutY 350000000000
       (.cutT 227500000000
        (.cutT 198750000000
         (.constLeaf (some 1) 75 5 6 6 4)
         (.constLeaf (some 1) 76 5 6 6 4))
        (.cutX 233243750000
         (.cutT 256250000000
          (.constLeaf (some 2) 75 5 6 6 4)
          (.cutT 270625000000
           (.constLeaf (some 2) 76 5 6 7 4)
           (.constLeaf (some 3) 77 5 6 7 4)))
         (.constLeaf (some 3) 79 6 6 6 5)))
       (.cutT 227500000000
        (.cutY 391100000000
         (.constLeaf (some 1) 80 5 7 7 4)
         (.constLeaf (some 1) 88 5 7 8 4))
        (.cutY 368243750000
         (.constLeaf (some 3) 81 5 7 7 4)
         (.cutT 256250000000
          (.constLeaf (some 2) 87 5 7 8 4)
          (.constLeaf (some 3) 87 5 7 8 4))))))
     (.cutY 285000000000
      (.cutX 321100000000
       (.cutT 227500000000
        (.cutT 198750000000
         (.constLeaf (some 1) 75 6 5 5 5)
         (.constLeaf (some 1) 76 6 5 5 5))
        (.cutX 298243750000
         (.cutT 256250000000
          (.constLeaf (some 2) 75 6 5 5 5)
          (.constLeaf (some 3) 77 6 5 6 5))
         .empty))
       .empty)
      (.cutX 321100000000
       (.cutY 350000000000
        (.cutT 227500000000
         (.constLeaf (some 1) 83 6 6 6 5)
         (.cutT 256250000000
          (.constLeaf (some 2) 85 6 6 6 5)
          (.constLeaf (some 3) 86 6 6 7 5)))
        (.cutY 420000000000
         (.cutT 227500000000
          (.constLeaf (some 1) 91 6 7 7 5)
          (.cutT 256250000000
           (.constLeaf (some 2) 92 6 7 7 5)
           (.constLeaf (some 3) 94 6 7 7 5)))
         (.constLeaf (some 2) 98 6 8 8 5)))
       (.cutY 350000000000
        (.cutX 391100000000
         (.cutT 227500000000
          (.constLeaf (some 1) 91 7 6 6 6)
          (.constLeaf (some 3) 94 7 6 6 6))
         .empty)
        (.cutX 391100000000
         (.cutT 227500000000
          (.constLeaf (some 1) 103 7 7 7 6)
          (.constLeaf (some 3) 104 7 7 7 6))
         (.cutT 227500000000
          (.constLeaf (some 1) 110 8 7 7 7)
          (.constLeaf (some 3) 109 8 7 7 7))))))))
    (by decide +kernel)

theorem chunk_31 : Box.Covered Ufn ⟨313750000000, 342500000000, 0, 25000000000, 121560937500, 138775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 6560937500
    (.cutT 328125000000
     (.cutY 130167968750
      (.cutT 320937500000
       (.cutX 3280468750
        (.cutT 317343750000
         (.linLeaf (some 6) 29 2 3 5 0 1221292339611)
         (.linLeaf (some 6) 29 2 3 5 0 1220759063721))
        (.linLeaf (some 6) 30 2 3 5 0 1225877886564))
       (.cutX 1999121094
        (.linLeaf (some 6) 30 2 3 5 0 1218493271312)
        (.cutT 324531250000
         (.linLeaf (some 6) 30 3 3 5 0 1224365792348)
         (.linLeaf (some 6) 30 3 3 5 0 1223771315484))))
      (.cutT 320937500000
       (.cutT 317343750000
        (.linLeaf (some 5) 30 2 3 5 0 1237710464428)
        (.cutX 4292944336
         (.linLeaf (some 6) 30 2 3 5 0 1235310164331)
         (.linLeaf (some 6) 31 3 3 5 0 1240664088667)))
       (.cutT 324531250000
        (.cutX 1999121094
         (.linLeaf (some 6) 30 2 3 5 0 1233050744532)
         (.linLeaf (some 6) 31 3 3 5 0 1238119043164))
        (.linLeaf (some 6) 31 3 3 5 0 1235803490173))))
     (.cutT 335312500000
      (.cutT 331718750000
       (.cutT 329921875000
        (.linLeaf (some 6) 30 3 3 5 0 1228212536800)
        (.linLeaf (some 6) 31 3 3 5 0 1227903199234))
       (.cutT 333515625000
        (.linLeaf (some 6) 31 3 3 5 0 1227587231832)
        (.linLeaf (some 6) 31 3 3 5 0 1227264900495)))
      (.cutT 338906250000
       (.cutT 337109375000
        (.linLeaf (some 6) 31 3 3 5 0 1226936462069)
        (.linLeaf (some 6) 31 3 3 5 0 1226602164680))
       (.cutT 340703125000
        (.linLeaf (some 6) 31 3 3 5 0 1226262248061)
        (.cutT 341601562500
         (.linLeaf (some 6) 31 3 3 5 0 1226126533253)
         (.linLeaf (some 6) 31 3 3 5 0 1225953048170))))))
    (.cutT 328125000000
     (.cutT 320937500000
      (.cutT 317343750000
       (.cutT 315546875000
        (.linLeaf (some 4) 31 3 3 5 0 1251103112120)
        (.linLeaf (some 4) 31 3 3 5 0 1250556264996))
       (.cutT 319140625000
        (.linLeaf (some 5) 31 3 3 5 0 1250063770939)
        (.linLeaf (some 5) 31 3 3 5 0 1249694743931)))
      (.cutT 324531250000
       (.cutT 322734375000
        (.linLeaf (some 5) 31 3 3 5 0 1249318031642)
        (.linLeaf (some 5) 31 3 3 5 0 1248933956554))
       (.cutX 15780468750
        (.cutT 326328125000
         (.linLeaf (some 6) 31 3 3 5 0 1241170956315)
         (.linLeaf (some 6) 31 3 3 5 0 1240874093924))
        (.linLeaf (some 6) 32 3 3 5 0 1256079945247))))
     (.cutT 335312500000
      (.cutT 331718750000
       (.cutT 329921875000
        (.cutT 329023437500
         (.linLeaf (some 6) 32 3 3 5 0 1248407212914)
         (.linLeaf (some 6) 32 3 3 5 0 1248298102328))
        (.linLeaf (some 6) 32 3 3 5 0 1247982829312))
       (.cutT 333515625000
        (.linLeaf (some 6) 32 3 3 5 0 1247747758580)
        (.linLeaf (some 6) 32 3 3 5 0 1247502939778)))
      (.cutT 338906250000
       (.cutT 337109375000
        (.linLeaf (some 6) 32 3 3 5 0 1247248723904)
        (.linLeaf (some 6) 33 3 3 5 0 1246985450394))
       (.cutT 340703125000
        (.linLeaf (some 6) 33 3 3 5 0 1246713447544)
        (.linLeaf (some 6) 33 3 3 5 0 1246433032891))))))
    (by decide +kernel)

theorem chunk_37 : Box.Covered Ufn ⟨313750000000, 342500000000, 6560937500, 25000000000, 138775000000, 160000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 328125000000
    (.cutT 320937500000
     (.cutT 317343750000
      (.linLeaf (some 4) 33 3 3 5 0 1283464861520)
      (.cutT 319140625000
       (.linLeaf (some 5) 33 3 3 5 0 1282993951916)
       (.linLeaf (some 5) 33 3 3 5 0 1282576328799)))
     (.cutT 324531250000
      (.cutT 322734375000
       (.linLeaf (some 5) 33 3 3 5 0 1282150008349)
       (.linLeaf (some 5) 34 3 3 5 0 1281715355514))
      (.cutT 326328125000
       (.linLeaf (some 6) 34 3 3 5 0 1281366687204)
       (.linLeaf (some 6) 34 3 3 5 0 1281136277559))))
    (.cutT 335312500000
     (.cutT 331718750000
      (.cutT 329921875000
       (.linLeaf (some 6) 34 3 3 5 0 1280893561016)
       (.linLeaf (some 6) 34 3 3 5 0 1280638977052))
      (.cutT 333515625000
       (.linLeaf (some 6) 34 3 3 5 0 1280372950530)
       (.linLeaf (some 6) 34 3 3 5 0 1280095892242)))
     (.cutT 338906250000
      (.cutT 337109375000
       (.linLeaf (some 6) 34 3 3 5 0 1279808199408)
       (.linLeaf (some 6) 35 3 3 5 0 1279510256164))
      (.cutT 340703125000
       (.linLeaf (some 6) 35 3 3 5 0 1279202434038)
       (.linLeaf (some 6) 35 3 3 5 0 1278885092385)))))
    (by decide +kernel)

theorem chunk_39 : Box.Covered Ufn ⟨328125000000, 342500000000, 0, 6560937500, 160000000000, 186560937500⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 177333984375
    (.cutX 3280468750
     (.cutY 168666992187
      (.cutT 335312500000
       (.cutT 331718750000
        (.cutT 329921875000
         (.linLeaf (some 6) 34 3 4 5 0 1282263882877)
         (.linLeaf (some 6) 34 3 4 5 0 1282008056941))
        (.cutT 333515625000
         (.linLeaf (some 6) 34 3 4 5 0 1281740732625)
         (.linLeaf (some 6) 34 3 4 5 0 1281462322725)))
       (.cutT 338906250000
        (.linLeaf (some 6) 35 3 4 5 0 1280679991875)
        (.linLeaf (some 6) 35 3 4 5 0 1280056205234)))
      (.cutT 335312500000
       (.cutT 331718750000
        (.linLeaf (some 6) 35 3 4 5 0 1296520504719)
        (.cutY 174962670899
         (.linLeaf (some 6) 35 3 4 5 0 1293941999326)
         (.linLeaf (some 6) 36 3 4 6 0 1301285667838)))
       (.cutY 172565527344
        (.cutT 338906250000
         (.linLeaf (some 6) 35 3 4 5 0 1291304842274)
         (.cutY 170142553711
          (.linLeaf (some 6) 36 3 4 5 0 1288613237410)
          (.linLeaf (some 6) 36 3 4 6 0 1291902339121)))
        (.cutT 338906250000
         (.linLeaf (some 6) 36 3 4 6 0 1298633264941)
         (.linLeaf (some 6) 36 3 4 6 0 1297969578727)))))
     (.cutY 168666992187
      (.cutT 335312500000
       (.cutT 331718750000
        (.linLeaf (some 6) 35 3 4 5 0 1287374787591)
        (.linLeaf (some 6) 35 3 4 5 0 1286823088441))
       (.cutT 338906250000
        (.linLeaf (some 6) 35 3 4 5 0 1286227628477)
        (.linLeaf (some 6) 35 3 4 5 0 1285591512701)))
      (.cutT 335312500000
       (.cutT 331718750000
        (.linLeaf (some 6) 35 3 4 5 0 1302090375450)
        (.cutY 174962670899
         (.linLeaf (some 6) 36 3 4 5 0 1299501177076)
         (.linLeaf (some 6) 36 3 4 6 0 1306844845589)))
       (.cutY 172565527344
        (.cutT 338906250000
         (.linLeaf (some 6) 36 3 4 5 0 1296852478876)
         (.cutY 170142553711
          (.linLeaf (some 6) 36 3 4 5 0 1294148544877)
          (.linLeaf (some 6) 36 3 4 6 0 1297437646588)))
        (.cutT 338906250000
         (.linLeaf (some 6) 36 3 4 6 0 1304180901543)
         (.linLeaf (some 6) 36 3 4 6 0 1303504886193))))))
    (.cutT 335312500000
     (.cutT 331718750000
      (.linLeaf (some 6) 36 3 4 6 0 1314496403609)
      (.linLeaf (some 6) 37 3 4 6 0 1313892636661))
     (.cutT 338906250000
      (.linLeaf (some 6) 37 3 4 6 0 1313240978876)
      (.linLeaf (some 6) 37 3 4 6 0 1312544828300))))
    (by decide +kernel)

theorem chunk_43 : Box.Covered Ufn ⟨313750000000, 342500000000, 0, 25000000000, 203775000000, 220000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 6560937500
    (.cutT 328125000000
     (.cutX 3280468750
      (.cutT 320937500000
       (.cutT 317343750000
        (.linLeaf (some 4) 38 2 4 6 0 1366460943447)
        (.linLeaf (some 5) 39 2 4 6 0 1365127212857))
       (.cutT 324531250000
        (.cutX 1999121094
         (.linLeaf (some 5) 39 2 4 6 0 1362926378477)
         (.linLeaf (some 5) 39 3 4 6 0 1365722623209))
        (.linLeaf (some 6) 39 3 4 6 0 1363182937844)))
      (.cutT 320937500000
       (.cutX 4920703125
        (.cutT 317343750000
         (.linLeaf (some 4) 39 2 4 6 0 1370683452327)
         (.cutX 4292944336
          (.linLeaf (some 5) 39 2 4 6 0 1368797627862)
          (.linLeaf (some 5) 39 3 4 6 0 1370200008230)))
        (.linLeaf (some 5) 39 2 4 6 0 1371761359777))
       (.cutT 324531250000
        (.linLeaf (some 5) 39 3 4 6 0 1369611078203)
        (.linLeaf (some 6) 39 3 4 6 0 1368762589039))))
     (.cutT 335312500000
      (.cutT 331718750000
       (.linLeaf (some 6) 40 3 4 6 0 1365331256782)
       (.linLeaf (some 6) 40 3 4 6 0 1364629897608))
      (.cutT 338906250000
       (.linLeaf (some 6) 40 3 4 6 0 1363872906575)
       (.linLeaf (some 6) 40 3 4 6 0 1363064230985))))
    (.cutT 328125000000
     (.cutT 320937500000
      (.linLeaf (some 5) 40 3 4 6 0 1388911486882)
      (.cutT 324531250000
       (.linLeaf (some 5) 40 3 4 6 0 1388124629000)
       (.linLeaf (some 6) 41 3 4 6 0 1387233639628)))
     (.cutT 335312500000
      (.linLeaf (some 6) 41 3 4 6 0 1385267616356)
      (.linLeaf (some 6) 42 3 4 6 0 1383635721709))))
    (by decide +kernel)

theorem chunk_49 : Box.Covered Ufn ⟨285000000000, 342500000000, 0, 25000000000, 338775000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 313750000000
    (.cutY 350000000000
     (.cutX 23775000000
      (.cutX 11887500000
       (.cutT 299375000000
        (.cutT 292187500000
         (.linLeaf (some 3) 52 2 6 8 0 1618160026696)
         (.linLeaf (some 4) 52 2 6 8 0 1613409609138))
        (.cutT 306562500000
         (.linLeaf (some 4) 53 2 6 8 0 1608551451460)
         (.cutX 11019433594
          (.linLeaf (some 4) 53 2 6 8 0 1602732832672)
          (.constLeaf (some 4) 54 3 6 8 0))))
       (.cutT 299375000000
        (.linLeaf (some 4) 53 2 6 8 0 1633359677286)
        (.cutX 15374609375
         (.linLeaf (some 4) 54 2 6 8 0 1615950975649)
         (.linLeaf (some 4) 55 3 6 8 0 1626176866357))))
      (.cutT 299375000000
       (.constLeaf (some 4) 55 3 6 8 0)
       (.linLeaf (some 4) 55 3 6 8 0 1634456840495)))
     (.cutX 23775000000
      (.cutX 11887500000
       (.cutT 299375000000
        (.cutT 292187500000
         (.linLeaf (some 3) 55 2 7 8 0 1679917580253)
         (.linLeaf (some 4) 56 2 7 8 0 1671060648421))
        (.cutT 306562500000
         (.linLeaf (some 4) 56 2 7 8 0 1662053004196)
         (.cutX 11019433594
          (.linLeaf (some 4) 56 2 7 8 0 1652037454084)
          (.linLeaf (some 4) 57 3 7 8 0 1662276155915))))
       (.cutT 299375000000
        (.linLeaf (some 4) 57 2 7 8 0 1694559128461)
        (.cutX 15374609375
         (.linLeaf (some 4) 57 2 7 8 0 1668940323545)
         (.linLeaf (some 4) 58 3 7 8 0 1679166214253))))
      (.cutT 299375000000
       (.linLeaf (some 4) 58 3 7 8 0 1706023097082)
       (.linLeaf (some 4) 58 3 7 8 0 1687446188388))))
    (.cutY 350000000000
     (.cutX 6560937500
      (.cutT 328125000000
       (.cutT 320937500000
        (.linLeaf (some 5) 53 2 6 8 0 1593900263662)
        (.cutX 1999121094
         (.linLeaf (some 6) 54 2 6 8 0 1586591423145)
         (.linLeaf (some 6) 54 3 6 8 0 1592162838674)))
       (.cutT 335312500000
        (.linLeaf (some 6) 54 3 6 8 0 1588335769581)
        (.linLeaf (some 6) 55 3 6 8 0 1585843730407)))
      (.cutT 328125000000
       (.cutT 320937500000
        (.linLeaf (some 5) 55 3 6 8 0 1615253261243)
        (.linLeaf (some 6) 55 3 6 8 0 1611694720195))
       (.cutT 335312500000
        (.linLeaf (some 6) 56 3 6 8 0 1609488702209)
        (.linLeaf (some 6) 56 3 6 8 0 1606907064646))))
     (.cutX 6560937500
      (.cutT 328125000000
       (.cutT 320937500000
        (.linLeaf (some 5) 56 2 7 8 0 1638985783492)
        (.cutX 1999121094
         (.linLeaf (some 6) 56 2 7 8 0 1627542372172)
         (.linLeaf (some 6) 57 3 7 8 0 1633113787701)))
       (.cutT 335312500000
        (.linLeaf (some 6) 57 3 7 8 0 1625191780053)
        (.linLeaf (some 6) 57 3 7 8 0 1618526044117)))
      (.cutT 328125000000
       (.cutT 320937500000
        (.linLeaf (some 5) 58 3 7 8 0 1660338781073)
        (.linLeaf (some 6) 58 3 7 8 0 1652645669222))
       (.cutT 335312500000
        (.linLeaf (some 6) 58 3 7 8 0 1646344712681)
        (.linLeaf (some 6) 58 3 7 8 0 1639589378357))))))
    (by decide +kernel)

theorem chunk_53 : Box.Covered Ufn ⟨313750000000, 342500000000, 25000000000, 78775000000, 61560937500, 78775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 60000000000
    (.cutX 42500000000
     (.cutT 328125000000
      (.cutT 320937500000
       (.linLeaf (some 6) 27 3 2 4 1 1180975715415)
       (.linLeaf (some 6) 27 3 2 4 1 1179974777168))
      (.cutT 335312500000
       (.linLeaf (some 6) 28 3 2 4 1 1178892069746)
       (.linLeaf (some 6) 28 3 2 4 1 1177740425678)))
     (.cutX 51250000000
      (.cutT 328125000000
       (.cutT 320937500000
        (.linLeaf (some 6) 28 3 2 4 1 1202876717075)
        (.linLeaf (some 6) 29 3 2 4 1 1201800489572))
       (.cutT 335312500000
        (.linLeaf (some 6) 29 3 2 4 1 1200628707281)
        (.cutX 47565527344
         (.linLeaf (some 6) 29 3 2 4 1 1196575006525)
         (.linLeaf (some 6) 30 4 2 4 1 1203690539806))))
      (.cutT 328125000000
       (.cutT 320937500000
        (.linLeaf (some 6) 29 3 2 4 1 1217015532587)
        (.cutX 56999121094
         (.linLeaf (some 6) 29 3 2 4 1 1213668153263)
         (.linLeaf (some 6) 30 4 2 4 1 1220847759352)))
       (.cutT 335312500000
        (.cutX 52333984375
         (.linLeaf (some 6) 30 3 2 4 1 1208946428554)
         (.linLeaf (some 6) 30 4 2 4 1 1215630735914))
        (.linLeaf (some 6) 31 4 2 4 1 1213407261993)))))
    (.cutX 61560937500
     (.cutT 328125000000
      (.cutT 320937500000
       (.linLeaf (some 6) 30 3 2 4 2 1225718737725)
       (.linLeaf (some 6) 30 4 2 4 2 1224582057879))
      (.cutT 335312500000
       (.linLeaf (some 6) 31 4 2 4 2 1223333911652)
       (.linLeaf (some 6) 31 4 2 4 2 1221991190261)))
     (.cutT 328125000000
      (.cutT 320937500000
       (.linLeaf (some 5) 31 4 2 4 2 1240131132265)
       (.linLeaf (some 6) 31 4 2 4 2 1238546365195))
      (.cutT 335312500000
       (.linLeaf (some 6) 32 4 2 4 2 1237481330494)
       (.linLeaf (some 6) 32 4 2 4 2 1236475420588)))))
    (by decide +kernel)

theorem chunk_57 : Box.Covered Ufn ⟨313750000000, 342500000000, 60000000000, 61560937500, 78775000000, 121560937500⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 105000000000
    (.cutT 328125000000
     (.cutT 320937500000
      (.linLeaf (some 5) 32 3 2 4 2 1260793501395)
      (.linLeaf (some 6) 32 4 2 4 2 1259285107310))
     (.cutT 335312500000
      (.linLeaf (some 6) 33 4 2 4 2 1258350020589)
      (.linLeaf (some 6) 34 4 2 4 2 1257255716273)))
    (.cutT 328125000000
     (.linLeaf (some 5) 35 3 3 4 2 1294933348068)
     (.cutY 112333984375
      (.linLeaf (some 6) 35 4 3 4 2 1284753283624)
      (.linLeaf (some 6) 36 4 3 5 2 1298668456230))))
    (by decide +kernel)

theorem chunk_59 : Box.Covered Ufn ⟨313750000000, 342500000000, 25000000000, 78775000000, 121560937500, 138775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 60000000000
    (.cutX 42500000000
     (.cutT 328125000000
      (.cutT 320937500000
       (.linLeaf (some 5) 33 3 3 5 1 1280011199218)
       (.cutT 324531250000
        (.linLeaf (some 5) 33 3 3 5 1 1279444671804)
        (.linLeaf (some 6) 34 3 3 5 1 1278803171074)))
      (.cutT 335312500000
       (.linLeaf (some 6) 34 3 3 5 1 1277387659954)
       (.linLeaf (some 6) 35 3 3 5 1 1276212717088)))
     (.cutT 328125000000
      (.cutX 51250000000
       (.cutT 320937500000
        (.linLeaf (some 5) 35 3 3 5 1 1302431846678)
        (.linLeaf (some 6) 35 3 3 5 1 1300682622077))
       (.linLeaf (some 5) 36 3 3 5 1 1314812404828))
      (.cutX 52333984375
       (.cutX 47416992187
        (.cutT 335312500000
         (.linLeaf (some 6) 35 3 3 5 1 1296355064971)
         (.linLeaf (some 6) 36 3 3 5 1 1295099781051))
        (.linLeaf (some 6) 37 3 3 5 1 1302559656552))
       (.linLeaf (some 6) 37 4 3 5 1 1313132410999))))
    (.cutT 328125000000
     (.cutX 61560937500
      (.linLeaf (some 5) 37 3 3 5 2 1323547964231)
      (.linLeaf (some 5) 38 4 3 5 2 1339454386687))
     (.linLeaf (some 6) 39 4 3 5 2 1335349226702)))
    (by decide +kernel)

theorem chunk_62 : Box.Covered Ufn ⟨285000000000, 342500000000, 25000000000, 78775000000, 268775000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 338775000000
    (.cutT 313750000000
     (.cutX 60000000000
      (.cutY 285000000000
       (.cutT 299375000000
        (.linLeaf (some 4) 49 3 5 7 1 1558466848912)
        (.linLeaf (some 4) 50 3 5 7 1 1549488398464))
       (.cutX 42500000000
        (.cutT 299375000000
         (.linLeaf (some 4) 52 3 6 7 1 1604366437293)
         (.cutY 330374609375
          (.linLeaf (some 4) 52 3 6 7 1 1587423858881)
          (.linLeaf (some 4) 55 3 6 8 1 1633682304542)))
        (.linLeaf (some 4) 54 3 6 7 1 1623183182405)))
      (.cutY 285000000000
       (.linLeaf (some 4) 53 3 5 7 2 1594245310626)
       (.linLeaf (some 4) 56 3 6 7 2 1654309091932)))
     (.cutX 61560937500
      (.cutY 321560937500
       (.cutX 60000000000
        (.cutY 285000000000
         (.cutT 328125000000
          (.linLeaf (some 5) 51 3 5 7 1 1541178428998)
          (.cutX 52333984375
           (.linLeaf (some 6) 51 3 5 7 1 1530283412427)
           (.constLeaf (some 6) 55 4 5 7 1)))
         (.cutT 328125000000
          (.linLeaf (some 5) 54 3 6 7 1 1585899356914)
          (.cutX 52333984375
           (.cutY 312333984375
            (.linLeaf (some 6) 54 3 6 7 1 1566883441025)
            (.linLeaf (some 6) 56 3 6 8 1 1597603426288))
           (.cutY 312333984375
            (.linLeaf (some 6) 56 4 6 7 1 1596291863175)
            (.constLeaf (some 6) 59 4 6 8 1)))))
        (.cutY 285000000000
         (.linLeaf (some 6) 54 3 5 7 2 1564329379858)
         (.linLeaf (some 6) 57 3 6 7 2 1608438768564)))
       (.cutX 60000000000
        (.cutX 42500000000
         (.cutT 328125000000
          (.linLeaf (some 5) 56 3 6 8 1 1616632005361)
          (.linLeaf (some 6) 57 3 6 8 1 1611557328735))
         (.linLeaf (some 6) 59 3 6 8 1 1637446798902))
        (.linLeaf (some 6) 60 3 6 8 2 1653374645240)))
      (.cutY 285000000000
       (.linLeaf (some 6) 55 4 5 7 2 1580018288916)
       (.cutY 321560937500
        (.linLeaf (some 6) 58 4 6 7 2 1624127677622)
        (.linLeaf (some 6) 61 4 6 8 2 1669063554298)))))
    (.cutT 313750000000
     (.cutX 60000000000
      (.cutY 350000000000
       (.cutT 299375000000
        (.linLeaf (some 4) 56 3 6 8 1 1676494361891)
        (.linLeaf (some 4) 57 3 6 8 1 1665618387572))
       (.cutT 299375000000
        (.linLeaf (some 4) 60 3 7 8 1 1737693813065)
        (.linLeaf (some 4) 60 3 7 8 1 1718607735466)))
      (.cutY 350000000000
       (.linLeaf (some 4) 60 3 6 8 2 1710082603146)
       (.linLeaf (some 4) 64 3 7 8 2 1770146384452)))
     (.cutX 61560937500
      (.cutX 60000000000
       (.cutY 350000000000
        (.cutX 42500000000
         (.cutT 328125000000
          (.linLeaf (some 5) 57 3 6 8 1 1640725946367)
          (.linLeaf (some 6) 58 3 6 8 1 1635452984608))
         (.linLeaf (some 6) 60 3 6 8 1 1661211265759))
        (.cutX 42500000000
         (.cutT 328125000000
          (.linLeaf (some 5) 60 3 7 8 1 1685446874282)
          (.linLeaf (some 6) 61 3 7 8 1 1672053013204))
         (.linLeaf (some 6) 63 3 7 8 1 1705320654466)))
       (.cutY 350000000000
        (.constLeaf (some 6) 62 3 6 8 2)
        (.linLeaf (some 6) 64 3 7 8 2 1721248500804)))
      (.cutY 350000000000
       (.linLeaf (some 6) 62 4 6 8 2 1692828021155)
       (.linLeaf (some 6) 65 4 7 8 2 1736937409861)))))
    (by decide +kernel)

theorem chunk_70 : Box.Covered Ufn ⟨342500000000, 371250000000, 0, 25000000000, 60000000000, 102693750000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 81346875000
    (.cutT 356875000000
     (.cutT 349687500000
      (.cutT 346093750000
       (.linLeaf (some 7) 26 3 2 4 0 1143433376260)
       (.linLeaf (some 7) 26 3 2 4 0 1143139755541))
      (.cutT 353281250000
       (.linLeaf (some 7) 27 3 2 4 0 1142828235153)
       (.linLeaf (some 7) 27 3 2 4 0 1142500069803)))
     (.cutT 364062500000
      (.cutT 360468750000
       (.linLeaf (some 7) 27 3 2 4 0 1142156435975)
       (.linLeaf (some 7) 28 3 2 4 0 1141798437167))
      (.cutX 12500000000
       (.linLeaf (some 8) 27 3 2 4 0 1131624259418)
       (.linLeaf (some 8) 29 3 2 4 0 1151568313340))))
    (.cutX 12500000000
     (.cutT 356875000000
      (.cutY 92020312500
       (.cutT 349687500000
        (.linLeaf (some 7) 28 3 2 4 0 1159983940236)
        (.linLeaf (some 7) 28 3 2 4 0 1159264698752))
       (.cutX 6250000000
        (.cutT 349687500000
         (.linLeaf (some 7) 28 3 2 4 0 1172462378870)
         (.cutY 97718652344
          (.linLeaf (some 7) 29 3 2 4 0 1167997384629)
          (.linLeaf (some 7) 29 3 2 5 0 1176579635734)))
        (.cutT 349687500000
         (.linLeaf (some 7) 29 3 2 4 0 1182415006185)
         (.cutY 97718652344
          (.linLeaf (some 7) 29 3 2 4 0 1177993789580)
          (.linLeaf (some 7) 30 3 2 5 0 1186504985074)))))
      (.cutY 92640234375
       (.cutT 364062500000
        (.linLeaf (some 7) 29 3 2 4 0 1158944568102)
        (.cutY 87458496094
         (.linLeaf (some 8) 29 3 2 4 0 1154400366517)
         (.linLeaf (some 8) 30 3 2 5 0 1163372862579)))
       (.cutT 364062500000
        (.linLeaf (some 7) 30 3 2 5 0 1176044265573)
        (.linLeaf (some 7) 30 3 2 5 0 1175153784888))))
     (.cutT 356875000000
      (.cutY 92020312500
       (.cutT 349687500000
        (.linLeaf (some 7) 29 3 2 4 0 1179972243080)
        (.linLeaf (some 7) 29 3 2 4 0 1179233518393))
       (.cutX 18750000000
        (.cutT 349687500000
         (.linLeaf (some 7) 30 3 2 4 0 1192276919991)
         (.cutY 97718652344
          (.linLeaf (some 7) 30 3 2 4 0 1187904060808)
          (.linLeaf (some 7) 31 3 2 5 0 1196344200692)))
        (.cutT 349687500000
         (.linLeaf (some 7) 30 3 2 4 0 1202048120289)
         (.cutY 97718652344
          (.linLeaf (some 7) 31 3 2 4 0 1197728198314)
          (.linLeaf (some 7) 31 3 2 5 0 1206097282587)))))
      (.cutY 92640234375
       (.cutT 364062500000
        (.linLeaf (some 7) 30 3 2 4 0 1178867612527)
        (.cutY 87458496094
         (.linLeaf (some 7) 30 3 2 4 0 1174146557514)
         (.linLeaf (some 7) 31 3 2 5 0 1183117989503)))
       (.cutT 364062500000
        (.linLeaf (some 7) 31 3 2 5 0 1195695898611)
        (.linLeaf (some 7) 32 3 2 5 0 1194773327880))))))
    (by decide +kernel)

theorem chunk_76 : Box.Covered Ufn ⟨342500000000, 371250000000, 12500000000, 25000000000, 105000000000, 160000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 132500000000
    (.cutT 356875000000
     (.cutT 349687500000
      (.cutT 346093750000
       (.cutT 344296875000
        (.linLeaf (some 6) 32 3 3 5 0 1231896080566)
        (.linLeaf (some 6) 32 3 3 5 0 1231616907120))
       (.cutT 347890625000
        (.linLeaf (some 6) 32 3 3 5 0 1231330649030)
        (.linLeaf (some 6) 32 3 3 5 0 1231037568384)))
      (.cutT 353281250000
       (.cutT 351484375000
        (.linLeaf (some 6) 33 3 3 5 0 1230737918810)
        (.linLeaf (some 6) 33 3 3 5 0 1230431945758))
       (.cutT 355078125000
        (.linLeaf (some 6) 33 3 3 5 0 1230119886782)
        (.linLeaf (some 7) 33 3 3 5 0 1229844177055))))
     (.cutT 364062500000
      (.cutT 360468750000
       (.cutT 358671875000
        (.linLeaf (some 7) 33 3 3 5 0 1229749706421)
        (.linLeaf (some 7) 33 3 3 5 0 1229645025300))
       (.linLeaf (some 7) 34 3 3 5 0 1229194832980))
      (.cutX 18750000000
       (.cutT 367656250000
        (.linLeaf (some 7) 33 3 3 5 0 1223720668216)
        (.linLeaf (some 7) 34 3 3 5 0 1223421260632))
       (.linLeaf (some 7) 34 3 3 5 0 1233398063616))))
    (.cutT 356875000000
     (.cutT 349687500000
      (.cutT 346093750000
       (.linLeaf (some 6) 35 3 3 5 0 1277756249652)
       (.linLeaf (some 6) 35 3 3 5 0 1277065169392))
      (.cutT 353281250000
       (.linLeaf (some 6) 36 3 3 5 0 1276342419513)
       (.linLeaf (some 6) 36 3 3 5 0 1275590324344)))
     (.cutY 157640234375
      (.cutX 18750000000
       (.cutY 145070117187
        (.cutT 364062500000
         (.cutT 360468750000
          (.linLeaf (some 7) 35 3 3 5 0 1257644572029)
          (.linLeaf (some 7) 35 3 3 5 0 1257381727925))
         (.linLeaf (some 7) 36 3 3 5 0 1256277395047))
        (.cutT 364062500000
         (.linLeaf (some 7) 37 3 3 5 0 1277820126699)
         (.cutY 152458496094
          (.linLeaf (some 7) 37 3 3 5 0 1272840148259)
          (.linLeaf (some 7) 38 3 3 6 0 1283271582965))))
       (.cutT 364062500000
        (.linLeaf (some 7) 37 3 3 5 0 1277761796523)
        (.cutY 152458496094
         (.linLeaf (some 7) 37 3 3 5 0 1272781960826)
         (.linLeaf (some 7) 38 3 3 6 0 1293644830237))))
      (.cutT 364062500000
       (.linLeaf (some 7) 38 3 3 6 0 1295439576729)
       (.linLeaf (some 7) 38 3 3 6 0 1294716597387)))))
    (by decide +kernel)

theorem chunk_81 : Box.Covered Ufn ⟨342500000000, 371250000000, 42693750000, 490000000000, 0, 25000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    .empty
    (by decide +kernel)

theorem chunk_82 : Box.Covered Ufn ⟨342500000000, 371250000000, 42693750000, 102693750000, 25000000000, 60000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 60000000000
    (.cutY 42693750000
     (.cutX 51346875000
      (.cutY 33846875000
       .empty
       (.cutT 356875000000
        (.linLeaf (some 7) 27 4 1 3 1 1146885162688)
        (.linLeaf (some 8) 28 4 1 4 1 1145597760334)))
      .empty)
     (.cutT 356875000000
      (.cutT 349687500000
       (.linLeaf (some 7) 29 4 1 4 1 1174940104007)
       (.linLeaf (some 7) 29 4 1 4 1 1174238513971))
      (.cutT 364062500000
       (.linLeaf (some 7) 30 4 1 4 1 1173454938277)
       (.linLeaf (some 7) 30 4 1 4 1 1172600386143))))
    (.cutY 42693750000
     .empty
     (.cutX 81346875000
      (.cutX 70673437500
       (.cutY 51346875000
        .empty
        (.cutX 65336718750
         (.cutY 55673437500
          .empty
          (.cutX 62668359375
           (.cutT 356875000000
            (.linLeaf (some 7) 31 4 1 4 2 1201471514607)
            (.cutT 364062500000
             (.constLeaf (some 7) 32 4 1 4 2)
             (.constLeaf (some 7) 32 4 1 4 2)))
           .empty))
         .empty))
       .empty)
      .empty)))
    (by decide +kernel)

theorem chunk_84 : Box.Covered Ufn ⟨342500000000, 371250000000, 42693750000, 102693750000, 105000000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 167693750000
    (.cutY 160000000000
     (.cutX 60000000000
      (.cutY 132500000000
       (.cutT 356875000000
        (.cutT 349687500000
         (.linLeaf (some 6) 36 4 3 5 1 1285252252872)
         (.linLeaf (some 6) 37 4 3 5 1 1283748099937))
        (.cutT 364062500000
         (.linLeaf (some 7) 37 4 3 5 1 1283005663053)
         (.linLeaf (some 7) 38 4 3 5 1 1282313111126)))
       (.cutT 356875000000
        (.linLeaf (some 6) 40 4 3 5 1 1328794511241)
        (.cutY 157640234375
         (.linLeaf (some 7) 41 4 3 5 1 1324834608781)
         (.linLeaf (some 7) 42 4 3 6 1 1347574371879))))
      (.cutT 356875000000
       (.linLeaf (some 6) 41 4 3 5 2 1355833961169)
       (.cutY 157640234375
        (.cutX 92640234375
         (.linLeaf (some 7) 42 4 3 5 2 1343395617402)
         (.linLeaf (some 7) 44 5 3 5 2 1378699099612))
        (.cutX 92640234375
         (.linLeaf (some 7) 45 4 3 6 2 1388875143598)
         (.constLeaf (some 7) 48 5 3 6 2)))))
     (.cutX 60000000000
      (.cutT 356875000000
       (.linLeaf (some 6) 41 4 4 5 1 1358075115577)
       (.linLeaf (some 7) 43 4 4 6 1 1355887628738))
      (.cutX 81346875000
       (.cutT 356875000000
        (.linLeaf (some 6) 44 4 4 5 2 1390233861363)
        (.linLeaf (some 7) 45 4 4 6 2 1387849916211))
       (.linLeaf (some 7) 47 4 4 5 2 1420106173501))))
    (.cutY 232693750000
     (.cutY 220000000000
      (.cutX 60000000000
       (.cutT 356875000000
        (.linLeaf (some 6) 45 4 4 6 1 1407994100061)
        (.linLeaf (some 7) 46 4 4 6 1 1405501657315))
       (.cutX 81346875000
        (.cutT 356875000000
         (.linLeaf (some 6) 47 4 4 6 2 1440152845847)
         (.linLeaf (some 7) 48 4 4 6 2 1437463944788))
        (.linLeaf (some 7) 50 4 4 6 2 1469362920051)))
      (.cutX 60000000000
       (.cutT 356875000000
        (.linLeaf (some 6) 48 4 5 6 1 1462072999919)
        (.cutY 222640234375
         (.linLeaf (some 7) 49 4 5 6 1 1450936931415)
         (.linLeaf (some 7) 50 4 5 7 1 1461433399336)))
       (.linLeaf (some 7) 53 4 5 6 2 1505199768622)))
     (.cutY 302693750000
      (.cutY 285000000000
       (.cutX 60000000000
        (.cutT 356875000000
         (.linLeaf (some 6) 52 4 5 7 1 1516151899777)
         (.linLeaf (some 7) 53 4 5 7 1 1512998719233))
        (.linLeaf (some 7) 56 4 5 7 2 1558561244050))
       (.cutX 60000000000
        (.linLeaf (some 7) 57 4 6 7 1 1566770701809)
        (.linLeaf (some 7) 60 4 6 7 2 1616027448358)))
      (.cutY 350000000000
       (.cutX 60000000000
        (.linLeaf (some 7) 60 4 6 8 1 1620132177237)
        (.linLeaf (some 7) 64 4 6 8 2 1669388923787))
       (.cutX 60000000000
        (.linLeaf (some 7) 64 4 7 8 1 1677598381545)
        (.linLeaf (some 7) 67 4 7 8 2 1726855128095))))))
    (by decide +kernel)

theorem chunk_93 : Box.Covered Ufn ⟨371250000000, 385625000000, 25000000000, 490000000000, 22173437500, 82173437500⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 82173437500
    (.cutY 25000000000
     (.cutX 60000000000
      (.linLeaf (some 9) 27 4 0 4 1 1112973751461)
      .empty)
     (.cutX 60000000000
      (.cutY 60000000000
       (.cutT 378437500000
        (.cutX 42500000000
         (.linLeaf (some 8) 28 4 1 4 1 1129173873783)
         (.cutT 374843750000
          (.linLeaf (some 7) 30 4 1 4 1 1157290111387)
          (.linLeaf (some 8) 30 4 1 4 1 1156972897298)))
        (.cutX 42500000000
         (.linLeaf (some 8) 29 4 1 4 1 1128671050337)
         (.cutT 382031250000
          (.linLeaf (some 8) 30 4 1 4 1 1156718395472)
          (.linLeaf (some 8) 31 4 1 4 1 1156445946056))))
       (.cutX 42500000000
        (.cutT 378437500000
         (.linLeaf (some 7) 31 4 2 4 1 1174802938570)
         (.cutY 76785058594
          (.linLeaf (some 8) 31 4 2 4 1 1170357492327)
          (.linLeaf (some 8) 33 4 2 5 1 1188134179479)))
        (.cutY 71086718750
         (.cutT 378437500000
          (.linLeaf (some 7) 32 4 2 4 1 1194029469525)
          (.linLeaf (some 8) 33 4 2 4 1 1193179272101))
         (.cutT 378437500000
          (.linLeaf (some 7) 34 4 2 4 1 1211601080757)
          (.cutY 76785058594
           (.linLeaf (some 8) 34 4 2 4 1 1206479039981)
           (.linLeaf (some 8) 35 4 2 5 1 1215622143362))))))
      (.cutY 60000000000
       (.cutY 42500000000
        .empty
        (.cutX 71086718750
         (.cutT 378437500000
          (.linLeaf (some 7) 32 4 1 4 2 1194029469525)
          (.linLeaf (some 8) 33 4 1 4 2 1193179272101))
         .empty))
       (.cutT 378437500000
        (.linLeaf (some 7) 35 4 2 4 2 1235252069526)
        (.cutX 76785058594
         (.cutY 76785058594
          (.linLeaf (some 8) 35 4 2 4 2 1225610473207)
          (.linLeaf (some 8) 36 4 2 5 2 1243896679970))
         (.cutY 76785058594
          (.linLeaf (some 8) 36 5 2 4 2 1243896679970)
          (.constLeaf (some 8) 38 5 2 5 2)))))))
    (.cutX 105000000000
     (.cutY 25000000000
      .empty
      (.cutY 60000000000
       .empty
       (.linLeaf (some 7) 38 5 2 4 2 1270617383485)))
     .empty))
    (by decide +kernel)

theorem chunk_98 : Box.Covered Ufn ⟨385625000000, 392812500000, 25000000000, 490000000000, 71293359375, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 71293359375
    (.cutY 136293359375
     (.cutY 105000000000
      (.cutX 60000000000
       (.linLeaf (some 8) 35 4 2 5 1 1215214420468)
       (.linLeaf (some 8) 38 4 2 5 2 1253343971611))
      (.cutX 60000000000
       (.linLeaf (some 8) 39 4 3 5 1 1268751706544)
       (.linLeaf (some 8) 41 4 3 5 2 1306881257687)))
     (.cutY 201293359375
      (.cutY 160000000000
       (.cutX 60000000000
        (.linLeaf (some 8) 42 4 3 6 1 1314052487069)
        (.linLeaf (some 8) 44 4 3 6 2 1352182038213))
       (.cutX 60000000000
        (.linLeaf (some 8) 45 4 4 6 1 1367589773145)
        (.linLeaf (some 8) 48 4 4 6 2 1405719324288)))
      (.cutY 271293359375
       (.cutY 220000000000
        (.cutX 60000000000
         (.linLeaf (some 8) 49 4 4 7 1 1417008806446)
         (.constLeaf (some 8) 53 4 4 7 2))
        (.cutX 60000000000
         (.linLeaf (some 8) 52 4 5 7 1 1474664345296)
         (.linLeaf (some 8) 55 4 5 7 2 1512793896439)))
       (.cutX 60000000000
        (.cutY 285000000000
         (.linLeaf (some 8) 56 4 5 8 1 1528201631372)
         (.linLeaf (some 8) 60 4 6 8 1 1585857170222))
        (.cutY 285000000000
         (.constLeaf (some 8) 60 4 5 8 2)
         (.linLeaf (some 8) 62 4 6 8 2 1623986721366))))))
    (.cutX 136293359375
     (.cutY 136293359375
      (.cutX 105000000000
       (.cutY 105000000000
        (.linLeaf (some 8) 40 5 2 5 2 1290408246587)
        (.linLeaf (some 8) 44 5 3 5 2 1343945532663))
       (.cutY 105000000000
        (.linLeaf (some 8) 44 5 2 5 3 1343945532663)
        (.linLeaf (some 8) 47 5 3 5 3 1397482818738)))
      (.cutY 201293359375
       (.cutX 105000000000
        (.cutY 160000000000
         (.linLeaf (some 8) 47 5 3 6 2 1389246313188)
         (.linLeaf (some 8) 50 5 4 6 2 1442783599264))
        (.cutY 160000000000
         (.linLeaf (some 8) 50 5 3 6 3 1442783599264)
         (.linLeaf (some 8) 54 5 4 6 3 1496320885339)))
       (.cutY 271293359375
        (.cutX 105000000000
         (.cutY 220000000000
          (.linLeaf (some 8) 54 5 4 7 2 1492202632564)
          (.linLeaf (some 8) 57 5 5 7 2 1549858171415))
         (.cutY 220000000000
          (.constLeaf (some 8) 60 5 4 7 3)
          (.linLeaf (some 8) 61 5 5 7 3 1603395457491)))
        (.cutX 105000000000
         (.cutY 285000000000
          (.constLeaf (some 8) 64 5 5 8 2)
          (.linLeaf (some 8) 65 5 6 8 2 1661050996341))
         (.cutY 285000000000
          (.constLeaf (some 8) 67 5 5 8 3)
          (.linLeaf (some 8) 68 5 6 8 3 1714588282417))))))
     (.cutY 105000000000
      .empty
      (.cutY 160000000000
       (.cutX 201293359375
        (.cutX 160000000000
         (.cutY 136293359375
          (.linLeaf (some 8) 50 6 3 5 3 1442783599264)
          (.constLeaf (some 8) 56 6 3 6 3))
         (.cutY 136293359375
          .empty
          (.constLeaf (some 8) 60 6 3 6 4)))
        .empty)
       (.cutX 201293359375
        (.cutY 220000000000
         (.cutY 201293359375
          (.cutX 160000000000
           (.constLeaf (some 8) 60 6 4 6 3)
           (.linLeaf (some 8) 60 6 4 6 4 1595158951940))
          (.cutT 389218750000
           (.constLeaf (some 8) 67 6 4 7 3)
           (.constLeaf (some 8) 67 6 4 7 3)))
         (.cutY 285000000000
          (.cutX 160000000000
           (.constLeaf (some 8) 70 6 5 7 3)
           (.cutY 271293359375
            (.constLeaf (some 8) 73 6 5 7 4)
            (.constLeaf (some 8) 74 6 5 8 4)))
          (.cutX 160000000000
           (.constLeaf (some 8) 76 6 6 8 3)
           (.constLeaf (some 8) 80 6 6 8 4))))
        (.cutY 220000000000
         (.cutX 271293359375
          (.cutX 220000000000
           (.constLeaf (some 8) 69 7 4 6 4)
           (.cutY 201293359375
            .empty
            (.constLeaf (some 8) 75 7 4 7 5)))
          .empty)
         (.cutX 271293359375
          (.cutY 271293359375
           (.cutT 389218750000
            (.constLeaf (some 8) 80 7 5 7 4)
            (.constLeaf (some 8) 80 7 5 7 4))
           (.constLeaf (some 8) 88 7 5 8 4))
          (.cutY 271293359375
           (.constLeaf (some 8) 88 8 5 7 5)
           (.constLeaf (some 8) 96 8 5 8 5)))))))))
    (by decide +kernel)

end Cert
end Low
end Lieb
