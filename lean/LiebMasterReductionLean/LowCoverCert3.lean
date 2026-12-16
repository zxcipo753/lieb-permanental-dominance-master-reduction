module

public import LiebMasterReductionLean.LowTimeCert

@[expose] public section
noncomputable section
namespace Lieb
namespace Low
namespace Cert

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem chunk_3 : Box.Covered Ufn ⟨0, 170000000000, 25000000000, 60000000000, 0, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 25000000000
    (.cutY 12500000000
     .empty
     (.cutY 18750000000
      .empty
      (.cutY 21875000000
       .empty
       (.cutY 23437500000
        .empty
        (.cutX 42500000000
         (.cutT 85000000000
          (.linLeaf none 11 1 0 0 1 1119357656250)
          (.cutT 127500000000
           (.linLeaf none 12 1 0 1 1 1119357656250)
           (.linLeaf none 14 1 0 1 1 1119357656250)))
         .empty)))))
    (.cutY 60000000000
     (.cutT 85000000000
      (.linLeaf none 14 1 1 1 1 1175015000000)
      (.cutX 52775000000
       (.cutY 52775000000
        (.cutX 38887500000
         (.cutY 38887500000
          (.cutT 127500000000
           (.linLeaf none 13 1 1 1 1 1131544362500)
           (.linLeaf none 14 1 1 1 1 1131544362500))
          (.linLeaf none 16 1 1 1 1 1160138725000))
         (.linLeaf none 16 1 1 1 1 1174435906250))
        (.linLeaf none 18 1 1 2 1 1196171225000))
       (.cutY 52775000000
        (.linLeaf none 18 2 1 1 1 1196171225000)
        (.linLeaf none 19 2 1 2 1 1232203725000))))
     (.cutY 105000000000
      (.cutT 85000000000
       (.linLeaf none 18 1 2 2 1 1257375000000)
       (.cutY 97775000000
        (.cutX 52775000000
         (.linLeaf none 20 1 2 2 1 1242498725000)
         (.linLeaf none 22 2 2 2 1 1278531225000))
        (.cutX 52775000000
         (.linLeaf none 23 1 2 3 1 1288826225000)
         (.constLeaf none 25 2 2 3 1))))
      (.cutY 160000000000
       (.linLeaf none 26 1 3 3 1 1360325000000)
       (.cutY 220000000000
        (.linLeaf none 33 1 4 4 1 1478717500000)
        (.cutY 285000000000
         (.linLeaf none 39 1 5 5 1 1607405000000)
         (.cutY 350000000000
          (.linLeaf none 47 1 6 6 1 1741240000000)
          (.cutY 420000000000
           (.linLeaf none 54 1 7 7 1 1880222500000)
           (.linLeaf none 62 1 8 8 1 2024352500000)))))))))
    (by decide +kernel)

theorem chunk_6 : Box.Covered Ufn ⟨170000000000, 285000000000, 0, 31100000000, 31100000000, 76100000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 227500000000
    (.cutY 60000000000
     (.cutX 25000000000
      (.cutT 198750000000
       (.linLeaf (some 1) 15 1 1 2 0 1117422983663)
       (.cutX 20498437500
        (.linLeaf (some 2) 16 1 1 2 0 1109149063132)
        (.linLeaf (some 2) 17 2 1 2 0 1133554470829)))
      (.cutT 198750000000
       (.linLeaf (some 1) 16 1 1 2 1 1148862196788)
       (.linLeaf (some 2) 18 2 1 2 1 1143852776987)))
     (.cutX 25000000000
      (.cutT 198750000000
       (.linLeaf (some 1) 17 1 2 2 0 1162891925667)
       (.cutX 20498437500
        (.cutY 65498437500
         (.linLeaf (some 2) 18 1 2 2 0 1142732611556)
         (.linLeaf (some 2) 19 1 2 3 0 1158344392669))
        (.cutT 213125000000
         (.constLeaf (some 1) 20 2 2 2 0)
         (.constLeaf (some 2) 21 2 2 3 0))))
      (.cutT 198750000000
       (.constLeaf (some 1) 20 1 2 2 1)
       (.cutT 213125000000
        (.constLeaf (some 1) 21 2 2 2 1)
        (.constLeaf (some 2) 21 2 2 3 1)))))
    (.cutT 256250000000
     (.cutY 60000000000
      (.cutX 25000000000
       (.cutY 53243750000
        (.cutX 8243750000
         (.cutT 241875000000
          (.linLeaf (some 3) 15 1 1 2 0 1088950833179)
          (.cutY 46496484375
           (.cutX 1496484375
            (.linLeaf (some 4) 16 1 1 2 0 1075058931332)
            (.linLeaf (some 4) 16 2 1 2 0 1082698668293))
           (.cutT 249062500000
            (.constLeaf (some 3) 18 1 1 3 0)
            (.constLeaf (some 4) 18 2 1 3 0))))
         (.cutT 241875000000
          (.linLeaf (some 2) 17 2 1 2 0 1112770807625)
          (.cutY 46496484375
           (.linLeaf (some 3) 17 2 1 2 0 1104409463775)
           (.linLeaf (some 3) 18 2 1 3 0 1125140583593))))
        (.cutX 8243750000
         (.cutT 241875000000
          (.linLeaf (some 2) 17 1 1 3 0 1116589768933)
          (.cutT 249062500000
           (.constLeaf (some 3) 18 1 1 3 0)
           (.linLeaf (some 4) 18 2 1 3 0 1114613097004)))
         (.cutT 241875000000
          (.linLeaf (some 2) 18 2 1 3 0 1140422861690)
          (.linLeaf (some 3) 19 2 1 3 0 1137706602188))))
       (.cutY 53243750000
        (.cutT 241875000000
         (.linLeaf (some 2) 18 2 1 2 1 1134635296978)
         (.cutY 46496484375
          (.linLeaf (some 3) 18 2 1 2 1 1125823394130)
          (.constLeaf (some 3) 20 2 1 3 1)))
        (.linLeaf (some 3) 20 2 1 3 1 1158931527787)))
      (.cutX 25000000000
       (.cutX 8243750000
        (.cutT 241875000000
         (.linLeaf (some 2) 18 1 2 3 0 1138374001322)
         (.cutX 1496484375
          (.linLeaf (some 3) 19 1 2 3 0 1129493731757)
          (.linLeaf (some 3) 19 2 2 3 0 1137111776450)))
        (.cutT 241875000000
         (.linLeaf (some 2) 20 2 2 3 0 1162156200056)
         (.linLeaf (some 3) 20 2 2 3 0 1158804191836)))
       (.linLeaf (some 3) 22 2 2 3 1 1179941408671)))
     (.cutY 60000000000
      (.cutX 25000000000
       (.cutY 39335937500
        (.cutT 270625000000
         (.linLeaf (some 4) 17 2 1 2 0 1088800930069)
         (.cutY 31762109375
          (.linLeaf (some 6) 18 2 1 2 0 1081247906612)
          (.linLeaf (some 6) 18 2 1 3 0 1088410027671)))
        (.cutT 270625000000
         (.cutT 263437500000
          (.linLeaf (some 4) 18 2 1 3 0 1115903673835)
          (.linLeaf (some 4) 19 2 1 3 0 1115069619622))
         (.cutT 277812500000
          (.linLeaf (some 4) 19 2 1 3 0 1114165479246)
          (.linLeaf (some 4) 20 2 1 3 0 1113204906944))))
       (.cutY 39335937500
        (.cutT 270625000000
         (.linLeaf (some 4) 19 2 1 2 1 1117527366545)
         (.cutY 31762109375
          (.constLeaf (some 6) 20 2 1 2 1)
          (.linLeaf (some 6) 20 2 1 3 1 1116538172655)))
        (.cutT 270625000000
         (.linLeaf (some 4) 21 2 1 3 1 1143490206393)
         (.linLeaf (some 4) 21 2 1 3 1 1141198566052))))
      (.cutX 25000000000
       (.cutT 270625000000
        (.cutT 263437500000
         (.linLeaf (some 3) 20 2 2 3 0 1149666440298)
         (.linLeaf (some 4) 21 2 2 3 0 1148383441790))
        (.cutT 277812500000
         (.linLeaf (some 4) 21 2 2 3 0 1147254884917)
         (.linLeaf (some 4) 22 2 2 3 0 1146049838390)))
       (.cutT 270625000000
        (.linLeaf (some 4) 23 2 2 3 1 1176581362120)
        (.linLeaf (some 4) 23 2 2 3 1 1173846092854))))))
    (by decide +kernel)

theorem chunk_14 : Box.Covered Ufn ⟨170000000000, 285000000000, 31100000000, 76100000000, 105000000000, 160000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 227500000000
    (.cutY 131100000000
     (.cutX 60000000000
      (.linLeaf (some 1) 28 2 3 3 1 1317532352661)
      (.linLeaf (some 1) 30 2 3 3 2 1361128221297))
     (.cutX 60000000000
      (.linLeaf (some 1) 31 2 3 4 1 1370769903536)
      (.linLeaf (some 1) 33 2 3 4 2 1414410315540)))
    (.cutT 256250000000
     (.cutX 60000000000
      (.cutY 108243750000
       (.cutX 53243750000
        (.linLeaf (some 2) 27 2 3 3 1 1277540572126)
        (.constLeaf (some 2) 30 3 3 3 1))
       (.cutX 53243750000
        (.linLeaf (some 2) 30 2 3 4 1 1328097437237)
        (.linLeaf (some 2) 32 3 3 4 1 1354990097743)))
      (.cutY 108243750000
       (.constLeaf (some 2) 31 3 3 3 2)
       (.linLeaf (some 2) 33 3 3 4 2 1376258795725)))
     (.cutY 154335937500
      (.cutX 60000000000
       (.cutX 39335937500
        (.cutT 270625000000
         (.linLeaf (some 2) 30 2 3 4 1 1300036373401)
         (.cutY 146762109375
          (.cutX 31762109375
           (.linLeaf (some 3) 30 2 3 4 1 1280360945012)
           (.linLeaf (some 3) 31 3 3 4 1 1287635123428))
          (.cutT 277812500000
           (.constLeaf (some 3) 34 2 3 5 1)
           (.constLeaf (some 3) 34 3 3 5 1))))
        (.cutT 270625000000
         (.linLeaf (some 2) 32 3 3 4 1 1326330462887)
         (.cutY 146762109375
          (.linLeaf (some 3) 32 3 3 4 1 1312792173618)
          (.linLeaf (some 3) 35 3 3 5 1 1356745409090))))
       (.cutX 68050000000
        (.linLeaf (some 3) 34 3 3 4 2 1344647885425)
        (.linLeaf (some 3) 35 3 3 4 2 1358971665455)))
      (.cutX 60000000000
       (.cutX 39335937500
        (.cutT 270625000000
         (.constLeaf (some 2) 34 2 3 5 1)
         (.constLeaf (some 3) 35 2 3 5 1))
        (.linLeaf (some 3) 35 3 3 5 1 1368033847327))
       (.linLeaf (some 3) 38 3 3 5 2 1400741943243)))))
    (by decide +kernel)

theorem chunk_19 : Box.Covered Ufn ⟨170000000000, 285000000000, 76100000000, 131100000000, 105000000000, 160000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 227500000000
    (.cutX 105000000000
     (.cutY 131100000000
      (.linLeaf (some 1) 32 3 3 3 2 1404709699540)
      (.linLeaf (some 1) 35 3 3 4 2 1458063087542))
     (.cutY 131100000000
      (.linLeaf (some 1) 35 3 3 3 3 1458063087542)
      (.linLeaf (some 1) 38 3 3 4 3 1511416475545)))
    (.cutT 256250000000
     (.cutX 108243750000
      (.cutY 108243750000
       (.cutT 241875000000
        (.constLeaf (some 2) 34 3 3 3 2)
        (.constLeaf (some 2) 35 3 3 4 2))
       (.cutX 105000000000
        (.linLeaf (some 2) 36 3 3 4 2 1418133180596)
        (.linLeaf (some 2) 38 3 3 4 3 1448044286345)))
      (.cutY 108243750000
       (.constLeaf (some 2) 37 4 3 3 3)
       (.linLeaf (some 2) 39 4 3 4 3 1472331429570)))
     (.cutY 154335937500
      (.cutX 94335937500
       (.linLeaf (some 3) 36 3 3 4 2 1382357627357)
       (.cutX 105000000000
        (.linLeaf (some 3) 38 4 3 4 2 1408069257348)
        (.linLeaf (some 3) 40 4 3 4 3 1440777353264)))
      (.cutX 94335937500
       (.linLeaf (some 3) 39 3 3 5 2 1431289795160)
       (.cutX 105000000000
        (.constLeaf (some 3) 42 4 3 5 2)
        (.linLeaf (some 3) 43 4 3 5 3 1489709521067))))))
    (by decide +kernel)

theorem chunk_24 : Box.Covered Ufn ⟨285000000000, 342500000000, 0, 25000000000, 0, 23775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 23775000000
    (.cutT 313750000000
     (.cutX 11887500000
      (.cutT 299375000000
       (.linLeaf (some 6) 16 2 0 2 0 1033097893366)
       (.cutY 15374609375
        (.linLeaf (some 7) 16 2 0 2 0 1025326327283)
        (.linLeaf (some 7) 18 2 0 3 0 1047086871973)))
      (.cutT 299375000000
       (.linLeaf (some 6) 17 2 0 2 0 1054771915554)
       (.cutY 15374609375
        (.cutX 15374609375
         (.linLeaf (some 7) 17 2 0 2 0 1039496092281)
         (.linLeaf (some 7) 18 3 0 2 0 1050159384321))
        (.cutX 15374609375
         (.constLeaf (some 7) 19 2 0 3 0)
         (.linLeaf (some 7) 19 3 0 3 0 1071530554554)))))
     (.cutT 328125000000
      (.cutX 6560937500
       (.cutY 6560937500
        (.constLeaf (some 8) 17 2 0 2 0)
        (.linLeaf (some 7) 18 2 0 3 0 1033879296757))
       (.cutY 6560937500
        (.linLeaf (some 7) 18 3 0 2 0 1033879296757)
        (.linLeaf (some 7) 19 3 0 3 0 1054998386357)))
      (.linLeaf (some 8) 19 3 0 3 0 1042706721802)))
    (.cutY 11887500000
     .empty
     (.cutY 17831250000
      .empty
      (.cutY 20803125000
       .empty
       (.cutY 22289062500
        .empty
        (.cutY 23032031250
         .empty
         (.cutX 24387500000
          (.cutY 23403515625
           .empty
           (.cutX 24081250000
            (.cutY 23589257812
             .empty
             (.cutX 23928125000
              (.cutY 23682128906
               .empty
               (.cutX 23851562500
                (.cutY 23728564453
                 .empty
                 (.cutX 23813281250
                  (.cutY 23751782226
                   .empty
                   (.cutX 23794140625
                    (.cutY 23763391113
                     .empty
                     (.cutX 23784570312
                      (.cutY 23769195556
                       .empty
                       (.cutX 23779785156
                        (.cutY 23772097778
                         .empty
                         (.cutX 23777392578
                          (.cutY 23773548889
                           .empty
                           (.cutX 23776196289
                            (.cutY 23774274444
                             .empty
                             (.cutX 23775598144
                              (.cutY 23774637222
                               .empty
                               (.cutX 23775299072
                                (.cutY 23774818611
                                 .empty
                                 (.cutX 23775149536
                                  (.cutY 23774909305
                                   .empty
                                   (.cutX 23775074768
                                    (.cutY 23774954652
                                     .empty
                                     (.cutX 23775037384
                                      (.cutY 23774977326
                                       .empty
                                       (.cutX 23775018692
                                        (.cutY 23774988663
                                         .empty
                                         (.cutX 23775009346
                                          (.cutY 23774994331
                                           .empty
                                           (.cutX 23775004673
                                            (.cutY 23774997165
                                             .empty
                                             (.cutX 23775002336
                                              (.cutY 23774998582
                                               .empty
                                               (.cutX 23775001168
                                                (.cutY 23774999291
                                                 .empty
                                                 (.cutX 23775000584
                                                  (.cutT 313750000000
                                                   (.cutT 299375000000
                                                    (.constLeaf (some 6) 19 3 0 2 0)
                                                    (.constLeaf (some 7) 20 3 0 3 0))
                                                   (.cutT 328125000000
                                                    (.constLeaf (some 7) 21 3 0 3 0)
                                                    (.constLeaf (some 8) 22 3 0 3 0)))
                                                  .empty))
                                                .empty))
                                              .empty))
                                            .empty))
                                          .empty))
                                        .empty))
                                      .empty))
                                    .empty))
                                  .empty))
                                .empty))
                              .empty))
                            .empty))
                          .empty))
                        .empty))
                      .empty))
                    .empty))
                  .empty))
                .empty))
              .empty))
            .empty))
          .empty)))))))
    (by decide +kernel)

theorem chunk_33 : Box.Covered Ufn ⟨285000000000, 313750000000, 0, 23775000000, 160000000000, 203775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 11887500000
    (.cutY 181887500000
     (.cutT 299375000000
      (.cutT 292187500000
       (.linLeaf (some 3) 33 2 4 5 0 1312118264420)
       (.cutT 295781250000
        (.linLeaf (some 4) 33 2 4 5 0 1311114108591)
        (.linLeaf (some 4) 33 2 4 5 0 1309930115401)))
      (.cutX 5943750000
       (.cutT 306562500000
        (.cutT 302968750000
         (.linLeaf (some 4) 33 2 4 5 0 1303526524021)
         (.linLeaf (some 4) 33 2 4 5 0 1302300896005))
        (.cutT 310156250000
         (.linLeaf (some 4) 34 2 4 5 0 1301049095044)
         (.cutT 311953125000
          (.linLeaf (some 4) 34 2 4 5 0 1300508718727)
          (.linLeaf (some 4) 34 2 4 5 0 1299867173476))))
       (.cutT 306562500000
        (.linLeaf (some 4) 34 2 4 5 0 1312429118769)
        (.cutX 11019433594
         (.cutX 8481591797
          (.cutT 310156250000
           (.linLeaf (some 4) 34 2 4 5 0 1308389940741)
           (.linLeaf (some 4) 34 2 4 5 0 1307083624822))
          (.linLeaf (some 4) 35 2 4 5 0 1311263878572))
         (.linLeaf (some 4) 35 3 4 5 0 1314197386758)))))
     (.cutT 299375000000
      (.cutT 292187500000
       (.linLeaf (some 3) 35 2 4 5 0 1350738791662)
       (.cutY 199626464844
        (.linLeaf (some 4) 35 2 4 5 0 1344411523072)
        (.linLeaf (some 4) 37 2 4 6 0 1363573391760)))
      (.cutY 195374609375
       (.cutX 5943750000
        (.cutX 2971875000
         (.cutT 306562500000
          (.cutY 188631054687
           (.cutT 302968750000
            (.linLeaf (some 4) 34 2 4 5 0 1325917386312)
            (.linLeaf (some 4) 35 2 4 5 0 1324601344886))
           (.linLeaf (some 4) 35 2 4 5 0 1336104391313))
          (.cutY 191019433594
           (.cutT 310156250000
            (.linLeaf (some 4) 35 2 4 5 0 1325324349590)
            (.cutY 188803100586
             (.linLeaf (some 4) 35 2 4 5 0 1322036182823)
             (.linLeaf (some 4) 36 2 4 6 0 1329906421952)))
           (.cutT 310156250000
            (.linLeaf (some 4) 36 2 4 6 0 1336997487274)
            (.linLeaf (some 4) 36 2 4 6 0 1335569992002))))
         (.cutT 306562500000
          (.linLeaf (some 4) 35 2 4 5 0 1335409731182)
          (.cutY 191019433594
           (.cutY 186453466797
            (.cutT 310156250000
             (.linLeaf (some 4) 35 2 4 5 0 1326516825500)
             (.linLeaf (some 4) 35 2 4 5 0 1325133725500))
            (.linLeaf (some 4) 36 2 4 5 0 1332796374535))
           (.linLeaf (some 4) 36 2 4 6 0 1340480153197))))
        (.cutT 306562500000
         (.linLeaf (some 4) 36 2 4 5 0 1343153283227)
         (.cutY 191019433594
          (.cutX 11019433594
           (.linLeaf (some 4) 36 2 4 5 0 1335795068989)
           (.linLeaf (some 4) 36 3 4 5 0 1340914419904))
          (.cutX 11019433594
           (.linLeaf (some 4) 37 2 4 6 0 1347411514115)
           (.constLeaf (some 4) 37 3 4 6 0)))))
       (.cutT 306562500000
        (.linLeaf (some 4) 37 2 4 6 0 1357001023336)
        (.cutX 11019433594
         (.cutX 5509716797
          (.cutT 310156250000
           (.linLeaf (some 4) 37 2 4 6 0 1350233982557)
           (.linLeaf (some 4) 37 2 4 6 0 1348750418515))
          (.linLeaf (some 4) 37 2 4 6 0 1358024048674))
         (.linLeaf (some 4) 38 3 4 6 0 1363517232317))))))
    (.cutX 17831250000
     (.cutY 181887500000
      (.cutT 299375000000
       (.cutT 292187500000
        (.linLeaf (some 3) 34 2 4 5 0 1327849898375)
        (.linLeaf (some 4) 34 2 4 5 0 1325330447349))
       (.cutT 306562500000
        (.cutX 15374609375
         (.linLeaf (some 4) 34 2 4 5 0 1320620171038)
         (.linLeaf (some 4) 35 3 4 5 0 1325782539068))
        (.linLeaf (some 4) 35 3 4 5 0 1320064403128)))
      (.cutT 299375000000
       (.cutY 192831250000
        (.cutT 292187500000
         (.linLeaf (some 3) 35 2 4 5 0 1356815293807)
         (.linLeaf (some 4) 36 2 4 5 0 1354073250382))
        (.linLeaf (some 4) 37 2 4 5 0 1372726514598))
       (.cutY 195374609375
        (.cutX 15374609375
         (.cutT 306562500000
          (.linLeaf (some 4) 36 2 4 5 0 1351344335498)
          (.cutY 191019433594
           (.linLeaf (some 4) 37 3 4 5 0 1344665532100)
           (.linLeaf (some 4) 37 3 4 6 0 1356281977228)))
         (.cutT 306562500000
          (.linLeaf (some 4) 37 3 4 5 0 1356506703527)
          (.cutY 191019433594
           (.linLeaf (some 4) 37 3 4 5 0 1349784883016)
           (.constLeaf (some 4) 38 3 4 6 0))))
        (.cutX 15374609375
         (.cutT 306562500000
          (.linLeaf (some 4) 38 2 4 6 0 1370354443637)
          (.linLeaf (some 4) 38 3 4 6 0 1367268344514))
         (.linLeaf (some 4) 38 3 4 6 0 1371921747235)))))
     (.cutT 299375000000
      (.linLeaf (some 4) 36 2 4 5 0 1354415857376)
      (.cutY 195374609375
       (.cutT 306562500000
        (.linLeaf (some 4) 36 3 4 5 0 1344792647207)
        (.cutY 191019433594
         (.linLeaf (some 4) 36 3 4 5 0 1338168437889)
         (.linLeaf (some 4) 38 3 4 6 0 1368636583232)))
       (.linLeaf (some 4) 39 3 4 6 0 1379147949248)))))
    (by decide +kernel)

theorem chunk_42 : Box.Covered Ufn ⟨285000000000, 313750000000, 0, 25000000000, 203775000000, 268775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 220000000000
    (.cutX 23775000000
     (.cutX 11887500000
      (.cutT 299375000000
       (.cutT 292187500000
        (.linLeaf (some 3) 37 2 4 6 0 1384363573947)
        (.linLeaf (some 4) 38 2 4 6 0 1381409828328))
       (.cutT 306562500000
        (.linLeaf (some 4) 38 2 4 6 0 1378389091355)
        (.cutX 11019433594
         (.cutX 5509716797
          (.cutT 310156250000
           (.linLeaf (some 4) 38 2 4 6 0 1371547339429)
           (.linLeaf (some 4) 38 2 4 6 0 1369973493657))
          (.linLeaf (some 4) 39 2 4 6 0 1379233893643))
         (.linLeaf (some 4) 39 3 4 6 0 1384727077287))))
      (.cutT 299375000000
       (.linLeaf (some 4) 39 2 4 6 0 1401676040698)
       (.cutX 15374609375
        (.cutT 306562500000
         (.linLeaf (some 4) 39 2 4 6 0 1391742511654)
         (.linLeaf (some 4) 39 3 4 6 0 1388478189483))
        (.linLeaf (some 4) 40 3 4 6 0 1398217998848))))
     (.cutT 299375000000
      (.linLeaf (some 4) 40 3 4 6 0 1413140009320)
      (.linLeaf (some 4) 41 3 4 6 0 1406497972986)))
    (.cutX 23775000000
     (.cutX 11887500000
      (.cutX 5943750000
       (.cutY 244387500000
        (.cutT 299375000000
         (.cutT 292187500000
          (.linLeaf (some 3) 39 2 5 6 0 1414950105159)
          (.linLeaf (some 4) 40 2 5 6 0 1411761309087))
         (.cutT 306562500000
          (.linLeaf (some 4) 40 2 5 6 0 1408500190683)
          (.cutT 310156250000
           (.linLeaf (some 4) 40 2 5 6 0 1407073249409)
           (.linLeaf (some 4) 40 2 5 6 0 1405348918633))))
        (.cutT 299375000000
         (.cutT 292187500000
          (.linLeaf (some 3) 42 2 5 6 0 1457981886227)
          (.cutY 264626464844
           (.linLeaf (some 4) 42 2 5 6 0 1450830479132)
           (.linLeaf (some 4) 43 2 5 7 0 1472181024998)))
         (.cutY 260374609375
          (.cutT 306562500000
           (.linLeaf (some 4) 42 2 5 6 0 1443567041180)
           (.cutY 256019433594
            (.linLeaf (some 4) 42 2 5 6 0 1436119762028)
            (.linLeaf (some 4) 43 2 5 7 0 1449889456751)))
          (.cutT 306562500000
           (.linLeaf (some 4) 44 2 5 7 0 1464748492339)
           (.linLeaf (some 4) 44 2 5 7 0 1460875824037)))))
       (.cutY 244387500000
        (.cutT 299375000000
         (.cutT 292187500000
          (.linLeaf (some 3) 40 2 5 6 0 1425437861129)
          (.linLeaf (some 4) 40 2 5 6 0 1422168469065))
         (.cutT 306562500000
          (.linLeaf (some 4) 41 2 5 6 0 1418824926742)
          (.cutX 11019433594
           (.linLeaf (some 4) 41 2 5 6 0 1414587266065)
           (.linLeaf (some 4) 41 3 5 6 0 1419706616980))))
        (.cutT 299375000000
         (.cutY 256581250000
          (.cutT 292187500000
           (.linLeaf (some 3) 42 2 5 6 0 1457711696930)
           (.linLeaf (some 4) 42 2 5 6 0 1454194287864))
          (.linLeaf (some 4) 43 2 5 6 0 1474896812639))
         (.cutY 260374609375
          (.cutT 306562500000
           (.linLeaf (some 4) 43 2 5 6 0 1453891777239)
           (.cutY 256019433594
            (.cutX 11019433594
             (.linLeaf (some 4) 43 2 5 6 0 1445610798404)
             (.linLeaf (some 4) 43 3 5 6 0 1450730149319))
            (.cutT 310156250000
             (.constLeaf (some 4) 44 2 5 7 0)
             (.constLeaf (some 4) 45 2 5 7 0))))
          (.cutT 306562500000
           (.linLeaf (some 4) 44 2 5 7 0 1475073228398)
           (.cutX 11019433594
            (.linLeaf (some 4) 45 2 5 7 0 1470366860413)
            (.constLeaf (some 4) 45 3 5 7 0)))))))
      (.cutT 299375000000
       (.linLeaf (some 4) 42 2 5 6 0 1458504102503)
       (.cutY 260374609375
        (.cutX 15374609375
         (.cutT 306562500000
          (.linLeaf (some 4) 42 2 5 6 0 1440901378352)
          (.cutY 256019433594
           (.linLeaf (some 4) 42 3 5 6 0 1433476311703)
           (.constLeaf (some 4) 45 3 5 7 0)))
         (.linLeaf (some 4) 43 3 5 6 0 1446906236036))
        (.cutX 15374609375
         (.linLeaf (some 4) 45 2 5 7 0 1478637680282)
         (.linLeaf (some 4) 46 3 5 7 0 1488863570990)))))
     (.cutT 299375000000
      (.linLeaf (some 4) 43 3 5 6 0 1469968071124)
      (.cutY 260374609375
       (.linLeaf (some 4) 44 3 5 6 0 1455186210172)
       (.linLeaf (some 4) 46 3 5 7 0 1497143545126)))))
    (by decide +kernel)

theorem chunk_52 : Box.Covered Ufn ⟨313750000000, 342500000000, 25000000000, 78775000000, 23775000000, 61560937500⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 61560937500
    (.cutX 60000000000
     (.cutY 25000000000
      (.cutX 42500000000
       (.cutT 328125000000
        (.linLeaf (some 7) 22 3 0 3 1 1103821744526)
        (.linLeaf (some 7) 23 3 0 3 1 1102920746250))
       .empty)
      (.cutY 60000000000
       (.cutX 42500000000
        (.cutY 42500000000
         (.cutT 328125000000
          (.cutT 320937500000
           (.linLeaf (some 6) 23 3 1 3 1 1119839823885)
           (.linLeaf (some 7) 23 3 1 3 1 1119178103322))
          (.cutT 335312500000
           (.linLeaf (some 7) 24 3 1 3 1 1118763112849)
           (.linLeaf (some 7) 24 3 1 3 1 1118277272367)))
         (.cutY 51250000000
          (.cutT 328125000000
           (.cutT 320937500000
            (.linLeaf (some 6) 24 3 1 3 1 1142483119804)
            (.linLeaf (some 6) 25 3 1 3 1 1141595742979))
           (.cutX 33750000000
            (.linLeaf (some 7) 25 3 1 3 1 1133352334469)
            (.linLeaf (some 7) 26 3 1 3 1 1147744893235)))
          (.cutT 328125000000
           (.cutX 33750000000
            (.linLeaf (some 6) 25 3 1 3 1 1149078013447)
            (.cutX 38125000000
             (.linLeaf (some 6) 26 3 1 3 1 1160233574456)
             (.linLeaf (some 6) 26 3 1 3 1 1167518726350)))
           (.cutY 52333984375
            (.linLeaf (some 7) 26 3 1 3 1 1148573496446)
            (.cutT 335312500000
             (.linLeaf (some 6) 26 3 1 4 1 1156203617462)
             (.linLeaf (some 7) 27 3 1 4 1 1155631941680))))))
        (.cutY 42500000000
         (.cutX 51250000000
          (.cutY 33750000000
           .empty
           (.cutT 328125000000
            (.cutT 320937500000
             (.linLeaf (some 6) 25 3 1 3 1 1150214761963)
             (.linLeaf (some 6) 25 3 1 3 1 1149279232908))
            (.linLeaf (some 7) 26 3 1 3 1 1147744893235)))
          .empty)
         (.cutT 328125000000
          (.cutT 320937500000
           (.linLeaf (some 6) 26 3 1 3 1 1178628346937)
           (.cutX 56999121094
            (.cutY 56999121094
             (.linLeaf (some 6) 27 3 1 3 1 1172961887552)
             (.linLeaf (some 6) 28 3 1 4 1 1187885060681))
            (.cutY 56999121094
             (.linLeaf (some 6) 28 4 1 3 1 1187885060681)
             (.constLeaf (some 6) 29 4 1 4 1))))
          (.cutX 52333984375
           (.cutY 52333984375
            (.cutX 47416992187
             (.linLeaf (some 7) 27 3 1 3 1 1159886403702)
             (.linLeaf (some 7) 27 3 1 3 1 1167811460660))
            (.cutX 47416992187
             (.linLeaf (some 7) 28 3 1 4 1 1174082487768)
             (.linLeaf (some 7) 28 3 1 4 1 1181908766340)))
           (.cutY 52333984375
            (.cutX 56166992187
             (.linLeaf (some 7) 28 4 1 3 1 1174880635156)
             .empty)
            (.linLeaf (some 6) 29 4 1 4 1 1192002996435))))))
       (.cutX 42500000000
        (.cutT 328125000000
         (.cutT 320937500000
          (.linLeaf (some 6) 26 3 2 3 1 1166146970081)
          (.linLeaf (some 6) 26 3 2 4 1 1165155209573))
         (.cutT 335312500000
          (.linLeaf (some 6) 27 3 2 4 1 1164094561112)
          (.linLeaf (some 7) 27 3 2 4 1 1163436559568)))
        (.cutT 328125000000
         (.cutX 51250000000
          (.linLeaf (some 6) 28 3 2 3 1 1186998424810)
          (.linLeaf (some 6) 29 3 2 3 1 1201296797324))
         (.cutX 52333984375
          (.cutX 47416992187
           (.linLeaf (some 7) 28 3 2 4 1 1181822374538)
           (.linLeaf (some 6) 29 3 2 4 1 1189671310082))
          (.linLeaf (some 6) 30 4 2 4 1 1199743472336))))))
     (.cutY 25000000000
      .empty
      (.cutY 60000000000
       (.cutY 42500000000
        .empty
        (.cutY 51250000000
         .empty
         (.cutT 328125000000
          (.linLeaf (some 6) 29 3 1 3 2 1201296797324)
          (.cutT 335312500000
           (.constLeaf (some 6) 30 4 1 3 2)
           (.linLeaf (some 6) 30 4 1 4 2 1199072511997)))))
       (.cutT 328125000000
        (.constLeaf (some 6) 29 3 2 3 2)
        (.linLeaf (some 6) 30 4 2 4 2 1207472511923)))))
    (.cutY 25000000000
     .empty
     (.cutY 60000000000
      .empty
      (.cutX 70167968750
       (.cutT 328125000000
        (.linLeaf (some 6) 30 4 2 3 2 1217865191819)
        (.cutT 335312500000
         (.linLeaf (some 6) 30 4 2 4 2 1216907129016)
         (.linLeaf (some 6) 31 4 2 4 2 1215561160032)))
       .empty))))
    (by decide +kernel)

theorem chunk_63 : Box.Covered Ufn ⟨285000000000, 342500000000, 78775000000, 138775000000, 78775000000, 138775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 313750000000
    (.cutX 105000000000
     (.cutY 105000000000
      (.cutT 299375000000
       (.linLeaf (some 4) 34 4 2 4 2 1321340832558)
       (.linLeaf (some 4) 35 4 2 4 2 1316174648124))
      (.cutT 299375000000
       (.linLeaf (some 4) 37 4 3 4 2 1373797504993)
       (.cutY 130374609375
        (.linLeaf (some 4) 38 4 3 4 2 1360561774602)
        (.linLeaf (some 4) 40 4 3 5 2 1389615777433))))
     (.cutY 105000000000
      (.cutY 91887500000
       .empty
       (.cutY 98443750000
        .empty
        (.linLeaf (some 4) 39 4 2 4 3 1383737845659)))
      (.linLeaf (some 4) 41 4 3 4 3 1418344236800)))
    (.cutX 121560937500
     (.cutY 121560937500
      (.cutX 105000000000
       (.cutY 105000000000
        (.cutT 328125000000
         (.cutT 320937500000
          (.linLeaf (some 5) 35 4 2 4 2 1313931770438)
          (.linLeaf (some 6) 36 4 2 4 2 1312116031844))
         (.cutT 335312500000
          (.linLeaf (some 6) 36 4 2 4 2 1310990415492)
          (.linLeaf (some 6) 37 4 2 4 2 1309673139986)))
        (.cutT 328125000000
         (.linLeaf (some 5) 38 4 3 4 2 1347641905236)
         (.cutY 112333984375
          (.linLeaf (some 6) 39 4 3 4 2 1337028066872)
          (.linLeaf (some 6) 40 4 3 5 2 1350943239477))))
       (.cutY 105000000000
        (.cutY 91887500000
         .empty
         (.cutY 98443750000
          .empty
          (.cutY 101721875000
           .empty
           (.cutT 328125000000
            (.linLeaf (some 5) 39 4 2 4 3 1367082794067)
            (.cutT 335312500000
             (.constLeaf (some 6) 41 4 2 4 3)
             (.constLeaf (some 6) 42 4 2 4 3))))))
        (.cutT 328125000000
         (.linLeaf (some 5) 41 4 3 4 3 1383890704015)
         (.cutT 335312500000
          (.cutX 112333984375
           (.constLeaf (some 6) 42 4 3 4 3)
           (.constLeaf (some 6) 43 5 3 4 3))
          (.cutT 338906250000
           (.constLeaf (some 6) 43 4 3 4 3)
           (.constLeaf (some 6) 43 4 3 4 3))))))
      (.cutX 105000000000
       (.cutT 328125000000
        (.linLeaf (some 5) 40 4 3 5 2 1376256521399)
        (.linLeaf (some 6) 41 4 3 5 2 1373160055180))
       (.linLeaf (some 6) 43 4 3 5 3 1406864489606)))
     (.cutY 105000000000
      .empty
      (.cutY 121560937500
       (.linLeaf (some 6) 43 5 3 4 3 1406864489606)
       (.linLeaf (some 6) 45 5 3 5 3 1435087813357)))))
    (by decide +kernel)

theorem chunk_67 : Box.Covered Ufn ⟨285000000000, 342500000000, 138775000000, 490000000000, 160000000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 203775000000
    (.cutY 220000000000
     (.cutT 313750000000
      (.cutY 203775000000
       (.cutX 160000000000
        (.linLeaf (some 4) 51 5 4 5 3 1568503690066)
        (.linLeaf (some 4) 55 5 4 5 4 1624277201279))
       (.cutX 160000000000
        (.constLeaf (some 4) 56 5 4 6 3)
        (.linLeaf (some 4) 58 5 4 6 4 1675760442399)))
      (.cutX 186560937500
       (.cutY 186560937500
        (.cutX 160000000000
         (.linLeaf (some 6) 52 5 4 5 3 1539260550472)
         (.linLeaf (some 6) 55 5 4 5 4 1579191800947))
        (.cutX 160000000000
         (.linLeaf (some 6) 55 5 4 6 3 1589398209245)
         (.linLeaf (some 6) 58 5 4 6 4 1629329459720)))
       (.cutY 186560937500
        (.linLeaf (some 6) 57 6 4 5 4 1615771401160)
        (.constLeaf (some 6) 63 6 4 6 4))))
     (.cutY 285000000000
      (.cutT 313750000000
       (.cutY 268775000000
        (.cutX 160000000000
         (.linLeaf (some 4) 58 5 5 6 3 1675760442399)
         (.linLeaf (some 4) 61 5 5 6 4 1731533953612))
        (.cutX 160000000000
         (.constLeaf (some 4) 63 5 5 7 3)
         (.constLeaf (some 4) 68 5 5 7 4)))
       (.cutX 186560937500
        (.cutY 251560937500
         (.cutX 160000000000
          (.linLeaf (some 6) 59 5 5 6 3 1643714006249)
          (.linLeaf (some 6) 62 5 5 6 4 1683645256724))
         (.cutX 160000000000
          (.linLeaf (some 6) 62 5 5 7 3 1698029803253)
          (.constLeaf (some 6) 68 5 5 7 4)))
        (.cutT 328125000000
         (.constLeaf (some 5) 69 6 5 6 4)
         (.constLeaf (some 6) 70 6 5 6 4))))
      (.cutY 350000000000
       (.cutT 313750000000
        (.cutY 338775000000
         (.cutX 160000000000
          (.linLeaf (some 4) 65 5 6 7 3 1791597734919)
          (.linLeaf (some 4) 69 5 6 7 4 1847371246132))
         (.constLeaf (some 4) 75 5 6 8 3))
        (.cutX 186560937500
         (.cutY 321560937500
          (.cutX 160000000000
           (.constLeaf (some 6) 69 5 6 7 3)
           (.constLeaf (some 6) 72 5 6 7 4))
          (.cutT 328125000000
           (.constLeaf (some 5) 74 5 6 8 3)
           (.constLeaf (some 6) 75 5 6 8 3)))
         (.constLeaf (some 6) 77 6 6 7 4)))
       (.cutX 160000000000
        (.linLeaf (some 5) 75 5 7 8 3 1874231257242)
        (.linLeaf (some 5) 78 5 7 8 4 1927963971271)))))
    (.cutY 220000000000
     (.cutX 268775000000
      (.cutT 313750000000
       (.cutY 203775000000
        (.cutX 220000000000
         (.linLeaf (some 4) 58 6 4 5 4 1675760442399)
         .empty)
        (.cutT 299375000000
         (.constLeaf (some 4) 67 6 4 6 4)
         (.constLeaf (some 4) 68 6 4 6 4)))
       (.cutY 186560937500
        .empty
        (.cutX 220000000000
         (.constLeaf (some 6) 65 6 4 6 4)
         (.cutT 328125000000
          (.constLeaf (some 5) 69 6 4 6 5)
          (.constLeaf (some 6) 70 6 4 6 5)))))
      .empty)
     (.cutX 268775000000
      (.cutY 285000000000
       (.cutY 268775000000
        (.cutX 220000000000
         (.linLeaf (some 5) 67 6 5 6 4 1754365972102)
         (.linLeaf (some 5) 70 6 5 6 5 1808098686130))
        (.cutT 313750000000
         (.constLeaf (some 4) 75 6 5 7 4)
         (.constLeaf (some 6) 77 6 5 7 4)))
       (.cutY 350000000000
        (.cutT 313750000000
         (.cutX 220000000000
          (.constLeaf (some 4) 77 6 6 7 4)
          (.cutT 299375000000
           (.constLeaf (some 4) 81 6 6 7 5)
           (.constLeaf (some 4) 82 6 6 7 5)))
         (.cutY 321560937500
          (.cutT 328125000000
           (.constLeaf (some 5) 80 6 6 7 4)
           (.constLeaf (some 6) 81 6 6 7 4))
          (.constLeaf (some 6) 84 6 6 8 4)))
        (.cutX 220000000000
         (.constLeaf (some 5) 86 6 7 8 4)
         (.linLeaf (some 5) 85 6 7 8 5 2031296113633))))
      (.cutY 285000000000
       (.cutX 338775000000
        (.cutY 268775000000
         (.cutX 285000000000
          (.linLeaf (some 5) 74 7 5 6 5 1861831400159)
          .empty)
         (.cutT 313750000000
          (.constLeaf (some 4) 83 7 5 7 5)
          (.constLeaf (some 6) 85 7 5 7 5)))
        .empty)
       (.cutX 338775000000
        (.cutY 350000000000
         (.cutT 313750000000
          (.constLeaf (some 4) 90 7 6 7 5)
          (.cutT 328125000000
           (.constLeaf (some 5) 91 7 6 7 5)
           (.constLeaf (some 6) 92 7 6 7 5)))
         (.cutT 313750000000
          (.constLeaf (some 4) 96 7 7 8 5)
          (.constLeaf (some 6) 97 7 7 8 5)))
        (.cutY 338775000000
         (.cutT 313750000000
          (.constLeaf (some 4) 96 8 6 7 6)
          (.constLeaf (some 6) 97 8 6 7 6))
         (.constLeaf (some 5) 106 8 6 8 6)))))))
    (by decide +kernel)

theorem chunk_79 : Box.Covered Ufn ⟨342500000000, 371250000000, 0, 42693750000, 167693750000, 232693750000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 220000000000
    (.cutX 25000000000
     (.cutT 356875000000
      (.cutT 349687500000
       (.cutX 12500000000
        (.cutT 346093750000
         (.linLeaf (some 6) 39 3 4 6 0 1336837318589)
         (.linLeaf (some 6) 39 3 4 6 0 1335999239799))
        (.linLeaf (some 6) 41 3 4 6 0 1356524701276))
       (.cutX 12500000000
        (.cutT 353281250000
         (.cutT 351484375000
          (.linLeaf (some 6) 39 3 4 6 0 1335781356349)
          (.linLeaf (some 6) 40 3 4 6 0 1335336089064))
         (.cutT 355078125000
          (.linLeaf (some 6) 40 3 4 6 0 1334881965240)
          (.linLeaf (some 7) 40 3 4 6 0 1334480738659)))
        (.linLeaf (some 6) 41 3 4 6 0 1354644724271)))
      (.cutX 12500000000
       (.cutX 6250000000
        (.cutY 193846875000
         (.cutT 364062500000
          (.cutT 360468750000
           (.linLeaf (some 7) 38 3 4 6 0 1306842893002)
           (.linLeaf (some 7) 39 3 4 6 0 1306529857704))
          (.cutT 367656250000
           (.linLeaf (some 7) 39 3 4 6 0 1306166937261)
           (.linLeaf (some 7) 39 3 4 6 0 1305757191018)))
         (.cutY 206923437500
          (.cutT 364062500000
           (.cutT 360468750000
            (.linLeaf (some 7) 40 3 4 6 0 1339571706587)
            (.linLeaf (some 7) 41 3 4 6 0 1339225281975))
           (.linLeaf (some 7) 41 3 4 6 0 1337769787697))
          (.cutT 364062500000
           (.cutT 360468750000
            (.linLeaf (some 7) 42 3 4 6 0 1361390915644)
            (.linLeaf (some 7) 42 3 4 6 0 1361022231488))
           (.cutY 217458496094
            (.linLeaf (some 7) 43 3 4 6 0 1357364122425)
            (.linLeaf (some 7) 43 3 4 7 0 1368215835727)))))
        (.cutY 193846875000
         (.cutT 364062500000
          (.linLeaf (some 7) 39 3 4 6 0 1316362074497)
          (.linLeaf (some 7) 40 3 4 6 0 1315587895062))
         (.cutT 364062500000
          (.linLeaf (some 7) 42 3 4 6 0 1359875410539)
          (.cutY 217458496094
           (.linLeaf (some 7) 43 3 4 6 0 1356885656395)
           (.linLeaf (some 7) 44 3 4 7 0 1378589082999)))))
       (.cutT 364062500000
        (.linLeaf (some 7) 42 3 4 6 0 1353716783876)
        (.cutY 217458496094
         (.linLeaf (some 7) 42 3 4 6 0 1350742100698)
         (.linLeaf (some 7) 45 3 4 7 0 1394148953907)))))
     (.cutX 33846875000
      (.cutY 193846875000
       (.cutT 356875000000
        (.cutT 349687500000
         (.linLeaf (some 6) 40 3 4 6 1 1352494663569)
         (.linLeaf (some 6) 41 3 4 6 1 1350635937204))
        (.cutX 32640234375
         (.linLeaf (some 7) 42 3 4 6 1 1346620852267)
         (.linLeaf (some 7) 42 4 4 6 1 1353936337418)))
       (.cutT 356875000000
        (.cutT 349687500000
         (.linLeaf (some 6) 43 3 4 6 1 1396353422443)
         (.linLeaf (some 6) 44 3 4 6 1 1394263426105))
        (.cutX 32640234375
         (.linLeaf (some 7) 45 3 4 6 1 1389872915305)
         (.linLeaf (some 7) 45 4 4 6 1 1397188400456))))
      (.cutT 356875000000
       (.linLeaf (some 6) 43 3 4 6 1 1386235142710)
       (.linLeaf (some 7) 44 4 4 6 1 1383875625796))))
    (.cutX 25000000000
     (.cutT 356875000000
      (.cutX 12500000000
       (.cutX 6250000000
        (.cutT 349687500000
         (.cutY 226346875000
          (.cutT 346093750000
           (.linLeaf (some 6) 42 3 5 6 0 1380944274559)
           (.linLeaf (some 6) 42 3 5 6 0 1379996454056))
          (.linLeaf (some 6) 43 3 5 6 0 1390145906624))
         (.cutY 227718652344
          (.cutX 3125000000
           (.cutX 1562500000
            (.cutT 353281250000
             (.linLeaf (some 6) 42 3 5 6 0 1376228608122)
             (.cutY 225192358399
              (.linLeaf (some 6) 42 3 5 6 0 1373094897965)
              (.constLeaf (some 6) 43 3 5 7 0)))
            (.linLeaf (some 6) 43 3 5 6 0 1377341988580))
           (.linLeaf (some 6) 43 3 5 6 0 1381251728892))
          (.linLeaf (some 6) 43 3 5 7 0 1389232812117)))
        (.cutT 349687500000
         (.linLeaf (some 6) 43 3 5 6 0 1395305298202)
         (.cutY 227718652344
          (.linLeaf (some 6) 43 3 5 6 0 1389071209518)
          (.linLeaf (some 6) 44 3 5 7 0 1399658786284))))
       (.cutT 349687500000
        (.linLeaf (some 6) 44 3 5 6 0 1411027161820)
        (.cutY 227718652344
         (.linLeaf (some 6) 44 3 5 6 0 1404710170768)
         (.linLeaf (some 6) 45 3 5 7 0 1415297747534))))
      (.cutT 364062500000
       (.cutY 222640234375
        (.linLeaf (some 7) 44 3 5 6 0 1389027824878)
        (.linLeaf (some 7) 45 3 5 7 0 1399587698877))
       (.linLeaf (some 7) 45 3 5 7 0 1396418831116)))
     (.cutT 356875000000
      (.linLeaf (some 6) 46 3 5 6 1 1432953592303)
      (.cutX 32640234375
       (.cutY 222640234375
        (.linLeaf (some 7) 46 3 5 6 1 1413682157887)
        (.linLeaf (some 7) 47 3 5 7 1 1424178625808))
       (.cutT 364062500000
        (.constLeaf (some 7) 49 4 5 6 1)
        (.constLeaf (some 7) 49 4 5 7 1))))))
    (by decide +kernel)

theorem chunk_92 : Box.Covered Ufn ⟨371250000000, 385625000000, 25000000000, 490000000000, 0, 22173437500⟩ :=
  CoverTree.sound utab_mono tan_ok _
    .empty
    (by decide +kernel)

theorem chunk_94 : Box.Covered Ufn ⟨371250000000, 385625000000, 25000000000, 490000000000, 82173437500, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 82173437500
    (.cutY 147173437500
     (.cutX 60000000000
      (.cutY 105000000000
       (.cutT 378437500000
        (.linLeaf (some 7) 35 4 2 5 1 1225180475227)
        (.linLeaf (some 8) 35 4 2 5 1 1224458645776))
       (.cutT 378437500000
        (.linLeaf (some 7) 38 4 3 5 1 1278957695459)
        (.cutY 141785058594
         (.linLeaf (some 8) 38 4 3 5 1 1273619739034)
         (.linLeaf (some 8) 41 4 3 6 1 1308399740918))))
      (.cutY 105000000000
       (.linLeaf (some 7) 38 4 2 5 2 1270617383485)
       (.linLeaf (some 7) 42 4 3 5 2 1324026513074)))
     (.cutY 212173437500
      (.cutX 60000000000
       (.cutY 160000000000
        (.linLeaf (some 7) 42 4 3 6 1 1322240645304)
        (.linLeaf (some 7) 45 4 4 6 1 1375649774893))
       (.cutY 160000000000
        (.linLeaf (some 7) 45 4 3 6 2 1369218853496)
        (.linLeaf (some 7) 48 4 4 6 2 1422627983085)))
      (.cutY 282173437500
       (.cutX 60000000000
        (.cutY 220000000000
         (.linLeaf (some 7) 49 4 4 7 1 1424950509898)
         (.linLeaf (some 7) 52 4 5 7 1 1482468034071))
        (.cutY 220000000000
         (.linLeaf (some 7) 52 4 4 7 2 1471928718090)
         (.linLeaf (some 7) 55 4 5 7 2 1529446242263)))
       (.cutX 60000000000
        (.cutY 285000000000
         (.linLeaf (some 7) 56 4 5 8 1 1535877163660)
         (.cutY 350000000000
          (.linLeaf (some 7) 60 4 6 8 1 1591608820062)
          (.linLeaf (some 7) 63 4 7 8 1 1646803817421)))
        (.cutY 285000000000
         (.constLeaf (some 7) 60 4 5 8 2)
         (.cutY 350000000000
          (.linLeaf (some 7) 63 4 6 8 2 1638587028254)
          (.constLeaf (some 7) 68 4 7 8 2)))))))
    (.cutX 147173437500
     (.cutY 147173437500
      (.cutX 105000000000
       (.cutY 105000000000
        (.linLeaf (some 7) 41 5 2 5 2 1307592934739)
        (.linLeaf (some 7) 44 5 3 5 2 1361002064328))
       (.cutY 105000000000
        (.linLeaf (some 7) 44 5 2 5 3 1361002064328)
        (.linLeaf (some 7) 48 5 3 5 3 1414411193917)))
      (.cutY 212173437500
       (.cutX 105000000000
        (.cutY 160000000000
         (.linLeaf (some 7) 47 5 3 6 2 1406194404750)
         (.linLeaf (some 7) 51 5 4 6 2 1459603534339))
        (.cutY 160000000000
         (.linLeaf (some 7) 51 5 3 6 3 1459603534339)
         (.linLeaf (some 7) 54 5 4 6 3 1513012663928)))
       (.cutY 282173437500
        (.cutX 105000000000
         (.cutY 220000000000
          (.constLeaf (some 7) 56 5 4 7 2)
          (.linLeaf (some 7) 58 5 5 7 2 1566421793517))
         (.cutY 220000000000
          (.constLeaf (some 7) 60 5 4 7 3)
          (.linLeaf (some 7) 61 5 5 7 3 1619830923106)))
        (.cutX 105000000000
         (.cutY 285000000000
          (.constLeaf (some 7) 63 5 5 8 2)
          (.cutY 350000000000
           (.linLeaf (some 7) 65 5 6 8 2 1675562579508)
           (.constLeaf (some 7) 70 5 7 8 2)))
         (.cutY 285000000000
          (.constLeaf (some 7) 68 5 5 8 3)
          (.cutY 350000000000
           (.linLeaf (some 7) 69 5 6 8 3 1728971709097)
           (.constLeaf (some 7) 75 5 7 8 3)))))))
     (.cutY 105000000000
      .empty
      (.cutY 160000000000
       (.cutX 212173437500
        (.cutY 147173437500
         (.cutX 160000000000
          (.linLeaf (some 7) 51 6 3 5 3 1459603534339)
          .empty)
         (.cutX 160000000000
          (.constLeaf (some 7) 55 6 3 6 3)
          (.linLeaf (some 7) 57 6 3 6 4 1558205004349)))
        .empty)
       (.cutX 212173437500
        (.cutY 220000000000
         (.cutY 212173437500
          (.cutX 160000000000
           (.linLeaf (some 7) 57 6 4 6 3 1558205004349)
           (.linLeaf (some 7) 61 6 4 6 4 1611614133938))
          (.constLeaf (some 7) 68 6 4 7 3))
         (.cutY 285000000000
          (.cutX 160000000000
           (.constLeaf (some 7) 69 6 5 7 3)
           (.cutY 282173437500
            (.linLeaf (some 7) 68 6 5 7 4 1718432393116)
            (.constLeaf (some 7) 75 6 5 8 4)))
          (.cutX 160000000000
           (.constLeaf (some 7) 76 6 6 8 3)
           (.cutY 350000000000
            (.linLeaf (some 7) 75 6 6 8 4 1827573179107)
            (.constLeaf (some 7) 82 6 7 8 4)))))
        (.cutY 220000000000
         (.cutX 282173437500
          (.cutX 220000000000
           (.constLeaf (some 7) 68 7 4 6 4)
           (.cutY 212173437500
            .empty
            (.constLeaf (some 7) 75 7 4 7 5)))
          .empty)
         (.cutX 282173437500
          (.cutY 285000000000
           (.cutX 220000000000
            (.constLeaf (some 7) 75 7 5 7 4)
            (.cutY 282173437500
             (.linLeaf (some 7) 75 7 5 7 5 1825250652294)
             (.constLeaf (some 7) 82 7 5 8 5)))
           (.cutT 378437500000
            (.constLeaf (some 7) 89 7 6 8 4)
            (.constLeaf (some 8) 89 7 6 8 4)))
          (.cutY 282173437500
           (.constLeaf (some 7) 90 8 5 7 5)
           (.constLeaf (some 7) 97 8 5 8 5)))))))))
    (by decide +kernel)

end Cert
end Low
end Lieb
