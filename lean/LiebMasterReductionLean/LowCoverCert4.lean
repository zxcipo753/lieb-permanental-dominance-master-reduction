module

public import LiebMasterReductionLean.LowTimeCert

@[expose] public section
noncomputable section
namespace Lieb
namespace Low
namespace Cert

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem chunk_4 : Box.Covered Ufn ⟨0, 170000000000, 60000000000, 490000000000, 0, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 25000000000
    .empty
    (.cutY 60000000000
     (.cutX 105000000000
      (.cutY 42500000000
       .empty
       (.cutY 51250000000
        .empty
        (.linLeaf none 22 2 1 1 2 1284399375000)))
      .empty)
     (.cutX 105000000000
      (.cutY 105000000000
       (.linLeaf none 25 2 2 2 2 1339735000000)
       (.cutY 160000000000
        (.linLeaf none 31 2 3 3 2 1442685000000)
        (.cutY 220000000000
         (.linLeaf none 37 2 4 4 2 1561077500000)
         (.cutY 285000000000
          (.linLeaf none 44 2 5 5 2 1689765000000)
          (.cutY 350000000000
           (.linLeaf none 51 2 6 6 2 1823600000000)
           (.cutY 420000000000
            (.linLeaf none 58 2 7 7 2 1962582500000)
            (.linLeaf none 66 2 8 8 2 2106712500000)))))))
      (.cutY 105000000000
       (.cutX 160000000000
        (.linLeaf none 31 3 2 2 3 1442685000000)
        .empty)
       (.cutX 160000000000
        (.cutY 160000000000
         (.linLeaf none 36 3 3 3 3 1545635000000)
         (.cutY 220000000000
          (.linLeaf none 42 3 4 4 3 1664027500000)
          (.cutY 285000000000
           (.linLeaf none 49 3 5 5 3 1792715000000)
           (.cutY 350000000000
            (.linLeaf none 56 3 6 6 3 1926550000000)
            (.cutY 420000000000
             (.linLeaf none 64 3 7 7 3 2065532500000)
             (.linLeaf none 71 3 8 8 3 2209662500000))))))
        (.cutY 160000000000
         (.cutX 220000000000
          (.linLeaf none 42 4 3 3 4 1664027500000)
          .empty)
         (.cutX 220000000000
          (.cutY 220000000000
           (.linLeaf none 49 4 4 4 4 1782420000000)
           (.cutY 285000000000
            (.linLeaf none 56 4 5 5 4 1911107500000)
            (.cutY 350000000000
             (.linLeaf none 63 4 6 6 4 2044942500000)
             (.cutY 420000000000
              (.linLeaf none 70 4 7 7 4 2183925000000)
              (.linLeaf none 78 4 8 8 4 2328055000000)))))
          (.cutY 220000000000
           (.cutX 285000000000
            (.linLeaf none 56 5 4 4 5 1911107500000)
            .empty)
           (.cutX 285000000000
            (.cutY 285000000000
             (.linLeaf none 62 5 5 5 5 2039795000000)
             (.cutY 350000000000
              (.linLeaf none 69 5 6 6 5 2173630000000)
              (.cutY 420000000000
               (.constLeaf none 84 5 7 7 5)
               (.constLeaf none 92 5 8 8 5))))
            (.cutY 285000000000
             (.cutX 350000000000
              (.linLeaf none 69 6 5 5 6 2173630000000)
              .empty)
             (.cutX 350000000000
              (.cutY 350000000000
               (.constLeaf none 84 6 6 6 6)
               (.cutY 420000000000
                (.constLeaf none 91 6 7 7 6)
                (.constLeaf none 99 6 8 8 6)))
              (.cutY 350000000000
               (.cutX 420000000000
                (.constLeaf none 91 7 6 6 7)
                .empty)
               (.cutX 420000000000
                (.cutT 85000000000
                 (.constLeaf none 104 7 7 7 7)
                 (.constLeaf none 106 7 7 7 7))
                (.constLeaf none 114 8 7 7 8))))))))))))))
    (by decide +kernel)

theorem chunk_9 : Box.Covered Ufn ⟨170000000000, 285000000000, 0, 31100000000, 191100000000, 256100000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 227500000000
    (.cutY 220000000000
     (.cutX 25000000000
      (.cutX 12500000000
       (.cutT 198750000000
        (.linLeaf (some 1) 31 1 4 5 0 1427441759109)
        (.linLeaf (some 1) 33 1 4 5 0 1411030176128))
       (.linLeaf (some 1) 34 1 4 5 0 1435169633781))
      (.linLeaf (some 1) 35 1 4 5 1 1453212779542))
     (.cutX 25000000000
      (.cutX 12500000000
       (.cutY 238050000000
        (.cutT 198750000000
         (.constLeaf (some 1) 36 1 5 5 0)
         (.linLeaf (some 1) 35 1 5 5 0 1456586990975))
        (.linLeaf (some 1) 37 1 5 5 0 1491481709664))
       (.linLeaf (some 1) 38 1 5 5 0 1498223637784))
      (.linLeaf (some 1) 39 1 5 5 1 1516266783545)))
    (.cutY 233243750000
     (.cutT 256250000000
      (.cutX 25000000000
       (.cutY 220000000000
        (.cutX 8243750000
         (.linLeaf (some 2) 34 1 4 5 0 1390216924015)
         (.linLeaf (some 2) 35 2 4 5 0 1413480471166))
        (.cutX 8243750000
         (.linLeaf (some 2) 36 1 5 5 0 1429433448624)
         (.linLeaf (some 2) 38 2 5 5 0 1452696995775)))
       (.cutY 220000000000
        (.linLeaf (some 2) 37 2 4 5 1 1434749169148)
        (.linLeaf (some 2) 39 2 5 5 1 1473965693757)))
      (.cutY 220000000000
       (.cutX 25000000000
        (.cutY 219335937500
         (.cutT 270625000000
          (.linLeaf (some 2) 36 2 4 5 0 1396172716476)
          (.cutY 211762109375
           (.cutX 12500000000
            (.cutY 201431054687
             (.cutT 277812500000
              (.linLeaf (some 3) 35 2 4 5 0 1364746091100)
              (.linLeaf (some 3) 35 2 4 5 0 1361086798497))
             (.linLeaf (some 3) 36 2 4 5 0 1379248734838))
            (.linLeaf (some 3) 37 2 4 5 0 1392317253247))
           (.linLeaf (some 3) 38 2 4 6 0 1406336351725)))
         (.cutT 270625000000
          (.linLeaf (some 2) 37 2 4 6 0 1422466805962)
          (.linLeaf (some 3) 38 2 4 6 0 1413675463229)))
        (.cutY 219335937500
         (.cutT 270625000000
          (.linLeaf (some 2) 38 2 4 5 1 1424468432151)
          (.cutY 211762109375
           (.linLeaf (some 3) 38 2 4 5 1 1408887936226)
           (.constLeaf (some 3) 40 2 4 6 1)))
         (.linLeaf (some 3) 40 2 4 6 1 1440777353264)))
       (.cutX 25000000000
        (.cutT 270625000000
         (.linLeaf (some 2) 38 2 5 6 0 1435120552205)
         (.linLeaf (some 3) 39 2 5 6 0 1426065890749))
        (.linLeaf (some 3) 41 2 5 6 1 1453150797174))))
     (.cutX 25000000000
      (.cutT 256250000000
       (.cutX 8243750000
        (.linLeaf (some 2) 38 1 5 6 0 1463026010709)
        (.linLeaf (some 2) 40 2 5 6 0 1486289557860))
       (.cutT 270625000000
        (.linLeaf (some 2) 40 2 5 6 0 1467965418311)
        (.linLeaf (some 3) 41 2 5 6 0 1458227270079)))
      (.cutT 256250000000
       (.linLeaf (some 2) 41 2 5 6 1 1507558255842)
       (.linLeaf (some 3) 43 2 5 6 1 1485268092768)))))
    (by decide +kernel)

theorem chunk_13 : Box.Covered Ufn ⟨170000000000, 285000000000, 31100000000, 76100000000, 60000000000, 105000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 227500000000
    (.cutX 60000000000
     (.cutY 76100000000
      (.cutX 45550000000
       (.cutY 68050000000
        (.cutX 38325000000
         (.cutT 198750000000
          (.constLeaf (some 1) 20 2 2 2 1)
          (.constLeaf (some 2) 21 2 2 2 1))
         (.linLeaf (some 2) 21 2 2 2 1 1206604652688))
        (.linLeaf (some 2) 22 2 2 2 1 1215124199083))
       (.linLeaf (some 2) 23 2 2 2 1 1235177645348))
      (.cutT 198750000000
       (.linLeaf (some 1) 23 2 2 3 1 1274933688524)
       (.linLeaf (some 2) 25 2 2 3 1 1264509167198)))
     (.cutY 76100000000
      (.linLeaf (some 2) 25 2 2 2 2 1264582339847)
      (.linLeaf (some 1) 27 2 2 3 2 1307867272343)))
    (.cutX 53243750000
     (.cutT 256250000000
      (.cutX 42171875000
       (.linLeaf (some 2) 24 2 2 3 1 1222413909056)
       (.linLeaf (some 2) 25 2 2 3 1 1242920612904))
      (.cutY 94335937500
       (.cutX 39335937500
        (.cutT 270625000000
         (.linLeaf (some 3) 24 2 2 3 1 1205712621212)
         (.cutY 86762109375
          (.cutX 31762109375
           (.linLeaf (some 4) 24 2 2 3 1 1189031763057)
           (.linLeaf (some 4) 25 3 2 3 1 1196059210965))
          (.cutT 277812500000
           (.constLeaf (some 3) 27 2 2 4 1)
           (.linLeaf (some 4) 27 3 2 4 1 1226052067740))))
        (.cutT 270625000000
         (.linLeaf (some 3) 26 3 2 3 1 1225548372881)
         (.cutY 86762109375
          (.linLeaf (some 4) 26 3 2 3 1 1214585417039)
          (.linLeaf (some 4) 28 3 2 4 1 1244868038966))))
       (.cutX 39335937500
        (.cutT 270625000000
         (.linLeaf (some 3) 27 2 2 4 1 1246536381127)
         (.cutX 31762109375
          (.linLeaf (some 4) 27 2 2 4 1 1235283410527)
          (.linLeaf (some 4) 28 3 2 4 1 1242178106903)))
        (.cutT 270625000000
         (.linLeaf (some 3) 28 3 2 4 1 1266264110118)
         (.linLeaf (some 3) 29 3 2 4 1 1260781131050)))))
     (.cutX 60000000000
      (.cutT 256250000000
       (.linLeaf (some 2) 26 3 2 3 1 1259444561178)
       (.cutY 94335937500
        (.cutT 270625000000
         (.linLeaf (some 3) 27 3 2 3 1 1244197683658)
         (.cutY 86762109375
          (.linLeaf (some 4) 27 3 2 3 1 1232686843288)
          (.linLeaf (some 3) 29 3 2 4 1 1263075945913)))
        (.cutT 270625000000
         (.constLeaf (some 3) 30 3 2 4 1)
         (.linLeaf (some 3) 30 3 2 4 1 1279007325477))))
      (.cutT 256250000000
       (.linLeaf (some 2) 28 3 2 3 2 1280482017258)
       (.cutY 94335937500
        (.cutT 270625000000
         (.linLeaf (some 2) 28 3 2 3 2 1264477868463)
         (.cutY 86762109375
          (.linLeaf (some 3) 28 3 2 3 2 1252548523362)
          (.linLeaf (some 3) 30 3 2 4 2 1282938660999)))
        (.cutT 270625000000
         (.linLeaf (some 2) 30 3 2 4 2 1305277816229)
         (.linLeaf (some 3) 31 3 2 4 2 1298838848391)))))))
    (by decide +kernel)

theorem chunk_22 : Box.Covered Ufn ⟨170000000000, 285000000000, 131100000000, 191100000000, 160000000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 220000000000
    (.cutT 227500000000
     (.cutY 191100000000
      (.cutX 160000000000
       (.linLeaf (some 1) 45 4 4 4 3 1622973559550)
       (.linLeaf (some 1) 48 4 4 4 4 1681177255553))
      (.cutX 160000000000
       (.constLeaf (some 1) 51 4 4 5 3)
       (.constLeaf (some 1) 55 4 4 5 4)))
     (.cutX 168243750000
      (.cutT 256250000000
       (.cutY 168243750000
        (.constLeaf (some 2) 48 4 4 4 3)
        (.cutX 160000000000
         (.linLeaf (some 2) 48 4 4 5 3 1632157814380)
         (.constLeaf (some 2) 54 4 4 5 4)))
       (.cutY 219335937500
        (.cutX 154335937500
         (.linLeaf (some 3) 49 4 4 5 3 1591431435244)
         (.cutX 160000000000
          (.linLeaf (some 3) 51 5 4 5 3 1617143065235)
          (.linLeaf (some 3) 52 5 4 5 4 1629516509145)))
        (.constLeaf (some 3) 55 4 4 6 3)))
      (.cutY 168243750000
       (.linLeaf (some 3) 50 5 4 4 4 1610031226672)
       (.linLeaf (some 3) 54 5 4 5 4 1663263540524))))
    (.cutY 285000000000
     (.cutT 227500000000
      (.cutY 256100000000
       (.cutX 160000000000
        (.constLeaf (some 1) 55 4 5 5 3)
        (.constLeaf (some 1) 59 4 5 5 4))
       (.cutT 198750000000
        (.constLeaf (some 1) 60 4 5 6 3)
        (.constLeaf (some 1) 62 4 5 6 3)))
      (.cutX 168243750000
       (.cutT 256250000000
        (.cutY 233243750000
         (.constLeaf (some 2) 55 4 5 5 3)
         (.cutX 160000000000
          (.linLeaf (some 2) 55 4 5 6 3 1753128259563)
          (.constLeaf (some 2) 61 4 5 6 4)))
        (.cutY 284335937500
         (.cutX 154335937500
          (.linLeaf (some 3) 56 4 5 6 3 1702640907524)
          (.cutT 270625000000
           (.constLeaf (some 2) 61 5 5 6 3)
           (.constLeaf (some 3) 62 5 5 6 3)))
         (.constLeaf (some 3) 62 4 5 7 3)))
       (.cutY 233243750000
        (.constLeaf (some 3) 59 5 5 5 4)
        (.linLeaf (some 3) 61 5 5 6 4 1778600220536))))
     (.cutY 350000000000
      (.cutT 227500000000
       (.cutX 160000000000
        (.cutT 198750000000
         (.constLeaf (some 1) 64 4 6 6 3)
         (.constLeaf (some 1) 65 4 6 6 3))
        (.cutT 198750000000
         (.constLeaf (some 1) 67 4 6 6 4)
         (.constLeaf (some 1) 69 4 6 6 4)))
       (.cutX 168243750000
        (.cutT 256250000000
         (.cutY 298243750000
          (.constLeaf (some 2) 62 4 6 6 3)
          (.constLeaf (some 2) 68 4 6 7 3))
         (.cutX 154335937500
          (.linLeaf (some 3) 63 4 6 7 3 1818889559017)
          (.constLeaf (some 3) 70 5 6 7 3)))
        (.cutT 256250000000
         (.constLeaf (some 2) 70 5 6 6 4)
         (.constLeaf (some 3) 72 5 6 7 4))))
      (.cutT 227500000000
       (.cutY 420000000000
        (.cutX 160000000000
         (.cutT 198750000000
          (.constLeaf (some 1) 72 4 7 7 3)
          (.constLeaf (some 1) 73 4 7 7 3))
         (.constLeaf (some 1) 76 4 7 7 4))
        (.cutT 198750000000
         (.constLeaf (some 1) 80 4 8 8 3)
         (.constLeaf (some 1) 80 4 8 8 3)))
       (.cutY 420000000000
        (.cutX 168243750000
         (.cutY 368243750000
          (.cutT 256250000000
           (.constLeaf (some 2) 70 4 7 7 3)
           (.constLeaf (some 3) 72 4 7 7 3))
          (.cutX 160000000000
           (.linLeaf (some 3) 72 4 7 8 3 1957599420894)
           (.constLeaf (some 3) 77 4 7 8 4)))
         (.cutT 256250000000
          (.constLeaf (some 2) 78 5 7 7 4)
          (.constLeaf (some 3) 80 5 7 7 4)))
        (.cutT 256250000000
         (.constLeaf (some 2) 80 4 8 8 3)
         (.constLeaf (some 3) 80 4 8 8 3)))))))
    (by decide +kernel)

theorem chunk_29 : Box.Covered Ufn ⟨285000000000, 313750000000, 23775000000, 25000000000, 105000000000, 138775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 121887500000
    (.cutT 299375000000
     (.linLeaf (some 4) 29 3 3 4 0 1242630101533)
     (.cutT 306562500000
      (.linLeaf (some 4) 29 3 3 4 0 1240618737718)
      (.linLeaf (some 5) 30 3 3 4 0 1238424168721)))
    (.cutT 299375000000
     (.linLeaf (some 4) 31 3 3 4 0 1271234495451)
     (.cutY 130374609375
      (.cutT 306562500000
       (.linLeaf (some 4) 31 3 3 4 0 1262249164451)
       (.cutY 126019433594
        (.linLeaf (some 4) 31 3 3 4 0 1256341141678)
        (.linLeaf (some 4) 31 3 3 5 0 1263419434962)))
      (.cutT 306562500000
       (.linLeaf (some 4) 32 3 3 5 0 1276418840562)
       (.linLeaf (some 4) 32 3 3 5 0 1273917934629)))))
    (by decide +kernel)

theorem chunk_32 : Box.Covered Ufn ⟨285000000000, 313750000000, 0, 25000000000, 138775000000, 160000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 23775000000
    (.cutX 11887500000
     (.cutT 299375000000
      (.cutT 292187500000
       (.linLeaf (some 4) 30 2 3 5 0 1274184265624)
       (.cutT 295781250000
        (.linLeaf (some 4) 31 2 3 5 0 1273200443107)
        (.linLeaf (some 4) 31 2 3 5 0 1272160736275)))
      (.cutX 5943750000
       (.cutT 306562500000
        (.cutT 302968750000
         (.linLeaf (some 4) 31 2 3 5 0 1266052995141)
         (.linLeaf (some 4) 31 2 3 5 0 1264881772348))
        (.cutT 310156250000
         (.cutT 308359375000
          (.linLeaf (some 4) 31 2 3 5 0 1264370985813)
          (.linLeaf (some 4) 31 2 3 5 0 1263818889438))
         (.cutT 311953125000
          (.linLeaf (some 4) 31 2 3 5 0 1263261685471)
          (.linLeaf (some 4) 31 2 3 5 0 1262699657571))))
       (.cutY 149387500000
        (.cutT 306562500000
         (.linLeaf (some 4) 31 2 3 5 0 1266200804010)
         (.cutX 11019433594
          (.cutT 310156250000
           (.linLeaf (some 4) 31 2 3 5 0 1264378331739)
           (.cutX 8803100586
            (.linLeaf (some 4) 31 2 3 5 0 1261380448277)
            (.linLeaf (some 4) 32 3 3 5 0 1265629393547)))
          (.linLeaf (some 4) 32 3 3 5 0 1268160731353)))
        (.cutT 306562500000
         (.cutT 302968750000
          (.linLeaf (some 4) 32 2 3 5 0 1285539524646)
          (.linLeaf (some 4) 32 2 3 5 0 1284386527417))
         (.cutX 11019433594
          (.cutT 310156250000
           (.linLeaf (some 4) 32 2 3 5 0 1282457593914)
           (.cutX 8803100586
            (.linLeaf (some 4) 32 2 3 5 0 1279351007405)
            (.linLeaf (some 4) 33 3 3 5 0 1283725419814)))
          (.linLeaf (some 4) 33 3 3 5 0 1286205142005))))))
     (.cutT 299375000000
      (.cutT 292187500000
       (.linLeaf (some 3) 32 2 3 5 0 1295057740250)
       (.cutX 19626464844
        (.linLeaf (some 4) 32 2 3 5 0 1289158367727)
        (.linLeaf (some 4) 33 3 3 5 0 1299565527706)))
      (.cutT 306562500000
       (.cutX 15374609375
        (.linLeaf (some 4) 32 2 3 5 0 1283175360661)
        (.linLeaf (some 4) 33 3 3 5 0 1293500096720))
       (.linLeaf (some 4) 33 3 3 5 0 1288050964754))))
    (.cutT 299375000000
     (.linLeaf (some 4) 33 3 3 5 0 1303855275080)
     (.cutT 306562500000
      (.linLeaf (some 4) 33 3 3 5 0 1301860106620)
      (.linLeaf (some 4) 34 3 3 5 0 1299344758887))))
    (by decide +kernel)

theorem chunk_36 : Box.Covered Ufn ⟨328125000000, 342500000000, 0, 6560937500, 138775000000, 160000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 335312500000
    (.cutT 331718750000
     (.cutT 329921875000
      (.cutT 329023437500
       (.linLeaf (some 6) 33 3 3 5 0 1259843991947)
       (.linLeaf (some 6) 33 3 3 5 0 1259729857861))
      (.cutT 330820312500
       (.linLeaf (some 6) 33 3 3 5 0 1259612986382)
       (.linLeaf (some 6) 33 3 3 5 0 1259493426954)))
     (.cutT 333515625000
      (.cutT 332617187500
       (.linLeaf (some 6) 33 3 3 5 0 1259371228199)
       (.linLeaf (some 6) 33 3 3 5 0 1259246437925))
      (.cutT 334414062500
       (.linLeaf (some 6) 33 3 3 5 0 1259119103144)
       (.linLeaf (some 6) 33 3 3 5 0 1258989270078))))
    (.cutT 338906250000
     (.cutT 337109375000
      (.cutT 336210937500
       (.linLeaf (some 6) 33 3 3 5 0 1258856984191)
       (.linLeaf (some 6) 33 3 3 5 0 1258722290183))
      (.cutT 338007812500
       (.linLeaf (some 6) 33 3 3 5 0 1258585232015)
       (.linLeaf (some 6) 33 3 3 5 0 1258445852925)))
     (.cutT 340703125000
      (.cutT 339804687500
       (.linLeaf (some 6) 33 3 3 5 0 1258304195430)
       (.linLeaf (some 6) 33 3 3 5 0 1258160301345))
      (.cutT 341601562500
       (.linLeaf (some 6) 33 3 3 5 0 1258014211798)
       (.linLeaf (some 6) 34 3 3 5 0 1257865967242)))))
    (by decide +kernel)

theorem chunk_38 : Box.Covered Ufn ⟨313750000000, 328125000000, 0, 6560937500, 160000000000, 186560937500⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 3280468750
    (.cutY 173280468750
     (.cutT 320937500000
      (.cutT 317343750000
       (.cutT 315546875000
        (.linLeaf (some 4) 33 2 4 5 0 1289525192156)
        (.linLeaf (some 4) 33 2 4 5 0 1288894670227))
       (.cutT 319140625000
        (.linLeaf (some 5) 34 2 4 5 0 1288326818100)
        (.cutX 3149261475
         (.linLeaf (some 5) 34 2 4 5 0 1287789087633)
         (.linLeaf (some 5) 34 3 4 5 0 1290595269798))))
      (.cutX 1999121094
       (.cutT 324531250000
        (.cutT 322734375000
         (.linLeaf (some 5) 34 2 4 5 0 1286372532730)
         (.cutX 842523194
          (.linLeaf (some 5) 34 2 4 5 0 1284945011352)
          (.linLeaf (some 5) 34 3 4 5 0 1286649891281)))
        (.cutT 326328125000
         (.linLeaf (some 6) 34 3 4 5 0 1285577488769)
         (.linLeaf (some 6) 34 3 4 5 0 1285343630922)))
       (.cutT 324531250000
        (.cutT 322734375000
         (.linLeaf (some 5) 34 3 4 5 0 1289174481232)
         (.linLeaf (some 5) 34 3 4 5 0 1288729007178))
        (.cutT 326328125000
         (.linLeaf (some 6) 34 3 4 5 0 1288371658340)
         (.linLeaf (some 6) 34 3 4 5 0 1288135512362)))))
     (.cutT 320937500000
      (.cutT 317343750000
       (.linLeaf (some 4) 35 2 4 5 0 1311598831150)
       (.cutY 184292944336
        (.cutY 178786706543
         (.cutY 176033587646
          (.cutX 1640234375
           (.linLeaf (some 5) 34 2 4 5 0 1300061634626)
           (.linLeaf (some 5) 35 2 4 5 0 1302866395364))
          (.linLeaf (some 5) 35 2 4 5 0 1306171781095))
         (.linLeaf (some 5) 35 2 4 5 0 1313233430246))
        (.linLeaf (some 5) 36 2 4 6 0 1319880302818)))
      (.cutY 181999121094
       (.cutX 1999121094
        (.cutT 324531250000
         (.linLeaf (some 5) 35 2 4 5 0 1304541451074)
         (.cutY 179679467774
          (.linLeaf (some 6) 35 3 4 5 0 1301869623020)
          (.linLeaf (some 6) 36 3 4 6 0 1309284270540)))
        (.cutT 324531250000
         (.linLeaf (some 5) 35 3 4 5 0 1307337695806)
         (.cutY 179679467774
          (.linLeaf (some 6) 35 3 4 5 0 1304659448617)
          (.linLeaf (some 6) 36 3 4 6 0 1312074096137))))
       (.cutT 324531250000
        (.cutX 1999121094
         (.linLeaf (some 5) 36 2 4 6 0 1315861614018)
         (.linLeaf (some 5) 36 3 4 6 0 1318657858750))
        (.linLeaf (some 6) 36 3 4 6 0 1316226216528)))))
    (.cutY 173280468750
     (.cutT 320937500000
      (.cutT 317343750000
       (.linLeaf (some 4) 34 2 4 5 0 1294436613580)
       (.cutX 4292944336
        (.linLeaf (some 5) 34 2 4 5 0 1291425908280)
        (.linLeaf (some 5) 34 3 4 5 0 1294230669018)))
      (.cutT 324531250000
       (.linLeaf (some 5) 34 3 4 5 0 1292474279907)
       (.linLeaf (some 6) 35 3 4 5 0 1291802868058)))
     (.cutT 320937500000
      (.cutT 317343750000
       (.linLeaf (some 4) 35 2 4 5 0 1317228842992)
       (.cutY 184292944336
        (.cutX 4292944336
         (.linLeaf (some 5) 35 2 4 5 0 1312196079151)
         (.linLeaf (some 5) 35 3 4 5 0 1315000839889))
        (.cutT 319140625000
         (.constLeaf (some 5) 36 2 4 6 0)
         (.constLeaf (some 5) 36 3 4 6 0))))
      (.cutY 181999121094
       (.cutT 324531250000
        (.linLeaf (some 5) 35 3 4 5 0 1311226150800)
        (.cutY 179679467774
         (.linLeaf (some 6) 36 3 4 5 0 1308538977169)
         (.linLeaf (some 6) 36 3 4 6 0 1315953624689)))
       (.cutT 324531250000
        (.linLeaf (some 5) 36 3 4 6 0 1322546313744)
        (.linLeaf (some 6) 36 3 4 6 0 1321805867722))))))
    (by decide +kernel)

theorem chunk_46 : Box.Covered Ufn ⟨285000000000, 313750000000, 0, 25000000000, 268775000000, 338775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 285000000000
    (.cutX 23775000000
     (.cutX 11887500000
      (.cutT 299375000000
       (.cutT 292187500000
        (.linLeaf (some 3) 44 2 5 7 0 1499056173409)
        (.linLeaf (some 4) 45 2 5 7 0 1495221041556))
       (.cutT 306562500000
        (.linLeaf (some 4) 45 2 5 7 0 1491298928387)
        (.cutX 11019433594
         (.linLeaf (some 4) 46 2 5 7 0 1486457354468)
         (.linLeaf (some 4) 46 3 5 7 0 1496696056298))))
      (.cutT 299375000000
       (.linLeaf (some 4) 46 2 5 7 0 1515332164307)
       (.cutX 15374609375
        (.linLeaf (some 4) 47 2 5 7 0 1499820986541)
        (.linLeaf (some 4) 47 3 5 7 0 1510046877249))))
     (.cutT 299375000000
      (.linLeaf (some 4) 47 3 5 7 0 1526796132929)
      (.linLeaf (some 4) 48 3 5 7 0 1518326851386)))
    (.cutX 23775000000
     (.cutX 11887500000
      (.cutX 5943750000
       (.cutX 2971875000
        (.cutY 311887500000
         (.cutT 299375000000
          (.cutT 292187500000
           (.linLeaf (some 3) 46 2 6 7 0 1529226392541)
           (.linLeaf (some 4) 47 2 6 7 0 1525159409497))
          (.cutT 306562500000
           (.linLeaf (some 4) 47 2 6 7 0 1521000186720)
           (.linLeaf (some 4) 48 2 6 7 0 1516658782839)))
         (.cutT 299375000000
          (.cutT 292187500000
           (.linLeaf (some 3) 49 2 6 7 0 1576669427434)
           (.cutY 334626464844
            (.linLeaf (some 4) 49 2 6 7 0 1568605933898)
            (.linLeaf (some 4) 51 2 6 8 0 1592145156941)))
          (.cutY 330374609375
           (.cutT 306562500000
            (.linLeaf (some 4) 50 2 6 7 0 1560409723257)
            (.cutY 326019433594
             (.linLeaf (some 4) 50 2 6 7 0 1551988814371)
             (.linLeaf (some 4) 51 2 6 8 0 1567911758690)))
           (.cutT 306562500000
            (.linLeaf (some 4) 51 2 6 8 0 1583762517436)
            (.linLeaf (some 4) 52 2 6 8 0 1578898125976)))))
        (.cutY 311887500000
         (.cutT 299375000000
          (.cutT 292187500000
           (.linLeaf (some 3) 46 2 6 7 0 1534470270526)
           (.linLeaf (some 4) 47 2 6 7 0 1530362989486))
          (.cutT 306562500000
           (.linLeaf (some 4) 47 2 6 7 0 1526162554750)
           (.linLeaf (some 4) 48 2 6 7 0 1521778133755)))
         (.cutT 299375000000
          (.cutT 292187500000
           (.linLeaf (some 3) 49 2 6 7 0 1581913305419)
           (.cutY 334626464844
            (.linLeaf (some 4) 50 2 6 7 0 1573809513887)
            (.constLeaf (some 4) 51 2 6 8 0)))
          (.cutY 330374609375
           (.cutT 306562500000
            (.linLeaf (some 4) 50 2 6 7 0 1565572091287)
            (.cutY 326019433594
             (.linLeaf (some 4) 50 2 6 7 0 1557108165287)
             (.linLeaf (some 4) 51 2 6 8 0 1573031109606)))
           (.cutT 306562500000
            (.linLeaf (some 4) 51 2 6 8 0 1588924885466)
            (.linLeaf (some 4) 52 2 6 8 0 1584017476892))))))
       (.cutT 299375000000
        (.linLeaf (some 4) 49 2 6 7 0 1560942148142)
        (.cutY 330374609375
         (.cutT 306562500000
          (.linLeaf (some 4) 49 2 6 7 0 1549962849153)
          (.cutY 326019433594
           (.cutX 11019433594
            (.linLeaf (some 4) 49 2 6 7 0 1540881326795)
            (.linLeaf (some 4) 49 3 6 7 0 1546000677711))
           (.cutT 310156250000
            (.constLeaf (some 4) 52 2 6 8 0)
            (.constLeaf (some 4) 52 2 6 8 0))))
         (.cutX 8915625000
          (.cutT 306562500000
           (.linLeaf (some 4) 52 2 6 8 0 1594087253495)
           (.linLeaf (some 4) 52 2 6 8 0 1589136827807))
          (.linLeaf (some 4) 52 2 6 8 0 1593512618726)))))
      (.cutT 299375000000
       (.linLeaf (some 4) 50 2 6 7 0 1576531615482)
       (.cutY 330374609375
        (.cutX 15374609375
         (.linLeaf (some 4) 50 2 6 7 0 1552810334437)
         (.linLeaf (some 4) 51 3 6 7 0 1563036225144))
        (.cutX 15374609375
         (.linLeaf (some 4) 53 2 6 8 0 1599068780098)
         (.linLeaf (some 4) 53 3 6 8 0 1609294670806)))))
     (.cutT 299375000000
      (.linLeaf (some 4) 51 3 6 7 0 1587995584103)
      (.cutY 330374609375
       (.linLeaf (some 4) 51 3 6 7 0 1571316199280)
       (.constLeaf (some 4) 55 3 6 8 0)))))
    (by decide +kernel)

theorem chunk_54 : Box.Covered Ufn ⟨285000000000, 342500000000, 78775000000, 490000000000, 23775000000, 78775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 105000000000
    (.cutY 25000000000
     .empty
     (.cutY 60000000000
      .empty
      (.cutY 69387500000
       .empty
       (.cutY 74081250000
        .empty
        (.cutY 76428125000
         .empty
         (.cutX 91887500000
          (.cutX 85331250000
           (.cutX 82053125000
            (.cutY 77601562500
             .empty
             (.cutX 80414062500
              (.cutY 78188281250
               .empty
               (.cutX 79594531250
                (.cutY 78481640625
                 .empty
                 (.cutX 79184765625
                  (.cutY 78628320312
                   .empty
                   (.cutX 78979882812
                    (.cutY 78701660156
                     .empty
                     (.cutX 78877441406
                      (.cutY 78738330078
                       .empty
                       (.cutX 78826220703
                        (.cutY 78756665039
                         .empty
                         (.cutX 78800610351
                          (.cutY 78765832519
                           .empty
                           (.cutX 78787805175
                            (.cutY 78770416259
                             .empty
                             (.cutX 78781402587
                              (.cutY 78772708129
                               .empty
                               (.cutX 78778201293
                                (.cutY 78773854064
                                 .empty
                                 (.cutX 78776600646
                                  (.cutY 78774427032
                                   .empty
                                   (.cutX 78775800323
                                    (.cutY 78774713516
                                     .empty
                                     (.cutX 78775400161
                                      (.cutY 78774856758
                                       .empty
                                       (.cutX 78775200080
                                        (.cutY 78774928379
                                         .empty
                                         (.cutX 78775100040
                                          (.cutY 78774964189
                                           .empty
                                           (.cutX 78775050020
                                            (.cutY 78774982094
                                             .empty
                                             (.cutX 78775025010
                                              (.cutY 78774991047
                                               .empty
                                               (.cutX 78775012505
                                                (.cutY 78774995523
                                                 .empty
                                                 (.cutX 78775006252
                                                  (.cutY 78774997761
                                                   .empty
                                                   (.cutX 78775003126
                                                    (.cutY 78774998880
                                                     .empty
                                                     (.cutX 78775001563
                                                      (.cutY 78774999440
                                                       .empty
                                                       (.cutX 78775000781
                                                        (.cutT 313750000000
                                                         (.cutT 299375000000
                                                          (.constLeaf (some 4) 31 4 2 3 2)
                                                          (.constLeaf (some 4) 32 4 2 4 2))
                                                         (.cutT 328125000000
                                                          (.constLeaf (some 6) 33 4 2 4 2)
                                                          (.cutT 335312500000
                                                           (.constLeaf (some 6) 34 4 2 4 2)
                                                           (.constLeaf (some 6) 34 4 2 4 2))))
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
                .empty))
              .empty))
            .empty)
           .empty)
          .empty))))))
    .empty)
    (by decide +kernel)

theorem chunk_64 : Box.Covered Ufn ⟨285000000000, 342500000000, 78775000000, 138775000000, 138775000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 203775000000
    (.cutT 313750000000
     (.cutX 105000000000
      (.cutY 160000000000
       (.linLeaf (some 4) 41 4 3 5 2 1414053966706)
       (.linLeaf (some 4) 45 4 4 5 2 1469827477920))
      (.cutY 160000000000
       (.linLeaf (some 4) 44 4 3 5 3 1465537207826)
       (.linLeaf (some 4) 48 4 4 5 3 1521310719039)))
     (.cutX 121560937500
      (.cutY 186560937500
       (.cutX 105000000000
        (.cutY 160000000000
         (.cutT 328125000000
          (.linLeaf (some 5) 42 4 3 5 2 1408822591543)
          (.linLeaf (some 6) 43 4 3 5 2 1405458117381))
         (.cutX 91887500000
          (.linLeaf (some 6) 45 4 4 5 2 1432206203646)
          (.linLeaf (some 6) 47 4 4 5 2 1454120538668)))
        (.cutY 160000000000
         (.linLeaf (some 6) 46 4 3 5 3 1438985232926)
         (.linLeaf (some 6) 48 4 4 5 3 1478916483401)))
       (.cutX 105000000000
        (.linLeaf (some 6) 48 4 4 6 2 1479742971370)
        (.linLeaf (some 6) 51 4 4 6 3 1515496083614)))
      (.cutY 160000000000
       (.linLeaf (some 6) 47 5 3 5 3 1467208556677)
       (.cutY 186560937500
        (.linLeaf (some 6) 50 5 4 5 3 1507139807152)
        (.linLeaf (some 6) 52 5 4 6 3 1543719407365)))))
    (.cutY 268775000000
     (.cutT 313750000000
      (.cutX 105000000000
       (.cutY 220000000000
        (.linLeaf (some 4) 48 4 4 6 2 1521310719039)
        (.linLeaf (some 4) 52 4 5 6 2 1577084230253))
       (.cutY 220000000000
        (.linLeaf (some 4) 51 4 4 6 3 1572793960159)
        (.linLeaf (some 4) 55 4 5 6 3 1628567471373)))
      (.cutX 121560937500
       (.cutY 251560937500
        (.cutX 105000000000
         (.cutY 220000000000
          (.linLeaf (some 6) 50 4 4 6 2 1507685576458)
          (.linLeaf (some 6) 53 4 5 6 2 1547616826934))
         (.cutY 220000000000
          (.linLeaf (some 6) 52 4 4 6 3 1543438688703)
          (.linLeaf (some 6) 55 4 5 6 3 1583369939178)))
        (.cutX 105000000000
         (.linLeaf (some 6) 55 4 5 7 2 1588374565378)
         (.linLeaf (some 6) 58 4 5 7 3 1624127677622)))
       (.cutY 220000000000
        (.linLeaf (some 6) 54 5 4 6 3 1571662012454)
        (.cutY 251560937500
         (.linLeaf (some 6) 57 5 5 6 3 1611593262929)
         (.constLeaf (some 6) 61 5 5 7 3)))))
     (.cutY 338775000000
      (.cutT 313750000000
       (.cutX 105000000000
        (.cutY 285000000000
         (.linLeaf (some 4) 55 4 5 7 2 1632857741466)
         (.linLeaf (some 4) 59 4 6 7 2 1692921522772))
        (.cutY 285000000000
         (.linLeaf (some 4) 58 4 5 7 3 1684340982586)
         (.linLeaf (some 4) 62 4 6 7 3 1744404763892)))
       (.cutX 121560937500
        (.cutY 321560937500
         (.cutX 105000000000
          (.cutY 285000000000
           (.linLeaf (some 6) 57 4 5 7 2 1616317170466)
           (.linLeaf (some 6) 60 4 6 7 2 1660426559173))
          (.cutY 285000000000
           (.constLeaf (some 6) 61 4 5 7 3)
           (.linLeaf (some 6) 62 4 6 7 3 1696179671417)))
         (.cutX 105000000000
          (.linLeaf (some 6) 63 4 6 8 2 1705362435848)
          (.constLeaf (some 6) 67 4 6 8 3)))
        (.cutY 285000000000
         (.constLeaf (some 6) 63 5 5 7 3)
         (.cutY 321560937500
          (.linLeaf (some 6) 64 5 6 7 3 1724402995168)
          (.constLeaf (some 6) 69 5 6 8 3)))))
      (.cutT 313750000000
       (.cutX 105000000000
        (.cutY 350000000000
         (.linLeaf (some 4) 62 4 6 8 2 1748695033986)
         (.linLeaf (some 4) 66 4 7 8 2 1808758815292))
        (.cutY 350000000000
         (.constLeaf (some 4) 68 4 6 8 3)
         (.linLeaf (some 4) 70 4 7 8 3 1860242056412)))
       (.cutX 121560937500
        (.cutX 105000000000
         (.cutY 350000000000
          (.linLeaf (some 6) 65 4 6 8 2 1729126902706)
          (.linLeaf (some 6) 67 4 7 8 2 1773236291412))
         (.cutY 350000000000
          (.constLeaf (some 6) 68 4 6 8 3)
          (.linLeaf (some 6) 70 4 7 8 3 1808989403656)))
        (.cutT 328125000000
         (.constLeaf (some 5) 74 5 6 8 3)
         (.constLeaf (some 6) 74 5 6 8 3)))))))
    (by decide +kernel)

theorem chunk_75 : Box.Covered Ufn ⟨356875000000, 371250000000, 0, 12500000000, 132500000000, 160000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 157640234375
    (.cutX 6250000000
     (.cutY 145070117187
      (.cutT 364062500000
       (.cutT 360468750000
        (.cutT 358671875000
         (.cutT 357773437500
          (.linLeaf (some 7) 34 3 3 5 0 1237281898065)
          (.linLeaf (some 7) 34 3 3 5 0 1237231185587))
         (.cutT 359570312500
          (.linLeaf (some 7) 34 3 3 5 0 1237177843592)
          (.linLeaf (some 7) 34 3 3 5 0 1237121913241)))
        (.cutT 362265625000
         (.linLeaf (some 7) 34 3 3 5 0 1236892216109)
         (.linLeaf (some 7) 34 3 3 5 0 1236764073474)))
       (.cutT 367656250000
        (.cutT 365859375000
         (.linLeaf (some 7) 34 3 3 5 0 1236626345461)
         (.linLeaf (some 7) 34 3 3 5 0 1236479330828))
        (.linLeaf (some 7) 35 3 3 5 0 1235949575346)))
      (.cutT 364062500000
       (.cutX 3125000000
        (.cutY 151355175781
         (.cutT 360468750000
          (.cutT 358671875000
           (.linLeaf (some 7) 34 3 3 5 0 1250260334065)
           (.linLeaf (some 7) 35 3 3 5 0 1250146307663))
          (.linLeaf (some 7) 35 3 3 5 0 1249655924967))
         (.cutT 360468750000
          (.linLeaf (some 7) 35 3 3 5 0 1260397963154)
          (.cutY 155062280274
           (.linLeaf (some 7) 35 3 3 5 0 1257983750966)
           (.linLeaf (some 7) 36 3 3 6 0 1263221943528))))
        (.cutT 360468750000
         (.linLeaf (some 7) 35 3 3 5 0 1260368714229)
         (.cutY 155062280274
          (.linLeaf (some 7) 35 3 3 5 0 1257954531880)
          (.linLeaf (some 7) 36 3 3 6 0 1268430917005))))
       (.cutY 152458496094
        (.cutT 367656250000
         (.linLeaf (some 7) 35 3 3 5 0 1252880202243)
         (.cutY 149828881836
          (.linLeaf (some 7) 36 3 3 5 0 1250355679998)
          (.linLeaf (some 7) 36 3 3 6 0 1256497897411)))
        (.cutT 367656250000
         (.linLeaf (some 7) 36 3 3 6 0 1263344183701)
         (.linLeaf (some 7) 36 3 3 6 0 1262991747574)))))
     (.cutY 145070117187
      (.cutT 364062500000
       (.cutT 360468750000
        (.cutT 358671875000
         (.linLeaf (some 7) 34 3 3 5 0 1247561672473)
         (.linLeaf (some 7) 34 3 3 5 0 1247448875666))
        (.linLeaf (some 7) 35 3 3 5 0 1246963780971))
       (.cutT 367656250000
        (.linLeaf (some 7) 35 3 3 5 0 1246671384643)
        (.linLeaf (some 7) 35 3 3 5 0 1246341261887)))
      (.cutT 364062500000
       (.cutT 360468750000
        (.linLeaf (some 7) 36 3 3 5 0 1268190153728)
        (.cutY 155062280274
         (.linLeaf (some 7) 36 3 3 5 0 1265767992095)
         (.linLeaf (some 7) 37 3 3 6 0 1276244377220)))
       (.cutY 152458496094
        (.cutY 148764306640
         (.cutT 367656250000
          (.linLeaf (some 7) 36 3 3 5 0 1260210590409)
          (.linLeaf (some 7) 36 3 3 5 0 1259862348000))
         (.linLeaf (some 7) 37 3 3 5 0 1265532560241))
        (.linLeaf (some 7) 37 3 3 6 0 1272898335693)))))
    (.cutT 364062500000
     (.cutT 360468750000
      (.linLeaf (some 7) 36 3 3 6 0 1275431666078)
      (.linLeaf (some 7) 37 3 3 6 0 1275150675918))
     (.cutT 367656250000
      (.linLeaf (some 7) 37 3 3 6 0 1274824907309)
      (.linLeaf (some 7) 37 3 3 6 0 1274457106415))))
    (by decide +kernel)

theorem chunk_83 : Box.Covered Ufn ⟨342500000000, 371250000000, 42693750000, 102693750000, 60000000000, 105000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 60000000000
    (.cutY 102693750000
     (.cutY 81346875000
      (.cutT 356875000000
       (.cutT 349687500000
        (.cutT 346093750000
         (.linLeaf (some 6) 30 4 2 4 1 1206236220200)
         (.linLeaf (some 6) 31 4 2 4 1 1205564936750))
        (.cutT 353281250000
         (.linLeaf (some 6) 31 4 2 4 1 1204878049812)
         (.linLeaf (some 7) 31 4 2 4 1 1204347454162)))
       (.cutT 364062500000
        (.cutT 360468750000
         (.linLeaf (some 7) 32 4 2 4 1 1203962528515)
         (.linLeaf (some 7) 32 4 2 4 1 1203552762618))
        (.cutT 367656250000
         (.linLeaf (some 7) 32 4 2 4 1 1203151373756)
         (.linLeaf (some 7) 32 4 2 4 1 1202879494262))))
      (.cutT 356875000000
       (.cutT 349687500000
        (.linLeaf (some 6) 33 4 2 4 1 1240426599385)
        (.cutY 97718652344
         (.linLeaf (some 6) 33 4 2 4 1 1235009195748)
         (.linLeaf (some 6) 34 4 2 5 1 1252814153131)))
       (.cutY 92640234375
        (.cutT 364062500000
         (.linLeaf (some 7) 34 4 2 4 1 1230169572666)
         (.cutY 87458496094
          (.linLeaf (some 7) 34 4 2 4 1 1225306201375)
          (.linLeaf (some 7) 35 4 2 5 1 1234678106120)))
        (.cutT 364062500000
         (.linLeaf (some 7) 35 4 2 5 1 1247927942752)
         (.linLeaf (some 7) 35 4 2 5 1 1247321230602)))))
     (.cutT 356875000000
      (.cutT 349687500000
       (.linLeaf (some 6) 34 4 2 5 1 1260259730340)
       (.linLeaf (some 6) 35 4 2 5 1 1258887364536))
      (.cutT 364062500000
       (.linLeaf (some 7) 35 4 2 5 1 1258209976641)
       (.linLeaf (some 7) 36 4 2 5 1 1257578103006))))
    (.cutY 102693750000
     (.cutX 81346875000
      (.cutY 81346875000
       (.cutT 356875000000
        (.cutT 349687500000
         (.cutT 346093750000
          (.linLeaf (some 6) 33 4 2 4 2 1237939260000)
          (.linLeaf (some 6) 33 4 2 4 2 1237347247666))
         (.cutT 353281250000
          (.linLeaf (some 6) 33 4 2 4 2 1236728105624)
          (.linLeaf (some 6) 33 4 2 4 2 1236083825008)))
        (.cutT 364062500000
         (.linLeaf (some 7) 34 4 2 4 2 1235171669555)
         (.linLeaf (some 7) 35 4 2 4 2 1234596173676)))
       (.cutY 92020312500
        (.cutT 356875000000
         (.cutT 349687500000
          (.linLeaf (some 6) 35 4 2 4 2 1263887550370)
          (.linLeaf (some 6) 35 4 2 4 2 1262496054845))
         (.cutX 70673437500
          (.cutT 364062500000
           (.linLeaf (some 7) 35 4 2 4 2 1252930039641)
           (.cutY 87458496094
            (.linLeaf (some 7) 35 4 2 4 2 1248525418737)
            (.linLeaf (some 7) 36 4 2 5 2 1257382875251)))
          (.linLeaf (some 7) 37 4 2 4 2 1269063078728)))
        (.cutT 356875000000
         (.cutX 70673437500
          (.cutY 97357031250
           (.cutT 349687500000
            (.linLeaf (some 6) 35 4 2 4 2 1268362385802)
            (.linLeaf (some 6) 35 4 2 4 2 1266947294190))
           (.linLeaf (some 6) 36 4 2 4 2 1275156952404))
          (.linLeaf (some 6) 37 4 2 4 2 1288477131428))
         (.cutY 92640234375
          (.linLeaf (some 7) 37 4 2 4 2 1269575692421)
          (.linLeaf (some 7) 37 4 2 5 2 1278401562973)))))
      (.cutY 81346875000
       (.cutY 70673437500
        .empty
        (.cutY 76010156250
         .empty
         (.cutY 78678515625
          .empty
          (.cutT 356875000000
           (.linLeaf (some 6) 37 4 2 4 2 1286257101590)
           (.cutX 92640234375
            (.linLeaf (some 7) 37 4 2 4 2 1276195095336)
            .empty)))))
       (.cutT 356875000000
        (.linLeaf (some 6) 38 4 2 4 2 1306237370127)
        (.cutX 92640234375
         (.cutY 92640234375
          (.linLeaf (some 7) 38 4 2 4 2 1287740047220)
          (.linLeaf (some 7) 39 4 2 5 2 1305391788325))
         (.cutY 92640234375
          (.linLeaf (some 7) 39 5 2 4 2 1305391788325)
          (.linLeaf (some 7) 40 5 2 5 2 1323043529430))))))
     (.cutT 356875000000
      (.linLeaf (some 6) 38 4 2 5 2 1308156131093)
      (.cutX 92640234375
       (.linLeaf (some 7) 39 4 2 5 2 1297960343301)
       (.constLeaf (some 7) 42 5 2 5 2)))))
    (by decide +kernel)

theorem chunk_95 : Box.Covered Ufn ⟨385625000000, 392812500000, 0, 25000000000, 0, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 11293359375
    (.cutX 11293359375
     (.constLeaf (some 10) 23 3 0 3 0)
     (.constLeaf (some 9) 25 4 0 3 0))
    (.cutY 25000000000
     (.cutX 11293359375
      (.constLeaf (some 9) 25 3 0 4 0)
      (.constLeaf (some 9) 26 4 0 4 0))
     (.cutY 60000000000
      (.cutX 11293359375
       (.linLeaf (some 9) 26 3 1 4 0 1083361213702)
       (.linLeaf (some 9) 28 4 1 4 0 1103777074836))
      (.cutY 71293359375
       (.cutX 11293359375
        (.linLeaf (some 9) 29 3 2 4 0 1122249292700)
        (.linLeaf (some 9) 30 4 2 4 0 1141988671090))
       (.cutY 136293359375
        (.cutY 105000000000
         (.cutX 11293359375
          (.linLeaf (some 9) 31 3 2 5 0 1156165645144)
          (.cutT 389218750000
           (.linLeaf (some 8) 32 4 2 5 0 1175835547683)
           (.linLeaf (some 8) 32 4 2 5 0 1175518815017)))
         (.cutX 11293359375
          (.cutX 5646679687
           (.cutY 120646679687
            (.linLeaf (some 8) 34 3 3 5 0 1191245545460)
            (.cutY 128470019531
             (.cutT 389218750000
              (.linLeaf (some 8) 34 3 3 5 0 1210424386219)
              (.linLeaf (some 8) 35 3 3 5 0 1210266292484))
             (.linLeaf (some 8) 36 3 3 5 0 1222723394839)))
           (.linLeaf (some 8) 35 3 3 5 0 1212694081943))
          (.linLeaf (some 8) 36 4 3 5 0 1228634454961)))
        (.cutY 201293359375
         (.cutY 160000000000
          (.cutX 11293359375
           (.linLeaf (some 8) 38 3 3 6 0 1253343971611)
           (.linLeaf (some 8) 39 4 3 6 0 1273935235487))
          (.cutX 11293359375
           (.linLeaf (some 8) 41 3 4 6 0 1306881257687)
           (.linLeaf (some 8) 43 4 4 6 0 1327472521562)))
         (.cutY 271293359375
          (.cutY 220000000000
           (.cutX 11293359375
            (.linLeaf (some 8) 45 3 4 7 0 1356300290988)
            (.linLeaf (some 8) 46 4 4 7 0 1376891554863))
           (.cutX 11293359375
            (.linLeaf (some 8) 48 3 5 7 0 1413955829838)
            (.linLeaf (some 8) 50 4 5 7 0 1434547093714)))
          (.cutY 285000000000
           (.cutX 11293359375
            (.linLeaf (some 8) 52 3 5 8 0 1467493115914)
            (.linLeaf (some 8) 53 4 5 8 0 1488084379789))
           (.cutX 11293359375
            (.linLeaf (some 8) 56 3 6 8 0 1525148654765)
            (.linLeaf (some 8) 57 4 6 8 0 1545739918640))))))))))
    (by decide +kernel)

theorem chunk_100 : Box.Covered Ufn ⟨392812500000, 400000000000, 25000000000, 490000000000, 0, 5698339844⟩ :=
  CoverTree.sound utab_mono tan_ok _
    .empty
    (by decide +kernel)

theorem chunk_101 : Box.Covered Ufn ⟨392812500000, 400000000000, 25000000000, 490000000000, 5698339844, 65698339844⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 65698339844
    (.cutY 25000000000
     (.cutX 60000000000
      (.linLeaf (some 9) 28 4 0 4 1 1098766019114)
      .empty)
     (.cutX 60000000000
      (.cutY 60000000000
       (.cutT 396406250000
        (.linLeaf (some 9) 30 4 1 4 1 1141196589353)
        (.linLeaf (some 9) 31 4 1 4 1 1141121658279))
       (.linLeaf (some 9) 33 4 2 4 1 1173833528981))
      (.cutY 60000000000
       (.linLeaf (some 9) 33 4 1 4 2 1173833528981)
       (.constLeaf (some 9) 36 4 2 4 2))))
    (.cutX 105000000000
     (.cutY 25000000000
      .empty
      (.cutY 60000000000
       .empty
       (.linLeaf (some 9) 38 5 2 4 2 1243845682147)))
     .empty))
    (by decide +kernel)

end Cert
end Low
end Lieb
