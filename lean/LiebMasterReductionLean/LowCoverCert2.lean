module

public import LiebMasterReductionLean.LowTimeCert

@[expose] public section
noncomputable section
namespace Lieb
namespace Low
namespace Cert

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem chunk_2 : Box.Covered Ufn ⟨0, 170000000000, 0, 25000000000, 25000000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 60000000000
    (.cutY 42500000000
     (.cutX 12500000000
      (.cutT 85000000000
       (.cutT 42500000000
        (.linLeaf none 9 0 1 1 0 1082360000000)
        (.linLeaf none 9 0 1 1 0 1082360000000))
       (.cutT 127500000000
        (.linLeaf none 10 0 1 1 0 1082360000000)
        (.cutX 8743750000
         (.linLeaf none 11 0 1 1 0 1078492940625)
         (.linLeaf none 12 1 1 1 0 1091361690625))))
      (.cutT 85000000000
       (.linLeaf none 11 0 1 1 0 1108097500000)
       (.cutT 127500000000
        (.cutX 17775000000
         (.linLeaf none 11 0 1 1 0 1100659362500)
         (.linLeaf none 12 1 1 1 0 1113528112500))
        (.linLeaf none 13 1 1 1 0 1108097500000))))
     (.cutT 85000000000
      (.linLeaf none 12 0 1 1 0 1131261250000)
      (.cutX 17775000000
       (.cutY 52775000000
        (.cutT 127500000000
         (.linLeaf none 12 0 1 1 0 1116384975000)
         (.cutX 8743750000
          (.cutY 43743750000
           (.constLeaf none 13 0 1 1 0)
           (.linLeaf none 13 0 1 2 0 1108367743750))
          (.cutT 148750000000
           (.constLeaf none 14 1 1 1 0)
           (.constLeaf none 15 1 1 2 0))))
        (.cutX 8887500000
         (.cutT 127500000000
          (.linLeaf none 12 0 1 2 0 1125251543750)
          (.cutT 148750000000
           (.constLeaf none 14 0 1 2 0)
           (.constLeaf none 15 0 1 2 0)))
         (.linLeaf none 15 0 1 2 0 1143550906250)))
       (.cutY 52775000000
        (.linLeaf none 15 1 1 1 0 1142122475000)
        (.linLeaf none 16 1 1 2 0 1160138725000)))))
    (.cutY 105000000000
     (.cutT 85000000000
      (.linLeaf none 15 0 2 2 0 1195605000000)
      (.cutY 97775000000
       (.cutX 17775000000
        (.cutX 8887500000
         (.cutY 78887500000
          (.cutT 127500000000
           (.linLeaf none 14 0 2 2 0 1152134362500)
           (.cutX 8743750000
            (.linLeaf none 15 0 2 2 0 1151986371875)
            (.linLeaf none 16 1 2 2 0 1161136053125)))
          (.linLeaf none 17 0 2 2 0 1191023725000))
         (.linLeaf none 17 0 2 2 0 1189878406250))
        (.linLeaf none 18 1 2 2 0 1206466225000))
       (.cutX 17775000000
        (.linLeaf none 19 0 2 3 0 1227056225000)
        (.linLeaf none 21 1 2 3 0 1252793725000))))
     (.cutY 160000000000
      (.cutT 85000000000
       (.linLeaf none 21 0 3 3 0 1298555000000)
       (.cutY 152775000000
        (.cutX 17775000000
         (.linLeaf none 22 0 3 3 0 1283678725000)
         (.linLeaf none 24 1 3 3 0 1309416225000))
        (.cutX 17775000000
         (.linLeaf none 25 0 3 4 0 1340301225000)
         (.constLeaf none 27 1 3 4 0))))
      (.cutY 220000000000
       (.cutX 12500000000
        (.cutT 85000000000
         (.linLeaf none 26 0 4 4 0 1404078750000)
         (.cutY 212775000000
          (.linLeaf none 28 0 4 4 0 1396640612500)
          (.linLeaf none 32 0 4 5 0 1458410612500)))
        (.linLeaf none 30 0 4 4 0 1429816250000))
       (.cutY 285000000000
        (.linLeaf none 36 0 5 5 0 1545635000000)
        (.cutY 350000000000
         (.linLeaf none 43 0 6 6 0 1679470000000)
         (.cutY 420000000000
          (.linLeaf none 51 0 7 7 0 1818452500000)
          (.linLeaf none 58 0 8 8 0 1962582500000))))))))
    (by decide +kernel)

theorem chunk_8 : Box.Covered Ufn ⟨170000000000, 285000000000, 0, 31100000000, 131100000000, 191100000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 227500000000
    (.cutY 160000000000
     (.cutX 25000000000
      (.cutT 198750000000
       (.linLeaf (some 1) 26 1 3 4 0 1319167710716)
       (.cutX 20498437500
        (.linLeaf (some 1) 27 1 3 4 0 1302468500002)
        (.linLeaf (some 1) 28 2 3 4 0 1326717145255)))
      (.linLeaf (some 1) 29 1 3 4 1 1336941420672))
     (.cutX 25000000000
      (.cutX 12500000000
       (.cutT 198750000000
        (.linLeaf (some 1) 28 1 4 4 0 1367014375627)
        (.cutY 180498437500
         (.linLeaf (some 1) 29 1 4 4 0 1342600583357)
         (.linLeaf (some 1) 31 1 4 5 0 1372733859202)))
       (.linLeaf (some 1) 31 1 4 4 0 1376997355202))
      (.linLeaf (some 1) 32 1 4 4 1 1395011109457)))
    (.cutT 256250000000
     (.cutY 168243750000
      (.cutX 25000000000
       (.cutY 160000000000
        (.cutX 8243750000
         (.cutY 145550000000
          (.cutY 138325000000
           (.cutX 4121875000
            (.cutT 241875000000
             (.constLeaf (some 2) 26 1 3 4 0)
             (.constLeaf (some 2) 27 1 3 4 0))
            (.linLeaf (some 2) 27 1 3 4 0 1263045933645))
           (.linLeaf (some 2) 27 1 3 4 0 1272567505402))
          (.linLeaf (some 2) 28 1 3 4 0 1292535025262))
         (.linLeaf (some 2) 29 2 3 4 0 1302062501779))
        (.cutX 8243750000
         (.linLeaf (some 2) 30 1 4 4 0 1313534236464)
         (.linLeaf (some 2) 31 2 4 4 0 1336485842922)))
       (.cutY 160000000000
        (.linLeaf (some 2) 30 2 3 4 1 1323228665600)
        (.linLeaf (some 2) 32 2 4 4 1 1357647958004)))
      (.cutX 8243750000
       (.linLeaf (some 2) 31 1 4 5 0 1342055565527)
       (.cutX 25000000000
        (.linLeaf (some 2) 33 2 4 5 0 1365319112677)
        (.linLeaf (some 2) 34 2 4 5 1 1386587810660))))
     (.cutY 160000000000
      (.cutX 25000000000
       (.cutY 154335937500
        (.cutT 270625000000
         (.linLeaf (some 2) 29 2 3 4 0 1282552766486)
         (.cutY 146762109375
          (.cutX 12500000000
           (.cutT 277812500000
            (.linLeaf (some 3) 28 2 3 4 0 1262202821154)
            (.cutY 142820214844
             (.linLeaf (some 3) 29 2 3 4 0 1256042688469)
             (.linLeaf (some 3) 29 2 3 5 0 1269911786293)))
           (.linLeaf (some 3) 30 2 3 4 0 1281254690676))
          (.cutT 277812500000
           (.linLeaf (some 3) 30 2 3 5 0 1293702328655)
           (.linLeaf (some 3) 31 2 3 5 0 1290717707641))))
        (.cutT 270625000000
         (.linLeaf (some 2) 31 2 3 5 0 1308761278866)
         (.cutT 277812500000
          (.linLeaf (some 3) 31 2 3 5 0 1305585103514)
          (.linLeaf (some 3) 31 2 3 5 0 1302519339861))))
       (.cutY 154335937500
        (.cutT 270625000000
         (.linLeaf (some 2) 31 2 3 4 1 1310755641803)
         (.cutY 146762109375
          (.linLeaf (some 3) 31 2 3 4 1 1297617389378)
          (.linLeaf (some 3) 32 2 3 5 1 1318226644917)))
        (.cutT 270625000000
         (.constLeaf (some 2) 33 2 3 5 1)
         (.linLeaf (some 3) 33 2 3 5 1 1330020241093))))
      (.cutX 25000000000
       (.cutT 270625000000
        (.linLeaf (some 2) 33 2 4 5 0 1342187095355)
        (.cutT 277812500000
         (.linLeaf (some 3) 33 2 4 5 0 1338692560176)
         (.linLeaf (some 3) 33 2 4 5 0 1335294648012)))
       (.cutT 270625000000
        (.linLeaf (some 2) 34 2 4 5 1 1370482811031)
        (.linLeaf (some 3) 35 2 4 5 1 1362773231669))))))
    (by decide +kernel)

theorem chunk_15 : Box.Covered Ufn ⟨170000000000, 285000000000, 31100000000, 76100000000, 160000000000, 220000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutT 227500000000
    (.cutY 191100000000
     (.cutX 60000000000
      (.linLeaf (some 1) 34 2 4 4 1 1428961239541)
      (.linLeaf (some 1) 36 2 4 4 2 1472614011543))
     (.cutX 60000000000
      (.linLeaf (some 1) 37 2 4 5 1 1487164935544)
      (.linLeaf (some 1) 40 2 4 5 2 1530817707546)))
    (.cutT 256250000000
     (.cutX 60000000000
      (.cutY 168243750000
       (.cutX 53243750000
        (.linLeaf (some 2) 34 2 4 4 1 1383929950398)
        (.constLeaf (some 2) 36 3 4 4 1))
       (.cutX 53243750000
        (.linLeaf (some 2) 37 2 4 5 1 1439762463559)
        (.linLeaf (some 2) 39 3 4 5 1 1466655124065)))
      (.cutY 168243750000
       (.constLeaf (some 2) 38 3 4 4 2)
       (.linLeaf (some 2) 40 3 4 5 2 1487923822047)))
     (.cutY 219335937500
      (.cutX 60000000000
       (.cutX 39335937500
        (.cutY 189667968750
         (.cutY 174833984375
          (.cutX 35217968750
           (.cutX 33158984375
            (.cutX 32129492187
             (.cutT 270625000000
              (.constLeaf (some 2) 35 2 4 5 1)
              (.cutT 277812500000
               (.constLeaf (some 3) 35 2 4 5 1)
               (.constLeaf (some 3) 36 3 4 5 1)))
             (.linLeaf (some 3) 35 2 4 5 1 1355979261825))
            (.linLeaf (some 3) 35 2 4 5 1 1358727004616))
           (.linLeaf (some 3) 35 2 4 5 1 1364222490193))
          (.linLeaf (some 3) 37 2 4 5 1 1386953706328))
         (.linLeaf (some 3) 39 2 4 5 1 1426546016108))
        (.linLeaf (some 3) 39 3 4 5 1 1425862772913))
       (.linLeaf (some 3) 41 3 4 5 2 1458570868829))
      (.cutX 60000000000
       (.cutX 39335937500
        (.linLeaf (some 3) 41 2 4 6 1 1453531689616)
        (.linLeaf (some 3) 42 3 4 6 1 1479243319607))
       (.constLeaf (some 3) 45 3 4 6 2)))))
    (by decide +kernel)

theorem chunk_20 : Box.Covered Ufn ⟨170000000000, 285000000000, 76100000000, 131100000000, 160000000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 220000000000
    (.cutT 227500000000
     (.cutY 191100000000
      (.cutX 105000000000
       (.linLeaf (some 1) 39 3 4 4 2 1516266783545)
       (.linLeaf (some 1) 42 3 4 4 3 1569620171548))
      (.cutX 105000000000
       (.linLeaf (some 1) 42 3 4 5 2 1574470479548)
       (.linLeaf (some 1) 45 3 4 5 3 1627823867551)))
     (.cutX 108243750000
      (.cutT 256250000000
       (.cutY 168243750000
        (.cutT 241875000000
         (.constLeaf (some 2) 41 3 4 4 2)
         (.constLeaf (some 2) 41 3 4 4 2))
        (.cutX 105000000000
         (.linLeaf (some 2) 42 3 4 5 2 1529798206918)
         (.linLeaf (some 2) 44 3 4 5 3 1559709312667)))
       (.cutY 219335937500
        (.cutX 94335937500
         (.linLeaf (some 3) 43 3 4 5 2 1489118720746)
         (.cutX 105000000000
          (.linLeaf (some 3) 45 4 4 5 2 1514830350737)
          (.linLeaf (some 3) 45 4 4 5 3 1527203794647)))
        (.cutT 270625000000
         (.constLeaf (some 2) 48 3 4 6 2)
         (.constLeaf (some 3) 49 3 4 6 2))))
      (.cutY 168243750000
       (.linLeaf (some 3) 44 4 4 4 3 1503566598969)
       (.linLeaf (some 3) 47 4 4 5 3 1556798912821))))
    (.cutY 285000000000
     (.cutT 227500000000
      (.cutY 256100000000
       (.cutX 105000000000
        (.linLeaf (some 1) 46 3 5 5 2 1637524483551)
        (.linLeaf (some 1) 49 3 5 5 3 1690877871554))
       (.cutX 105000000000
        (.linLeaf (some 1) 49 3 5 6 2 1700578487554)
        (.constLeaf (some 1) 55 3 5 6 3)))
      (.cutX 108243750000
       (.cutT 256250000000
        (.cutY 233243750000
         (.constLeaf (some 2) 49 3 5 5 2)
         (.cutX 105000000000
          (.linLeaf (some 2) 49 3 5 6 2 1650768652101)
          (.constLeaf (some 2) 54 3 5 6 3)))
        (.cutY 284335937500
         (.cutX 94335937500
          (.linLeaf (some 3) 50 3 5 6 2 1600328193026)
          (.cutX 105000000000
           (.linLeaf (some 3) 51 4 5 6 2 1626039823017)
           (.linLeaf (some 3) 52 4 5 6 3 1638413266927)))
         (.constLeaf (some 3) 56 3 5 7 2)))
       (.cutY 233243750000
        (.linLeaf (some 3) 51 4 5 5 3 1614467252827)
        (.linLeaf (some 3) 54 4 5 6 3 1672135592833))))
     (.cutY 350000000000
      (.cutT 227500000000
       (.cutX 105000000000
        (.cutY 321100000000
         (.linLeaf (some 1) 53 3 6 6 2 1763632491557)
         (.linLeaf (some 1) 56 3 6 7 2 1826686495560))
        (.cutY 321100000000
         (.constLeaf (some 1) 59 3 6 6 3)
         (.constLeaf (some 1) 62 3 6 7 3)))
       (.cutX 108243750000
        (.cutT 256250000000
         (.cutY 298243750000
          (.constLeaf (some 2) 56 3 6 6 2)
          (.cutX 105000000000
           (.linLeaf (some 2) 57 3 6 7 2 1771739097283)
           (.constLeaf (some 2) 61 3 6 7 3)))
         (.cutX 94335937500
          (.linLeaf (some 3) 57 3 6 7 2 1716576844519)
          (.cutX 105000000000
           (.linLeaf (some 3) 58 4 6 7 2 1742288474510)
           (.linLeaf (some 3) 59 4 6 7 3 1754661918420))))
        (.cutY 298243750000
         (.linLeaf (some 3) 58 4 6 6 3 1729803932838)
         (.linLeaf (some 3) 61 4 6 7 3 1787472272844))))
      (.cutT 227500000000
       (.cutY 420000000000
        (.cutX 105000000000
         (.cutY 391100000000
          (.linLeaf (some 1) 60 3 7 7 2 1894590807564)
          (.linLeaf (some 1) 64 3 7 8 2 1962495119567))
         (.cutY 391100000000
          (.constLeaf (some 1) 67 3 7 7 3)
          (.constLeaf (some 1) 70 3 7 8 3)))
        (.cutX 105000000000
         (.linLeaf (some 1) 68 3 8 8 2 2030399431570)
         (.constLeaf (some 1) 74 3 8 8 3)))
       (.cutY 420000000000
        (.cutX 108243750000
         (.cutT 256250000000
          (.cutY 368243750000
           (.constLeaf (some 2) 63 3 7 7 2)
           (.cutX 105000000000
            (.linLeaf (some 2) 64 3 7 8 2 1902014961326)
            (.constLeaf (some 2) 69 3 7 8 3)))
          (.cutY 354335937500
           (.constLeaf (some 3) 63 3 7 7 2)
           (.cutX 94335937500
            (.linLeaf (some 3) 65 3 7 8 2 1840540653152)
            (.cutX 105000000000
             (.linLeaf (some 3) 66 4 7 8 2 1866252283143)
             (.linLeaf (some 3) 67 4 7 8 3 1878625727053)))))
         (.cutY 368243750000
          (.linLeaf (some 3) 65 4 7 7 3 1849576639004)
          (.linLeaf (some 3) 69 4 7 8 3 1911681005164)))
        (.cutX 105000000000
         (.linLeaf (some 3) 70 3 8 8 2 1922111211660)
         (.constLeaf (some 3) 75 3 8 8 3)))))))
    (by decide +kernel)

theorem chunk_30 : Box.Covered Ufn ⟨313750000000, 342500000000, 0, 25000000000, 78775000000, 121560937500⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 105000000000
    (.cutX 6560937500
     (.cutT 328125000000
      (.cutY 91887500000
       (.cutT 320937500000
        (.linLeaf (some 6) 25 2 2 4 0 1156208659588)
        (.cutX 1999121094
         (.linLeaf (some 6) 25 2 2 4 0 1151606010309)
         (.linLeaf (some 6) 26 3 2 4 0 1157005467937)))
       (.cutT 320937500000
        (.linLeaf (some 6) 26 2 2 4 0 1178078160571)
        (.cutX 1999121094
         (.linLeaf (some 6) 27 2 2 4 0 1173480184356)
         (.linLeaf (some 6) 27 3 2 4 0 1178788733242))))
      (.cutT 335312500000
       (.cutT 331718750000
        (.linLeaf (some 6) 26 3 2 4 0 1165238638010)
        (.linLeaf (some 6) 27 3 2 4 0 1164710991313))
       (.cutT 338906250000
        (.linLeaf (some 6) 27 3 2 4 0 1164168364470)
        (.linLeaf (some 7) 27 3 2 4 0 1163824767976))))
     (.cutT 328125000000
      (.cutT 320937500000
       (.cutT 317343750000
        (.linLeaf (some 6) 27 3 2 4 0 1187221025287)
        (.linLeaf (some 6) 27 3 2 4 0 1186760939018))
       (.cutT 324531250000
        (.linLeaf (some 6) 27 3 2 4 0 1186275101930)
        (.cutT 326328125000
         (.linLeaf (some 6) 27 3 2 4 0 1186086915525)
         (.linLeaf (some 6) 28 3 2 4 0 1185828643195))))
      (.cutT 335312500000
       (.cutT 331718750000
        (.cutT 329921875000
         (.linLeaf (some 6) 28 3 2 4 0 1185564917937)
         (.linLeaf (some 6) 28 3 2 4 0 1185295961971))
        (.cutT 333515625000
         (.linLeaf (some 6) 28 3 2 4 0 1185021989860)
         (.linLeaf (some 6) 28 3 2 4 0 1184743208796)))
       (.cutT 338906250000
        (.cutT 337109375000
         (.linLeaf (some 6) 28 3 2 4 0 1184459818873)
         (.linLeaf (some 6) 28 3 2 4 0 1184172013335))
        (.cutX 15780468750
         (.linLeaf (some 6) 28 3 2 4 0 1176422419182)
         (.linLeaf (some 6) 29 3 2 4 0 1191383124827))))))
    (.cutX 6560937500
     (.cutT 328125000000
      (.cutY 113280468750
       (.cutT 320937500000
        (.linLeaf (some 6) 28 2 3 4 0 1195933962930)
        (.cutX 1999121094
         (.linLeaf (some 6) 28 2 3 4 0 1191334081365)
         (.linLeaf (some 6) 28 3 3 4 0 1196575478400)))
       (.cutT 320937500000
        (.cutX 3280468750
         (.linLeaf (some 6) 28 2 3 4 0 1206950985116)
         (.linLeaf (some 6) 29 2 3 4 0 1212278235660))
        (.cutY 116999121094
         (.cutX 1999121094
          (.linLeaf (some 6) 28 2 3 4 0 1201374670198)
          (.linLeaf (some 6) 29 3 3 4 0 1206581087249))
         (.cutX 1999121094
          (.linLeaf (some 6) 29 2 3 5 0 1208068372285)
          (.linLeaf (some 6) 29 3 3 5 0 1213244862530)))))
      (.cutY 112333984375
       (.cutT 335312500000
        (.linLeaf (some 6) 29 3 3 4 0 1192937777939)
        (.cutY 107565527344
         (.linLeaf (some 7) 29 3 3 4 0 1188077583185)
         (.linLeaf (some 6) 29 3 3 5 0 1193882021485)))
       (.cutT 335312500000
        (.linLeaf (some 6) 29 3 3 5 0 1206279822273)
        (.cutT 338906250000
         (.linLeaf (some 6) 30 3 3 5 0 1205774214135)
         (.linLeaf (some 6) 30 3 3 5 0 1205113934863)))))
     (.cutX 15780468750
      (.cutT 328125000000
       (.cutY 113280468750
        (.cutT 320937500000
         (.linLeaf (some 6) 28 3 3 4 0 1208649588240)
         (.linLeaf (some 6) 29 3 3 4 0 1207537520467))
        (.cutT 320937500000
         (.linLeaf (some 6) 29 3 3 4 0 1222015518173)
         (.cutY 116999121094
          (.linLeaf (some 6) 30 3 3 4 0 1217471576710)
          (.linLeaf (some 6) 30 3 3 5 0 1224073817586))))
       (.cutY 112333984375
        (.cutT 335312500000
         (.linLeaf (some 6) 29 3 3 4 0 1205611026586)
         (.cutY 107565527344
          (.linLeaf (some 6) 30 3 3 4 0 1200698281722)
          (.linLeaf (some 6) 30 3 3 5 0 1206505640515)))
        (.cutT 335312500000
         (.cutT 331718750000
          (.linLeaf (some 6) 30 3 3 5 0 1219607773917)
          (.linLeaf (some 6) 30 3 3 5 0 1218972982620))
         (.cutT 338906250000
          (.linLeaf (some 6) 31 3 3 5 0 1218315476393)
          (.linLeaf (some 6) 31 3 3 5 0 1217637097111)))))
      (.cutT 328125000000
       (.cutY 113280468750
        (.cutT 320937500000
         (.linLeaf (some 6) 29 3 3 4 0 1223523221075)
         (.linLeaf (some 6) 30 3 3 4 0 1222385557049))
        (.cutX 20390234375
         (.cutT 320937500000
          (.linLeaf (some 6) 30 3 3 4 0 1233370380497)
          (.cutY 116999121094
           (.linLeaf (some 6) 30 3 3 4 0 1228833751371)
           (.linLeaf (some 6) 31 3 3 5 0 1235391233725)))
         (.cutT 320937500000
          (.linLeaf (some 6) 31 3 3 4 0 1240706124701)
          (.cutY 116999121094
           (.linLeaf (some 6) 31 3 3 4 0 1236189986265)
           (.linLeaf (some 6) 31 3 3 5 0 1242712005416)))))
       (.cutY 112333984375
        (.cutT 335312500000
         (.linLeaf (some 6) 30 3 3 4 0 1220432899925)
         (.cutY 107565527344
          (.linLeaf (some 6) 31 3 3 4 0 1215524798030)
          (.linLeaf (some 6) 31 3 3 5 0 1221270403641)))
        (.cutT 335312500000
         (.cutT 331718750000
          (.linLeaf (some 6) 31 3 3 5 0 1234321607971)
          (.linLeaf (some 6) 31 3 3 5 0 1233670096092))
         (.cutT 338906250000
          (.linLeaf (some 6) 32 3 3 5 0 1232993257843)
          (.linLeaf (some 6) 32 3 3 5 0 1232293109688))))))))
    (by decide +kernel)

theorem chunk_41 : Box.Covered Ufn ⟨313750000000, 342500000000, 0, 25000000000, 186560937500, 203775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 6560937500
    (.cutT 328125000000
     (.cutX 3280468750
      (.cutX 1640234375
       (.cutT 320937500000
        (.cutT 317343750000
         (.linLeaf (some 4) 36 2 4 6 0 1336359017188)
         (.linLeaf (some 5) 37 2 4 6 0 1335134842230))
        (.cutT 324531250000
         (.linLeaf (some 5) 37 2 4 6 0 1334117282991)
         (.linLeaf (some 6) 37 3 4 6 0 1333350274340)))
       (.cutT 320937500000
        (.cutT 317343750000
         (.linLeaf (some 4) 37 2 4 6 0 1339174023109)
         (.linLeaf (some 5) 37 2 4 6 0 1337939602967))
        (.cutT 324531250000
         (.cutX 1999121094
          (.linLeaf (some 5) 37 2 4 6 0 1335821317461)
          (.linLeaf (some 5) 37 3 4 6 0 1337219439827))
         (.linLeaf (some 6) 37 3 4 6 0 1336140099937))))
      (.cutT 320937500000
       (.cutT 317343750000
        (.linLeaf (some 4) 37 2 4 6 0 1343396531991)
        (.cutX 4292944336
         (.linLeaf (some 5) 37 2 4 6 0 1340207637604)
         (.linLeaf (some 5) 37 3 4 6 0 1343012398342)))
       (.cutT 324531250000
        (.linLeaf (some 5) 37 3 4 6 0 1341107894822)
        (.linLeaf (some 6) 38 3 4 6 0 1340324838334))))
     (.cutT 335312500000
      (.cutT 331718750000
       (.linLeaf (some 6) 38 3 4 6 0 1336943354066)
       (.linLeaf (some 6) 38 3 4 6 0 1336296493695))
      (.cutT 338906250000
       (.linLeaf (some 6) 38 3 4 6 0 1335598324313)
       (.linLeaf (some 6) 39 3 4 6 0 1334852486500))))
    (.cutT 328125000000
     (.cutT 320937500000
      (.linLeaf (some 5) 38 3 4 6 0 1360350518055)
      (.cutT 324531250000
       (.linLeaf (some 5) 39 3 4 6 0 1359621445618)
       (.linLeaf (some 6) 39 3 4 6 0 1358795888923)))
     (.cutT 335312500000
      (.cutT 331718750000
       (.linLeaf (some 6) 39 3 4 6 0 1358166962470)
       (.linLeaf (some 6) 39 3 4 6 0 1357479357234))
      (.cutT 338906250000
       (.linLeaf (some 6) 40 3 4 6 0 1356737211103)
       (.linLeaf (some 6) 40 3 4 6 0 1355944393970)))))
    (by decide +kernel)

theorem chunk_45 : Box.Covered Ufn ⟨313750000000, 342500000000, 0, 25000000000, 251560937500, 268775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 6560937500
    (.cutT 328125000000
     (.cutX 3280468750
      (.cutX 1640234375
       (.cutT 320937500000
        (.cutT 317343750000
         (.linLeaf (some 4) 44 2 5 7 0 1447913431390)
         (.linLeaf (some 5) 44 2 5 7 0 1446283255363))
        (.cutT 324531250000
         (.linLeaf (some 5) 44 2 5 7 0 1444928219740)
         (.linLeaf (some 6) 44 3 5 7 0 1443906830513)))
       (.cutT 320937500000
        (.linLeaf (some 5) 44 2 5 7 0 1448632151069)
        (.cutX 1999121094
         (.linLeaf (some 6) 44 2 5 7 0 1444949229290)
         (.linLeaf (some 6) 45 3 5 7 0 1446342083174))))
      (.cutT 320937500000
       (.linLeaf (some 5) 44 2 5 7 0 1452835021547)
       (.linLeaf (some 6) 45 3 5 7 0 1450215885472)))
     (.cutT 335312500000
      (.linLeaf (some 6) 45 3 5 7 0 1445816563944)
      (.linLeaf (some 6) 46 3 5 7 0 1443928199511)))
    (.cutT 328125000000
     (.cutT 320937500000
      (.linLeaf (some 5) 45 3 5 7 0 1471386105477)
      (.linLeaf (some 6) 46 3 5 7 0 1468659672459))
     (.cutT 335312500000
      (.linLeaf (some 6) 46 3 5 7 0 1466969496572)
      (.linLeaf (some 6) 47 3 5 7 0 1464991533750))))
    (by decide +kernel)

theorem chunk_48 : Box.Covered Ufn ⟨313750000000, 342500000000, 0, 25000000000, 321560937500, 338775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 6560937500
    (.cutT 328125000000
     (.cutT 320937500000
      (.linLeaf (some 5) 52 2 6 8 0 1569609894351)
      (.cutX 1999121094
       (.linLeaf (some 6) 52 2 6 8 0 1562441546021)
       (.linLeaf (some 6) 52 3 6 8 0 1568012961550)))
     (.cutT 335312500000
      (.linLeaf (some 6) 53 3 6 8 0 1564272986659)
      (.linLeaf (some 6) 53 3 6 8 0 1561882871251)))
    (.cutT 328125000000
     (.cutT 320937500000
      (.linLeaf (some 5) 53 3 6 8 0 1590962891932)
      (.linLeaf (some 6) 54 3 6 8 0 1587544843071))
     (.cutT 335312500000
      (.linLeaf (some 6) 54 3 6 8 0 1585425919287)
      (.linLeaf (some 6) 55 3 6 8 0 1582946205490))))
    (by decide +kernel)

theorem chunk_50 : Box.Covered Ufn ⟨285000000000, 342500000000, 25000000000, 490000000000, 0, 23775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    .empty
    (by decide +kernel)

theorem chunk_51 : Box.Covered Ufn ⟨285000000000, 313750000000, 25000000000, 78775000000, 23775000000, 78775000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 60000000000
    (.cutY 25000000000
     (.cutT 299375000000
      (.linLeaf (some 6) 21 3 0 3 1 1120500165803)
      (.cutT 306562500000
       (.linLeaf (some 6) 22 3 0 3 1 1120113595473)
       (.linLeaf (some 6) 22 3 0 3 1 1119464620826)))
     (.cutY 60000000000
      (.cutT 299375000000
       (.cutT 292187500000
        (.cutT 288593750000
         (.linLeaf (some 4) 22 3 1 3 1 1152751889199)
         (.linLeaf (some 4) 23 3 1 3 1 1152097649450))
        (.cutX 42500000000
         (.linLeaf (some 6) 22 3 1 3 1 1136102990617)
         (.cutT 295781250000
          (.linLeaf (some 4) 24 3 1 3 1 1167018245549)
          (.linLeaf (some 4) 24 3 1 3 1 1166268496306))))
       (.cutT 306562500000
        (.cutX 42500000000
         (.cutT 302968750000
          (.linLeaf (some 6) 22 3 1 3 1 1135933493363)
          (.linLeaf (some 6) 23 3 1 3 1 1135633165537))
         (.cutT 302968750000
          (.linLeaf (some 5) 24 3 1 3 1 1165616313043)
          (.linLeaf (some 5) 25 3 1 3 1 1165059241856)))
        (.cutX 42500000000
         (.cutT 310156250000
          (.linLeaf (some 6) 23 3 1 3 1 1135310098378)
          (.linLeaf (some 6) 23 3 1 3 1 1134966082116))
         (.cutT 310156250000
          (.linLeaf (some 6) 25 3 1 3 1 1164698139653)
          (.linLeaf (some 6) 25 3 1 3 1 1164321617459)))))
      (.cutX 42500000000
       (.cutY 69387500000
        (.cutT 299375000000
         (.cutT 292187500000
          (.linLeaf (some 4) 24 3 2 3 1 1176462191755)
          (.linLeaf (some 5) 25 3 2 3 1 1174963748680))
         (.cutX 33750000000
          (.linLeaf (some 6) 25 3 2 3 1 1166084954551)
          (.cutX 38125000000
           (.linLeaf (some 6) 26 3 2 3 1 1177236703133)
           (.linLeaf (some 6) 26 3 2 3 1 1184488460844))))
        (.cutT 299375000000
         (.cutX 33750000000
          (.linLeaf (some 4) 25 3 2 3 1 1183646830869)
          (.linLeaf (some 4) 26 3 2 3 1 1198756968452))
         (.cutT 306562500000
          (.cutY 70374609375
           (.linLeaf (some 6) 26 3 2 3 1 1183076531321)
           (.linLeaf (some 5) 26 3 2 4 1 1190529883282))
          (.linLeaf (some 6) 27 3 2 4 1 1188729240620))))
       (.cutY 69387500000
        (.cutT 299375000000
         (.cutT 292187500000
          (.linLeaf (some 4) 26 3 2 3 1 1206906040574)
          (.linLeaf (some 4) 26 3 2 3 1 1205099152330))
         (.cutT 306562500000
          (.linLeaf (some 5) 27 3 2 3 1 1203282911216)
          (.cutY 66019433594
           (.linLeaf (some 6) 27 3 2 3 1 1199445143818)
           (.linLeaf (some 6) 28 3 2 4 1 1207242605409))))
        (.cutT 299375000000
         (.linLeaf (some 4) 28 3 2 3 1 1221062980728)
         (.cutT 306562500000
          (.cutY 70374609375
           (.linLeaf (some 5) 28 3 2 3 1 1212295412874)
           (.linLeaf (some 4) 28 3 2 4 1 1220072741213))
          (.linLeaf (some 5) 28 3 2 4 1 1217462890342)))))))
    (.cutY 25000000000
     .empty
     (.cutY 60000000000
      (.cutY 42500000000
       .empty
       (.cutY 51250000000
        .empty
        (.cutX 69387500000
         (.cutT 299375000000
          (.linLeaf (some 4) 27 3 1 3 2 1212707408793)
          (.cutX 64693750000
           (.linLeaf (some 6) 28 3 1 3 2 1205776086609)
           .empty))
         .empty)))
      (.cutT 299375000000
       (.linLeaf (some 4) 29 3 2 3 2 1243655233018)
       (.cutX 70374609375
        (.cutY 70374609375
         (.cutX 65187304687
          (.cutX 62593652343
           (.linLeaf (some 5) 29 3 2 3 2 1219726943989)
           (.linLeaf (some 5) 29 3 2 3 2 1224014781812))
          (.linLeaf (some 5) 29 3 2 3 2 1230317927805))
         (.linLeaf (some 4) 30 3 2 4 2 1241477142413))
        (.cutY 70374609375
         (.linLeaf (some 4) 30 4 2 3 2 1241477142413)
         (.linLeaf (some 4) 31 4 2 4 2 1257216211873)))))))
    (by decide +kernel)

theorem chunk_56 : Box.Covered Ufn ⟨313750000000, 342500000000, 25000000000, 60000000000, 78775000000, 121560937500⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 105000000000
    (.cutX 42500000000
     (.cutT 328125000000
      (.cutT 320937500000
       (.cutT 317343750000
        (.linLeaf (some 5) 29 3 2 4 1 1216633247674)
        (.cutT 319140625000
         (.linLeaf (some 5) 29 3 2 4 1 1216299552254)
         (.linLeaf (some 6) 29 3 2 4 1 1215954108897)))
       (.cutY 91887500000
        (.linLeaf (some 6) 29 3 2 4 1 1204855549492)
        (.cutT 324531250000
         (.linLeaf (some 6) 30 3 2 4 1 1226604986574)
         (.linLeaf (some 6) 30 3 2 4 1 1226036064819))))
      (.cutT 335312500000
       (.cutT 331718750000
        (.cutT 329921875000
         (.linLeaf (some 6) 30 3 2 4 1 1214617798705)
         (.linLeaf (some 6) 30 3 2 4 1 1214329757994))
        (.cutT 333515625000
         (.linLeaf (some 6) 30 3 2 4 1 1214035420689)
         (.linLeaf (some 6) 30 3 2 4 1 1213735038331)))
       (.cutT 338906250000
        (.cutT 337109375000
         (.linLeaf (some 6) 30 3 2 4 1 1213428853910)
         (.linLeaf (some 6) 30 3 2 4 1 1213117102173))
        (.cutX 33750000000
         (.linLeaf (some 6) 30 3 2 4 1 1205855602624)
         (.linLeaf (some 6) 31 3 2 4 1 1219806323093)))))
     (.cutY 91887500000
      (.cutT 328125000000
       (.cutT 320937500000
        (.linLeaf (some 5) 30 3 2 4 1 1234182312841)
        (.cutX 56999121094
         (.linLeaf (some 6) 31 3 2 4 1 1230648142049)
         (.linLeaf (some 6) 32 4 2 4 1 1245207042102)))
       (.cutX 52333984375
        (.cutT 335312500000
         (.linLeaf (some 6) 31 3 2 4 1 1225971514146)
         (.cutX 47565527344
          (.linLeaf (some 6) 31 3 2 4 1 1221091835719)
          (.linLeaf (some 6) 32 4 2 4 1 1228918625310)))
        (.cutT 335312500000
         (.linLeaf (some 6) 32 4 2 4 1 1239957794294)
         (.linLeaf (some 6) 32 4 2 4 1 1238577936706))))
      (.cutT 328125000000
       (.cutT 320937500000
        (.linLeaf (some 5) 32 3 2 4 1 1255712822533)
        (.cutX 56999121094
         (.linLeaf (some 6) 32 3 2 4 1 1251685528683)
         (.linLeaf (some 6) 33 4 2 4 1 1266546175010)))
       (.cutX 52333984375
        (.cutT 335312500000
         (.linLeaf (some 6) 32 3 2 4 1 1246830596200)
         (.cutX 47565527344
          (.linLeaf (some 6) 33 3 2 4 1 1241836223820)
          (.linLeaf (some 6) 33 4 2 4 1 1250052961028)))
        (.cutT 335312500000
         (.linLeaf (some 6) 33 4 2 4 1 1261637649039)
         (.linLeaf (some 6) 34 4 2 4 1 1260529419173))))))
    (.cutX 42500000000
     (.cutT 328125000000
      (.cutX 33750000000
       (.cutY 113280468750
        (.cutT 320937500000
         (.linLeaf (some 5) 30 3 3 4 1 1237912298812)
         (.linLeaf (some 6) 31 3 3 4 1 1236739655559))
        (.cutT 320937500000
         (.linLeaf (some 5) 31 3 3 4 1 1251386791966)
         (.cutY 116999121094
          (.linLeaf (some 6) 32 3 3 4 1 1246518556589)
          (.linLeaf (some 6) 32 3 3 5 1 1252981609998))))
       (.cutT 320937500000
        (.linLeaf (some 5) 32 3 3 4 1 1258636848639)
        (.cutY 116999121094
         (.linLeaf (some 6) 32 3 3 4 1 1253267126042)
         (.linLeaf (some 6) 33 3 3 5 1 1267330339472))))
      (.cutY 112333984375
       (.cutX 33750000000
        (.cutT 335312500000
         (.linLeaf (some 6) 31 3 3 4 1 1234767508362)
         (.cutY 107565527344
          (.linLeaf (some 6) 32 3 3 4 1 1229869186948)
          (.linLeaf (some 6) 32 3 3 5 1 1235555295433)))
        (.cutT 335312500000
         (.linLeaf (some 6) 32 3 3 4 1 1248572888921)
         (.cutY 107565527344
          (.linLeaf (some 6) 33 3 3 4 1 1243692552060)
          (.linLeaf (some 6) 33 3 3 5 1 1249515846005))))
       (.cutT 335312500000
        (.cutT 331718750000
         (.linLeaf (some 6) 33 3 3 5 1 1255867511869)
         (.linLeaf (some 6) 33 3 3 5 1 1255376300062))
        (.linLeaf (some 6) 33 3 3 5 1 1253935279098))))
     (.cutT 328125000000
      (.cutT 320937500000
       (.linLeaf (some 5) 33 3 3 4 1 1281057496100)
       (.cutX 56999121094
        (.cutY 116999121094
         (.linLeaf (some 6) 33 3 3 4 1 1273009809813)
         (.linLeaf (some 6) 34 3 3 5 1 1287073023242))
        (.cutY 116999121094
         (.linLeaf (some 6) 34 4 3 4 1 1287870456139)
         (.constLeaf (some 6) 36 4 3 5 1))))
      (.cutX 52333984375
       (.cutY 112333984375
        (.cutT 335312500000
         (.linLeaf (some 6) 33 3 3 4 1 1264130720459)
         (.cutX 47565527344
          (.cutY 107565527344
           (.linLeaf (some 6) 33 3 3 4 1 1254976762243)
           (.linLeaf (some 6) 34 3 3 5 1 1261155888810))
          (.cutT 338906250000
           (.constLeaf (some 6) 35 4 3 4 1)
           (.constLeaf (some 6) 35 4 3 4 1))))
        (.cutX 47416992187
         (.cutT 335312500000
          (.linLeaf (some 6) 34 3 3 5 1 1273982864087)
          (.linLeaf (some 6) 35 3 3 5 1 1272822343062))
         (.linLeaf (some 6) 35 3 3 5 1 1280342840849)))
       (.cutY 112333984375
        (.linLeaf (some 6) 35 4 3 4 1 1277000422692)
        (.linLeaf (some 6) 36 4 3 5 1 1290915595298))))))
    (by decide +kernel)

theorem chunk_69 : Box.Covered Ufn ⟨342500000000, 371250000000, 0, 42693750000, 42693750000, 60000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutX 25000000000
    (.cutT 356875000000
     (.cutT 349687500000
      (.linLeaf (some 7) 24 3 1 4 0 1111358675098)
      (.linLeaf (some 7) 25 3 1 4 0 1110791484310))
     (.cutT 364062500000
      (.linLeaf (some 8) 25 3 1 4 0 1110371549485)
      (.linLeaf (some 8) 26 3 1 4 0 1109978940266)))
    (.cutX 33846875000
     (.cutT 356875000000
      (.linLeaf (some 7) 27 3 1 4 1 1139117658616)
      (.cutX 32640234375
       (.linLeaf (some 8) 28 3 1 4 1 1136996425552)
       (.linLeaf (some 8) 28 4 1 4 1 1144423656120)))
     (.cutT 356875000000
      (.cutX 38270312500
       (.linLeaf (some 7) 27 3 1 4 1 1150119692132)
       (.linLeaf (some 7) 28 3 1 4 1 1157269146902))
      (.cutT 364062500000
       (.linLeaf (some 7) 28 4 1 4 1 1152992676567)
       (.linLeaf (some 8) 29 4 1 4 1 1152319864162)))))
    (by decide +kernel)

theorem chunk_71 : Box.Covered Ufn ⟨342500000000, 371250000000, 25000000000, 42693750000, 60000000000, 102693750000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 81346875000
    (.cutX 33846875000
     (.cutT 356875000000
      (.cutT 349687500000
       (.linLeaf (some 7) 28 3 2 4 1 1171074904678)
       (.linLeaf (some 7) 29 3 2 4 1 1170362854013))
      (.cutX 32640234375
       (.cutT 364062500000
        (.linLeaf (some 7) 29 3 2 4 1 1168676348168)
        (.cutX 27458496094
         (.linLeaf (some 7) 30 3 2 4 1 1163947639740)
         (.linLeaf (some 7) 30 4 2 4 1 1169890978170)))
       (.cutT 364062500000
        (.linLeaf (some 7) 30 4 2 4 1 1176044265573)
        (.linLeaf (some 7) 30 4 2 4 1 1175153784888))))
     (.cutT 356875000000
      (.cutT 349687500000
       (.linLeaf (some 7) 29 3 2 4 1 1185075926501)
       (.cutX 37718652344
        (.linLeaf (some 7) 30 3 2 4 1 1180731870948)
        (.linLeaf (some 7) 30 4 2 4 1 1187633403497)))
      (.cutT 364062500000
       (.linLeaf (some 7) 30 4 2 4 1 1183550363720)
       (.linLeaf (some 7) 31 4 2 4 1 1182666497884))))
    (.cutX 33846875000
     (.cutT 356875000000
      (.cutY 92020312500
       (.cutT 349687500000
        (.linLeaf (some 7) 30 3 2 4 1 1196998809576)
        (.linLeaf (some 7) 31 3 2 4 1 1196245515858))
       (.cutT 349687500000
        (.linLeaf (some 6) 31 3 2 4 1 1213910622563)
        (.cutY 97718652344
         (.linLeaf (some 7) 32 3 2 4 1 1209300535882)
         (.linLeaf (some 7) 32 3 2 5 1 1217576163001))))
      (.cutY 92640234375
       (.cutX 32640234375
        (.cutT 364062500000
         (.linLeaf (some 7) 31 3 2 4 1 1194974508721)
         (.cutY 87458496094
          (.cutX 27458496094
           (.constLeaf (some 7) 32 3 2 4 1)
           (.linLeaf (some 7) 32 4 2 4 1 1192351650966))
          (.cutT 367656250000
           (.constLeaf (some 7) 32 3 2 5 1)
           (.constLeaf (some 7) 33 4 2 5 1))))
        (.cutY 86993554687
         (.linLeaf (some 7) 32 4 2 4 1 1196900571773)
         (.cutT 364062500000
          (.constLeaf (some 7) 32 4 2 4 1)
          (.constLeaf (some 7) 33 4 2 4 1))))
       (.cutX 32640234375
        (.cutT 364062500000
         (.linLeaf (some 7) 32 3 2 5 1 1211611312158)
         (.cutX 27458496094
          (.linLeaf (some 7) 33 3 2 5 1 1206983220482)
          (.linLeaf (some 7) 33 4 2 5 1 1212706020563)))
        (.cutT 364062500000
         (.linLeaf (some 7) 33 4 2 5 1 1218846190320)
         (.linLeaf (some 7) 33 4 2 5 1 1217868471493)))))
     (.cutT 356875000000
      (.cutY 92020312500
       (.cutT 349687500000
        (.linLeaf (some 6) 31 3 2 4 1 1211000705653)
        (.cutX 37718652344
         (.linLeaf (some 7) 31 3 2 4 1 1206471356628)
         (.linLeaf (some 7) 32 4 2 4 1 1213233018624)))
       (.cutT 349687500000
        (.linLeaf (some 6) 32 3 2 4 1 1227933535298)
        (.cutY 97718652344
         (.cutX 37718652344
          (.linLeaf (some 7) 32 3 2 4 1 1219451481337)
          (.linLeaf (some 7) 33 4 2 4 1 1226140452706))
         (.cutX 37718652344
          (.linLeaf (some 7) 33 3 2 5 1 1227669446155)
          (.linLeaf (some 6) 33 4 2 5 1 1234404926907)))))
      (.cutY 92640234375
       (.cutT 364062500000
        (.linLeaf (some 7) 32 4 2 4 1 1209564843662)
        (.cutY 87458496094
         (.linLeaf (some 7) 32 4 2 4 1 1204939650743)
         (.linLeaf (some 7) 33 4 2 5 1 1213710824217)))
       (.cutT 364062500000
        (.linLeaf (some 7) 33 4 2 5 1 1226171274731)
        (.linLeaf (some 7) 34 4 2 5 1 1225617803997))))))
    (by decide +kernel)

theorem chunk_77 : Box.Covered Ufn ⟨342500000000, 371250000000, 25000000000, 42693750000, 105000000000, 160000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 132500000000
    (.cutX 33846875000
     (.cutT 356875000000
      (.cutT 349687500000
       (.cutT 346093750000
        (.linLeaf (some 6) 33 3 3 5 1 1249430898776)
        (.linLeaf (some 6) 34 3 3 5 1 1248810294305))
       (.cutT 353281250000
        (.linLeaf (some 6) 34 3 3 5 1 1248161249856)
        (.linLeaf (some 6) 34 3 3 5 1 1247485852726)))
      (.cutX 32640234375
       (.cutT 364062500000
        (.linLeaf (some 7) 35 3 3 5 1 1245525844383)
        (.cutX 27458496094
         (.linLeaf (some 7) 35 3 3 5 1 1240624894284)
         (.linLeaf (some 7) 35 4 3 5 1 1246965217514)))
       (.cutT 364062500000
        (.linLeaf (some 7) 35 4 3 5 1 1252885520231)
        (.linLeaf (some 7) 36 4 3 5 1 1252266676239))))
     (.cutT 356875000000
      (.cutT 349687500000
       (.linLeaf (some 6) 35 3 3 5 1 1263322873435)
       (.cutX 37718652344
        (.linLeaf (some 6) 35 3 3 5 1 1257784736315)
        (.linLeaf (some 6) 35 4 3 5 1 1265163719532)))
      (.cutT 364062500000
       (.linLeaf (some 7) 36 4 3 5 1 1261248995032)
       (.linLeaf (some 7) 36 4 3 5 1 1260609684522))))
    (.cutX 33846875000
     (.cutT 356875000000
      (.cutT 349687500000
       (.linLeaf (some 6) 37 3 3 5 1 1294604141415)
       (.linLeaf (some 6) 37 3 3 5 1 1293050675387))
      (.cutY 157640234375
       (.cutX 32640234375
        (.cutT 364062500000
         (.linLeaf (some 7) 38 3 3 5 1 1289317020538)
         (.cutY 152458496094
          (.cutX 27458496094
           (.linLeaf (some 7) 38 3 3 5 1 1280008791494)
           (.linLeaf (some 7) 38 4 3 5 1 1286349114724))
          (.cutT 367656250000
           (.constLeaf (some 7) 40 3 3 6 1)
           (.constLeaf (some 7) 40 4 3 6 1))))
        (.cutY 145070117187
         (.cutT 364062500000
          (.linLeaf (some 7) 37 4 3 5 1 1286219671971)
          (.linLeaf (some 7) 38 4 3 5 1 1285519254943))
         (.linLeaf (some 7) 39 4 3 5 1 1305289556292)))
       (.cutX 32640234375
        (.linLeaf (some 7) 40 3 3 6 1 1310319598351)
        (.constLeaf (some 7) 40 4 3 6 1))))
     (.cutT 356875000000
      (.cutT 349687500000
       (.linLeaf (some 6) 38 3 3 5 1 1309440340049)
       (.cutX 37718652344
        (.linLeaf (some 6) 38 3 3 5 1 1303659022649)
        (.linLeaf (some 6) 38 4 3 5 1 1311038005866)))
      (.cutY 157640234375
       (.cutY 145070117187
        (.cutT 364062500000
         (.linLeaf (some 7) 38 4 3 5 1 1294583146770)
         (.linLeaf (some 7) 38 4 3 5 1 1293862263224))
        (.linLeaf (some 7) 40 4 3 5 1 1313602813151))
       (.linLeaf (some 7) 41 4 3 6 1 1325948340360)))))
    (by decide +kernel)

theorem chunk_85 : Box.Covered Ufn ⟨342500000000, 371250000000, 102693750000, 490000000000, 25000000000, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 60000000000
    .empty
    (.cutY 105000000000
     (.cutX 167693750000
      (.cutY 102693750000
       (.cutX 105000000000
        (.cutY 81346875000
         .empty
         (.cutY 92020312500
          .empty
          (.cutT 356875000000
           (.constLeaf (some 6) 41 5 2 4 2)
           (.constLeaf (some 7) 42 5 2 4 2))))
        .empty)
       (.cutX 105000000000
        (.cutT 356875000000
         (.constLeaf (some 6) 41 5 2 5 2)
         (.constLeaf (some 7) 42 5 2 5 2))
        (.cutX 160000000000
         (.cutX 132500000000
          (.cutT 356875000000
           (.linLeaf (some 6) 42 5 2 5 3 1370393664977)
           (.linLeaf (some 7) 43 5 2 5 3 1368130923915))
          .empty)
         .empty)))
      .empty)
     (.cutX 167693750000
      (.cutY 167693750000
       (.cutY 160000000000
        (.cutX 105000000000
         (.cutY 132500000000
          (.cutT 356875000000
           (.linLeaf (some 6) 42 5 3 5 2 1370393664977)
           (.linLeaf (some 7) 43 5 3 5 2 1368130923915))
          (.linLeaf (some 7) 46 5 3 5 2 1410631946157))
         (.cutX 160000000000
          (.cutX 132500000000
           (.cutY 132500000000
            (.cutT 356875000000
             (.linLeaf (some 6) 44 5 3 5 3 1395191960499)
             (.linLeaf (some 7) 45 5 3 5 3 1392777726237))
            (.linLeaf (some 7) 48 5 3 5 3 1435101261188))
           (.linLeaf (some 7) 50 5 3 5 3 1457677270023))
          (.linLeaf (some 7) 51 5 3 5 4 1486569430421)))
        (.cutX 105000000000
         (.constLeaf (some 7) 49 5 4 5 2)
         (.cutX 160000000000
          (.linLeaf (some 7) 51 5 4 5 3 1486569430421)
          (.constLeaf (some 7) 56 5 4 5 4))))
       (.cutY 232693750000
        (.cutY 220000000000
         (.cutX 105000000000
          (.linLeaf (some 7) 52 5 4 6 2 1488780853105)
          (.cutX 160000000000
           (.linLeaf (some 7) 55 5 4 6 3 1535826176971)
           (.linLeaf (some 7) 58 5 4 6 4 1587294346204)))
         (.cutX 105000000000
          (.constLeaf (some 7) 56 5 5 6 2)
          (.cutX 160000000000
           (.linLeaf (some 7) 58 5 5 6 3 1589187652400)
           (.constLeaf (some 7) 63 5 5 6 4))))
        (.cutY 302693750000
         (.cutY 285000000000
          (.cutX 105000000000
           (.linLeaf (some 7) 59 5 5 7 2 1595503803963)
           (.cutX 160000000000
            (.linLeaf (some 7) 62 5 5 7 3 1642549127829)
            (.constLeaf (some 7) 69 5 5 7 4)))
          (.cutX 105000000000
           (.constLeaf (some 7) 64 5 6 7 2)
           (.cutX 160000000000
            (.linLeaf (some 7) 66 5 6 7 3 1700015332137)
            (.constLeaf (some 7) 71 5 6 7 4))))
         (.cutY 350000000000
          (.cutX 105000000000
           (.linLeaf (some 7) 66 5 6 8 2 1706331483699)
           (.cutX 160000000000
            (.linLeaf (some 7) 69 5 6 8 3 1753376807565)
            (.constLeaf (some 7) 76 5 6 8 4)))
          (.cutX 105000000000
           (.constLeaf (some 7) 71 5 7 8 2)
           (.cutX 160000000000
            (.linLeaf (some 7) 73 5 7 8 3 1810843011873)
            (.constLeaf (some 7) 78 5 7 8 4)))))))
      (.cutY 160000000000
       .empty
       (.cutY 220000000000
        (.cutX 232693750000
         (.cutX 220000000000
          (.cutY 167693750000
           (.linLeaf (some 7) 58 6 4 5 4 1587294346204)
           (.linLeaf (some 7) 61 6 4 6 4 1636551092754))
          (.cutT 356875000000
           (.constLeaf (some 6) 67 6 4 5 5)
           (.constLeaf (some 7) 69 6 4 6 5)))
         .empty)
        (.cutX 232693750000
         (.cutY 285000000000
          (.cutX 220000000000
           (.cutY 232693750000
            (.linLeaf (some 7) 65 6 5 6 4 1689912568183)
            (.linLeaf (some 7) 69 6 5 7 4 1743274043612))
           (.constLeaf (some 7) 76 6 5 6 5))
          (.cutY 350000000000
           (.cutX 220000000000
            (.cutY 302693750000
             (.constLeaf (some 7) 76 6 6 7 4)
             (.linLeaf (some 7) 76 6 6 8 4 1854101723348))
            (.constLeaf (some 7) 83 6 6 7 5))
           (.constLeaf (some 7) 85 6 7 8 4)))
         (.cutY 285000000000
          (.cutX 302693750000
           (.cutY 232693750000
            (.constLeaf (some 7) 78 7 5 6 5)
            (.cutX 285000000000
             (.linLeaf (some 7) 76 7 5 7 5 1849996994469)
             (.constLeaf (some 7) 83 7 5 7 6)))
           .empty)
          (.cutX 302693750000
           (.cutY 302693750000
            (.constLeaf (some 7) 85 7 6 7 5)
            (.cutT 356875000000
             (.constLeaf (some 6) 92 7 6 8 5)
             (.constLeaf (some 7) 92 7 6 8 5)))
           (.cutT 356875000000
            (.constLeaf (some 6) 99 8 6 7 6)
            (.constLeaf (some 7) 98 8 6 7 6))))))))))
    (by decide +kernel)

theorem chunk_99 : Box.Covered Ufn ⟨392812500000, 400000000000, 0, 25000000000, 0, 490000000000⟩ :=
  CoverTree.sound utab_mono tan_ok _
    (.cutY 5698339844
    (.constLeaf (some 10) 25 3 0 3 0)
    (.cutY 25000000000
     (.cutX 5698339844
      (.constLeaf (some 10) 25 3 0 4 0)
      (.linLeaf (some 9) 25 4 0 4 0 1053922279209))
     (.cutY 60000000000
      (.cutX 5698339844
       (.linLeaf (some 9) 26 3 1 4 0 1078655651429)
       (.linLeaf (some 9) 28 4 1 4 0 1098766019114))
      (.cutY 65698339844
       (.cutX 5698339844
        (.constLeaf (some 9) 29 3 2 4 0)
        (.linLeaf (some 9) 30 4 2 4 0 1132881577105))
       (.cutY 130698339844
        (.cutY 105000000000
         (.cutX 5698339844
          (.linLeaf (some 9) 31 3 2 5 0 1147393888591)
          (.cutT 396406250000
           (.linLeaf (some 8) 32 4 2 5 0 1166070739526)
           (.linLeaf (some 9) 33 4 2 5 0 1166121522040)))
         (.cutX 5698339844
          (.linLeaf (some 9) 35 3 3 5 0 1198597157325)
          (.linLeaf (some 9) 36 4 3 5 0 1219164668608)))
        (.cutY 195698339844
         (.cutY 160000000000
          (.cutX 5698339844
           (.linLeaf (some 9) 38 3 3 6 0 1243845682147)
           (.linLeaf (some 9) 39 4 3 6 0 1264413193430))
          (.cutX 5698339844
           (.linLeaf (some 9) 41 3 4 6 0 1297321211483)
           (.linLeaf (some 9) 43 4 4 6 0 1317888722766)))
         (.cutY 265698339844
          (.cutY 220000000000
           (.cutX 5698339844
            (.linLeaf (some 9) 45 3 4 7 0 1346683238562)
            (.linLeaf (some 9) 46 4 4 7 0 1367250749845))
           (.cutX 5698339844
            (.linLeaf (some 9) 48 3 5 7 0 1404272270154)
            (.linLeaf (some 9) 50 4 5 7 0 1424839781437)))
          (.cutY 285000000000
           (.cutX 5698339844
            (.linLeaf (some 9) 52 3 5 8 0 1457747799489)
            (.linLeaf (some 9) 53 4 5 8 0 1478315310772))
           (.cutX 5698339844
            (.linLeaf (some 9) 56 3 6 8 0 1515336831081)
            (.linLeaf (some 9) 57 4 6 8 0 1535904342364))))))))))
    (by decide +kernel)

end Cert
end Low
end Lieb
