module

public import LiebMasterReductionLean.EdgeCoverCert0
public import LiebMasterReductionLean.EdgeCoverCert1
public import LiebMasterReductionLean.EdgeCoverCert2
public import LiebMasterReductionLean.EdgeCoverCert3
public import LiebMasterReductionLean.EdgeCoverCert4
public import LiebMasterReductionLean.EdgeCoverCert5

/-!
# Assembled 4D scalar cover proof for Lemma 6.1
-/

@[expose] public section
namespace Lieb
namespace EdgeCert

def initEdgeBox : EdgeBox := ⟨256, 4096, 256, 4096, 128, 2048, 0, 1366⟩

theorem initEdgeBox_sound : BoxSound initEdgeBox :=
  boxSound_split 0 (bl := ⟨256, 2176, 256, 4096, 128, 2048, 0, 1366⟩) (br := ⟨2176, 4096, 256, 4096, 128, 2048, 0, 1366⟩) (by decide +kernel) (
    boxSound_split 1 (bl := ⟨256, 2176, 256, 2176, 128, 1771, 0, 1366⟩) (br := ⟨256, 2176, 2176, 4096, 128, 1771, 0, 1366⟩) (by decide +kernel) (
      checkTree_sound shardCert0) (
      boxSound_split 0 (bl := ⟨256, 1216, 2176, 4096, 128, 1771, 0, 1366⟩) (br := ⟨1216, 2176, 2176, 4096, 128, 1771, 0, 1366⟩) (by decide +kernel) (
        checkTree_sound shardCert1) (
        boxSound_split 1 (bl := ⟨1216, 2176, 2176, 3136, 608, 1771, 0, 1366⟩) (br := ⟨1216, 2176, 3136, 4096, 608, 1771, 0, 1366⟩) (by decide +kernel) (
          boxSound_split 2 (bl := ⟨1216, 2176, 2176, 3136, 608, 1189, 0, 1366⟩) (br := ⟨1216, 2176, 2176, 3136, 1189, 1771, 0, 1366⟩) (by decide +kernel) (
            checkTree_sound shardCert2) (
            boxSound_split 3 (bl := ⟨1216, 2176, 2176, 3136, 1189, 1771, 202, 784⟩) (br := ⟨1216, 2176, 2176, 3136, 1189, 1771, 784, 1366⟩) (by decide +kernel) (
              checkTree_sound shardCert3) (
              boxSound_split 1 (bl := ⟨1216, 2176, 2176, 2656, 1189, 1771, 784, 1366⟩) (br := ⟨1216, 2176, 2656, 3136, 1189, 1771, 784, 1366⟩) (by decide +kernel) (
                boxSound_split 0 (bl := ⟨1216, 1696, 2176, 2656, 1189, 1734, 784, 1366⟩) (br := ⟨1696, 2176, 2176, 2656, 1189, 1734, 784, 1366⟩) (by decide +kernel) (
                  checkTree_sound shardCert4) (
                  boxSound_split 0 (bl := ⟨1696, 1936, 2176, 2656, 1189, 1734, 784, 1366⟩) (br := ⟨1936, 2176, 2176, 2656, 1189, 1734, 784, 1366⟩) (by decide +kernel) (
                    boxSound_split 2 (bl := ⟨1696, 1936, 2176, 2656, 1189, 1401, 784, 1366⟩) (br := ⟨1696, 1936, 2176, 2656, 1401, 1614, 784, 1366⟩) (by decide +kernel) (
                      checkTree_sound shardCert5) (
                      boxSound_split 1 (bl := ⟨1696, 1936, 2231, 2443, 1401, 1614, 866, 1366⟩) (br := ⟨1696, 1936, 2443, 2656, 1401, 1614, 866, 1366⟩) (by decide +kernel) (
                        checkTree_sound shardCert6) (
                        boxSound_split 0 (bl := ⟨1696, 1816, 2443, 2656, 1401, 1614, 866, 1366⟩) (br := ⟨1816, 1936, 2443, 2656, 1401, 1614, 866, 1366⟩) (by decide +kernel) (
                          checkTree_sound shardCert7) (
                          boxSound_split 2 (bl := ⟨1816, 1936, 2443, 2656, 1401, 1507, 866, 1366⟩) (br := ⟨1816, 1936, 2443, 2656, 1507, 1614, 866, 1366⟩) (by decide +kernel) (
                            checkTree_sound shardCert8) (
                            boxSound_split 2 (bl := ⟨1816, 1936, 2443, 2656, 1507, 1560, 1078, 1366⟩) (br := ⟨1816, 1936, 2443, 2656, 1560, 1614, 1078, 1366⟩) (by decide +kernel) (
                              checkTree_sound shardCert9) (
                              checkTree_sound shardCert10)))))) (
                    boxSound_split 2 (bl := ⟨1936, 2176, 2176, 2656, 1189, 1461, 784, 1366⟩) (br := ⟨1936, 2176, 2176, 2656, 1461, 1734, 784, 1366⟩) (by decide +kernel) (
                      checkTree_sound shardCert11) (
                      boxSound_split 1 (bl := ⟨1936, 2176, 2176, 2416, 1461, 1734, 784, 1366⟩) (br := ⟨1936, 2176, 2416, 2656, 1461, 1734, 784, 1366⟩) (by decide +kernel) (
                        checkTree_sound shardCert12) (
                        boxSound_split 2 (bl := ⟨1936, 2176, 2416, 2656, 1461, 1597, 784, 1366⟩) (br := ⟨1936, 2176, 2416, 2656, 1597, 1734, 784, 1366⟩) (by decide +kernel) (
                          boxSound_split 0 (bl := ⟨1936, 2056, 2416, 2656, 1461, 1597, 784, 1366⟩) (br := ⟨2056, 2176, 2416, 2656, 1461, 1597, 784, 1366⟩) (by decide +kernel) (
                            boxSound_split 2 (bl := ⟨1936, 2056, 2416, 2656, 1461, 1529, 866, 1366⟩) (br := ⟨1936, 2056, 2416, 2656, 1529, 1597, 866, 1366⟩) (by decide +kernel) (
                              checkTree_sound shardCert13) (
                              boxSound_split 0 (bl := ⟨1936, 1996, 2416, 2656, 1529, 1597, 1002, 1366⟩) (br := ⟨1996, 2056, 2416, 2656, 1529, 1597, 1002, 1366⟩) (by decide +kernel) (
                                checkTree_sound shardCert14) (
                                checkTree_sound shardCert15))) (
                            checkTree_sound shardCert16)) (
                          boxSound_split 2 (bl := ⟨1936, 2176, 2416, 2656, 1597, 1665, 1018, 1366⟩) (br := ⟨1936, 2176, 2416, 2656, 1665, 1734, 1018, 1366⟩) (by decide +kernel) (
                            boxSound_split 0 (bl := ⟨1936, 2056, 2416, 2656, 1597, 1665, 1018, 1366⟩) (br := ⟨2056, 2176, 2416, 2656, 1597, 1665, 1018, 1366⟩) (by decide +kernel) (
                              checkTree_sound shardCert17) (
                              boxSound_split 2 (bl := ⟨2056, 2176, 2416, 2656, 1597, 1631, 1018, 1366⟩) (br := ⟨2056, 2176, 2416, 2656, 1631, 1665, 1018, 1366⟩) (by decide +kernel) (
                                checkTree_sound shardCert18) (
                                checkTree_sound shardCert19))) (
                            checkTree_sound shardCert20))))))) (
                boxSound_split 0 (bl := ⟨1216, 1696, 2656, 3136, 1189, 1771, 784, 1366⟩) (br := ⟨1696, 2176, 2656, 3136, 1189, 1771, 784, 1366⟩) (by decide +kernel) (
                  boxSound_split 0 (bl := ⟨1216, 1456, 2656, 3136, 1189, 1531, 784, 1366⟩) (br := ⟨1456, 1696, 2656, 3136, 1189, 1531, 784, 1366⟩) (by decide +kernel) (
                    checkTree_sound shardCert21) (
                    boxSound_split 2 (bl := ⟨1456, 1696, 2656, 3136, 1189, 1360, 784, 1366⟩) (br := ⟨1456, 1696, 2656, 3136, 1360, 1531, 784, 1366⟩) (by decide +kernel) (
                      checkTree_sound shardCert22) (
                      boxSound_split 3 (bl := ⟨1456, 1696, 2656, 3072, 1360, 1531, 1024, 1195⟩) (br := ⟨1456, 1696, 2656, 3072, 1360, 1531, 1195, 1366⟩) (by decide +kernel) (
                        checkTree_sound shardCert23) (
                        boxSound_split 0 (bl := ⟨1456, 1576, 2656, 2901, 1360, 1531, 1195, 1366⟩) (br := ⟨1576, 1696, 2656, 2901, 1360, 1531, 1195, 1366⟩) (by decide +kernel) (
                          checkTree_sound shardCert24) (
                          checkTree_sound shardCert25))))) (
                  boxSound_split 0 (bl := ⟨1696, 1936, 2656, 3136, 1189, 1771, 784, 1366⟩) (br := ⟨1936, 2176, 2656, 3136, 1189, 1771, 784, 1366⟩) (by decide +kernel) (
                    boxSound_split 2 (bl := ⟨1696, 1936, 2656, 3136, 1189, 1420, 784, 1366⟩) (br := ⟨1696, 1936, 2656, 3136, 1420, 1651, 784, 1366⟩) (by decide +kernel) (
                      checkTree_sound shardCert26) (
                      boxSound_split 0 (bl := ⟨1696, 1816, 2656, 3136, 1420, 1651, 904, 1366⟩) (br := ⟨1816, 1936, 2656, 3136, 1420, 1651, 904, 1366⟩) (by decide +kernel) (
                        boxSound_split 2 (bl := ⟨1696, 1816, 2656, 3072, 1420, 1505, 1024, 1366⟩) (br := ⟨1696, 1816, 2656, 3072, 1505, 1591, 1024, 1366⟩) (by decide +kernel) (
                          checkTree_sound shardCert27) (
                          checkTree_sound shardCert28)) (
                        boxSound_split 1 (bl := ⟨1816, 1936, 2656, 2896, 1420, 1651, 904, 1366⟩) (br := ⟨1816, 1936, 2896, 3136, 1420, 1651, 904, 1366⟩) (by decide +kernel) (
                          boxSound_split 2 (bl := ⟨1816, 1936, 2656, 2896, 1420, 1535, 904, 1366⟩) (br := ⟨1816, 1936, 2656, 2896, 1535, 1651, 904, 1366⟩) (by decide +kernel) (
                            checkTree_sound shardCert29) (
                            checkTree_sound shardCert30)) (
                          checkTree_sound shardCert31)))) (
                    boxSound_split 2 (bl := ⟨1936, 2176, 2656, 3136, 1189, 1480, 784, 1366⟩) (br := ⟨1936, 2176, 2656, 3136, 1480, 1771, 784, 1366⟩) (by decide +kernel) (
                      checkTree_sound shardCert32) (
                      boxSound_split 2 (bl := ⟨1936, 2176, 2656, 3136, 1480, 1625, 784, 1366⟩) (br := ⟨1936, 2176, 2656, 3136, 1625, 1771, 784, 1366⟩) (by decide +kernel) (
                        boxSound_split 0 (bl := ⟨1936, 2056, 2656, 3136, 1480, 1625, 784, 1366⟩) (br := ⟨2056, 2176, 2656, 3136, 1480, 1625, 784, 1366⟩) (by decide +kernel) (
                          checkTree_sound shardCert33) (
                          checkTree_sound shardCert34)) (
                        checkTree_sound shardCert35)))))))) (
          checkTree_sound shardCert36)))) (
    boxSound_split 0 (bl := ⟨2176, 3136, 2176, 4096, 1088, 2048, 0, 1366⟩) (br := ⟨3136, 4096, 2176, 4096, 1088, 2048, 0, 1366⟩) (by decide +kernel) (
      boxSound_split 0 (bl := ⟨2176, 2656, 2176, 4096, 1088, 2048, 0, 1366⟩) (br := ⟨2656, 3136, 2176, 4096, 1088, 2048, 0, 1366⟩) (by decide +kernel) (
        boxSound_split 1 (bl := ⟨2176, 2656, 2176, 3136, 1088, 2011, 0, 1366⟩) (br := ⟨2176, 2656, 3136, 4096, 1088, 2011, 0, 1366⟩) (by decide +kernel) (
          boxSound_split 2 (bl := ⟨2176, 2656, 2176, 3136, 1088, 1549, 0, 1366⟩) (br := ⟨2176, 2656, 2176, 3136, 1549, 2011, 0, 1366⟩) (by decide +kernel) (
            checkTree_sound shardCert37) (
            boxSound_split 0 (bl := ⟨2176, 2416, 2176, 3136, 1549, 2011, 442, 1366⟩) (br := ⟨2416, 2656, 2176, 3136, 1549, 2011, 442, 1366⟩) (by decide +kernel) (
              boxSound_split 2 (bl := ⟨2176, 2416, 2176, 3136, 1549, 1720, 682, 1366⟩) (br := ⟨2176, 2416, 2176, 3136, 1720, 1891, 682, 1366⟩) (by decide +kernel) (
                boxSound_split 1 (bl := ⟨2176, 2416, 2176, 2656, 1549, 1720, 682, 1366⟩) (br := ⟨2176, 2416, 2656, 3136, 1549, 1720, 682, 1366⟩) (by decide +kernel) (
                  boxSound_split 2 (bl := ⟨2176, 2416, 2176, 2656, 1549, 1634, 682, 1366⟩) (br := ⟨2176, 2416, 2176, 2656, 1634, 1720, 682, 1366⟩) (by decide +kernel) (
                    boxSound_split 1 (bl := ⟨2176, 2416, 2176, 2416, 1549, 1634, 682, 1366⟩) (br := ⟨2176, 2416, 2416, 2656, 1549, 1634, 682, 1366⟩) (by decide +kernel) (
                      boxSound_split 0 (bl := ⟨2176, 2296, 2176, 2416, 1549, 1634, 682, 1366⟩) (br := ⟨2296, 2416, 2176, 2416, 1549, 1634, 682, 1366⟩) (by decide +kernel) (
                        boxSound_split 2 (bl := ⟨2176, 2296, 2176, 2416, 1549, 1591, 802, 1366⟩) (br := ⟨2176, 2296, 2176, 2416, 1591, 1634, 802, 1366⟩) (by decide +kernel) (
                          checkTree_sound shardCert38) (
                          checkTree_sound shardCert39)) (
                        checkTree_sound shardCert40)) (
                      checkTree_sound shardCert41)) (
                    boxSound_split 0 (bl := ⟨2176, 2296, 2217, 2656, 1634, 1720, 852, 1366⟩) (br := ⟨2296, 2416, 2217, 2656, 1634, 1720, 852, 1366⟩) (by decide +kernel) (
                      boxSound_split 2 (bl := ⟨2176, 2296, 2337, 2656, 1634, 1677, 972, 1366⟩) (br := ⟨2176, 2296, 2337, 2656, 1677, 1720, 972, 1366⟩) (by decide +kernel) (
                        boxSound_split 1 (bl := ⟨2176, 2296, 2337, 2496, 1634, 1677, 972, 1366⟩) (br := ⟨2176, 2296, 2496, 2656, 1634, 1677, 972, 1366⟩) (by decide +kernel) (
                          checkTree_sound shardCert42) (
                          checkTree_sound shardCert43)) (
                        checkTree_sound shardCert44)) (
                      boxSound_split 1 (bl := ⟨2296, 2416, 2296, 2476, 1634, 1720, 852, 1366⟩) (br := ⟨2296, 2416, 2476, 2656, 1634, 1720, 852, 1366⟩) (by decide +kernel) (
                        boxSound_split 3 (bl := ⟨2296, 2416, 2296, 2476, 1634, 1720, 852, 1109⟩) (br := ⟨2296, 2416, 2296, 2476, 1634, 1720, 1109, 1366⟩) (by decide +kernel) (
                          checkTree_sound shardCert45) (
                          boxSound_split 1 (bl := ⟨2296, 2416, 2296, 2386, 1634, 1720, 1109, 1366⟩) (br := ⟨2296, 2416, 2386, 2476, 1634, 1720, 1109, 1366⟩) (by decide +kernel) (
                            checkTree_sound shardCert46) (
                            checkTree_sound shardCert47))) (
                        checkTree_sound shardCert48)))) (
                  checkTree_sound shardCert49)) (
                checkTree_sound shardCert50)) (
              boxSound_split 2 (bl := ⟨2416, 2656, 2416, 3136, 1549, 1780, 442, 1366⟩) (br := ⟨2416, 2656, 2416, 3136, 1780, 2011, 442, 1366⟩) (by decide +kernel) (
                checkTree_sound shardCert51) (
                checkTree_sound shardCert52)))) (
          checkTree_sound shardCert53)) (
        checkTree_sound shardCert54)) (
      checkTree_sound shardCert55))

end EdgeCert
end Lieb
