module

public import LiebMasterReductionLean.LowCoverCert0
public import LiebMasterReductionLean.LowCoverCert1
public import LiebMasterReductionLean.LowCoverCert2
public import LiebMasterReductionLean.LowCoverCert3
public import LiebMasterReductionLean.LowCoverCert4
public import LiebMasterReductionLean.LowCoverCert5

@[expose] public section
noncomputable section
namespace Lieb
namespace Low
namespace Cert
open Fixed

private theorem covered_cutT {b : Box} {mid : ℤ}
    (h1 : Box.Covered Ufn { b with T := mid }) (h2 : Box.Covered Ufn { b with t := mid }) :
    Box.Covered Ufn b := by
  intro t' x' y' B' hdom hin
  rcases le_total t' (val mid) with hle | hge
  · exact h1 t' x' y' B' hdom ⟨hin.1, hle, hin.2.2⟩
  · exact h2 t' x' y' B' hdom ⟨hge, hin.2.1, hin.2.2⟩

private theorem covered_cutX {b : Box} {mid : ℤ}
    (h1 : Box.Covered Ufn { b with X := mid }) (h2 : Box.Covered Ufn { b with x := mid }) :
    Box.Covered Ufn b := by
  intro t' x' y' B' hdom hin
  rcases le_total x' (val mid) with hle | hge
  · exact h1 t' x' y' B' hdom ⟨hin.1, hin.2.1, hin.2.2.1, hle, hin.2.2.2.2⟩
  · exact h2 t' x' y' B' hdom ⟨hin.1, hin.2.1, hge, hin.2.2.2.1, hin.2.2.2.2⟩

private theorem covered_cutY {b : Box} {mid : ℤ}
    (h1 : Box.Covered Ufn { b with Y := mid }) (h2 : Box.Covered Ufn { b with y := mid }) :
    Box.Covered Ufn b := by
  intro t' x' y' B' hdom hin
  rcases le_total y' (val mid) with hle | hge
  · exact h1 t' x' y' B' hdom ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hle⟩
  · exact h2 t' x' y' B' hdom ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hge, hin.2.2.2.2.2⟩

theorem root_covered : Box.Covered Ufn ⟨0, 400000000000, 0, 490000000000, 0, 490000000000⟩ :=
  (covered_cutT (mid := 170000000000)
  (covered_cutX (mid := 25000000000)
   (covered_cutY (mid := 25000000000)
    (covered_cutX (mid := 12500000000)
     chunk_0
     chunk_1)
    chunk_2)
   (covered_cutX (mid := 60000000000)
    chunk_3
    chunk_4))
  (covered_cutT (mid := 285000000000)
   (covered_cutX (mid := 31100000000)
    (covered_cutY (mid := 31100000000)
     chunk_5
     (covered_cutY (mid := 76100000000)
      chunk_6
      (covered_cutY (mid := 131100000000)
       chunk_7
       (covered_cutY (mid := 191100000000)
        chunk_8
        (covered_cutY (mid := 256100000000)
         chunk_9
         chunk_10)))))
    (covered_cutY (mid := 25000000000)
     chunk_11
     (covered_cutX (mid := 76100000000)
      (covered_cutY (mid := 60000000000)
       chunk_12
       (covered_cutY (mid := 105000000000)
        chunk_13
        (covered_cutY (mid := 160000000000)
         chunk_14
         (covered_cutY (mid := 220000000000)
          chunk_15
          chunk_16))))
      (covered_cutY (mid := 60000000000)
       chunk_17
       (covered_cutY (mid := 105000000000)
        chunk_18
        (covered_cutX (mid := 131100000000)
         (covered_cutY (mid := 160000000000)
          chunk_19
          chunk_20)
         (covered_cutY (mid := 160000000000)
          chunk_21
          (covered_cutX (mid := 191100000000)
           chunk_22
           chunk_23))))))))
   (covered_cutT (mid := 342500000000)
    (covered_cutX (mid := 25000000000)
     (covered_cutY (mid := 23775000000)
      chunk_24
      (covered_cutY (mid := 78775000000)
       (covered_cutY (mid := 25000000000)
        chunk_25
        chunk_26)
       (covered_cutY (mid := 138775000000)
        (covered_cutT (mid := 313750000000)
         (covered_cutY (mid := 105000000000)
          chunk_27
          (covered_cutX (mid := 23775000000)
           chunk_28
           chunk_29))
         (covered_cutY (mid := 121560937500)
          chunk_30
          chunk_31))
        (covered_cutY (mid := 203775000000)
         (covered_cutT (mid := 313750000000)
          (covered_cutY (mid := 160000000000)
           chunk_32
           (covered_cutX (mid := 23775000000)
            chunk_33
            chunk_34))
          (covered_cutY (mid := 186560937500)
           (covered_cutY (mid := 160000000000)
            (covered_cutX (mid := 6560937500)
             (covered_cutT (mid := 328125000000)
              chunk_35
              chunk_36)
             chunk_37)
            (covered_cutX (mid := 6560937500)
             (covered_cutT (mid := 328125000000)
              chunk_38
              chunk_39)
             chunk_40))
           chunk_41))
         (covered_cutY (mid := 268775000000)
          (covered_cutT (mid := 313750000000)
           chunk_42
           (covered_cutY (mid := 251560937500)
            (covered_cutY (mid := 220000000000)
             chunk_43
             chunk_44)
            chunk_45))
          (covered_cutY (mid := 338775000000)
           (covered_cutT (mid := 313750000000)
            chunk_46
            (covered_cutY (mid := 321560937500)
             chunk_47
             chunk_48))
           chunk_49))))))
     (covered_cutY (mid := 23775000000)
      chunk_50
      (covered_cutY (mid := 78775000000)
       (covered_cutX (mid := 78775000000)
        (covered_cutT (mid := 313750000000)
         chunk_51
         (covered_cutY (mid := 61560937500)
          chunk_52
          chunk_53))
        chunk_54)
       (covered_cutX (mid := 78775000000)
        (covered_cutY (mid := 138775000000)
         (covered_cutT (mid := 313750000000)
          chunk_55
          (covered_cutY (mid := 121560937500)
           (covered_cutX (mid := 61560937500)
            (covered_cutX (mid := 60000000000)
             chunk_56
             chunk_57)
            chunk_58)
           chunk_59))
         (covered_cutY (mid := 203775000000)
          chunk_60
          (covered_cutY (mid := 268775000000)
           chunk_61
           chunk_62)))
        (covered_cutX (mid := 138775000000)
         (covered_cutY (mid := 138775000000)
          chunk_63
          chunk_64)
         (covered_cutY (mid := 105000000000)
          chunk_65
          (covered_cutY (mid := 160000000000)
           chunk_66
           chunk_67)))))))
    (covered_cutT (mid := 371250000000)
     (covered_cutX (mid := 42693750000)
      (covered_cutY (mid := 42693750000)
       chunk_68
       (covered_cutY (mid := 102693750000)
        (covered_cutY (mid := 60000000000)
         chunk_69
         (covered_cutX (mid := 25000000000)
          chunk_70
          chunk_71))
        (covered_cutY (mid := 167693750000)
         (covered_cutY (mid := 105000000000)
          chunk_72
          (covered_cutY (mid := 160000000000)
           (covered_cutX (mid := 25000000000)
            (covered_cutX (mid := 12500000000)
             (covered_cutY (mid := 132500000000)
              chunk_73
              (covered_cutT (mid := 356875000000)
               chunk_74
               chunk_75))
             chunk_76)
            chunk_77)
           chunk_78))
         (covered_cutY (mid := 232693750000)
          chunk_79
          chunk_80))))
      (covered_cutY (mid := 25000000000)
       chunk_81
       (covered_cutX (mid := 102693750000)
        (covered_cutY (mid := 60000000000)
         chunk_82
         (covered_cutY (mid := 105000000000)
          chunk_83
          chunk_84))
        chunk_85)))
     (covered_cutT (mid := 385625000000)
      (covered_cutX (mid := 25000000000)
       (covered_cutY (mid := 22173437500)
        chunk_86
        (covered_cutY (mid := 25000000000)
         chunk_87
         (covered_cutY (mid := 60000000000)
          chunk_88
          (covered_cutY (mid := 82173437500)
           chunk_89
           (covered_cutY (mid := 147173437500)
            chunk_90
            chunk_91)))))
       (covered_cutY (mid := 22173437500)
        chunk_92
        (covered_cutY (mid := 82173437500)
         chunk_93
         chunk_94)))
      (covered_cutT (mid := 392812500000)
       (covered_cutX (mid := 25000000000)
        chunk_95
        (covered_cutY (mid := 11293359375)
         chunk_96
         (covered_cutY (mid := 71293359375)
          chunk_97
          chunk_98)))
       (covered_cutX (mid := 25000000000)
        chunk_99
        (covered_cutY (mid := 5698339844)
         chunk_100
         (covered_cutY (mid := 65698339844)
          chunk_101
          chunk_102)))))))))

/-- Master B.2 spectral cover theorem: every point in `EdgeDomain` has a strict edge win! -/
theorem edge_win_all {t' x' y' B' : ℝ} (hdom : EdgeDomain t' x' y' B') :
    EdgeWin Ufn t' x' y' B' := by
  apply root_covered t' x' y' B' hdom
  have h0 : val 0 = 0 := by simp [val]
  have hZ : val Z0_int = 4 / 10 := val_Z0
  have hE : val E0_int = 49 / 100 := val_E0
  have hZ' : val 400000000000 = 4 / 10 := hZ
  have hE' : val 490000000000 = 49 / 100 := hE
  refine ⟨by linarith [hdom.1, h0], by linarith [hdom.2.1, hZ'],
    by linarith [hdom.2.2.1, h0], by nlinarith [hdom.2.2.2.2.1, hE'],
    by linarith [hdom.2.2.1, hdom.2.2.2.1, h0], by nlinarith [hdom.2.2.2.2.2.1, hE']⟩

end Cert
end Low
end Lieb
