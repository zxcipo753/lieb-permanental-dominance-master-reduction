module

public import LiebMasterReductionLean.ClockTailPoint

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Far
open Panels
theorem low_valid : low.Valid := by
  refine ⟨by norm_num [low],fun Y hY => ⟨?_,?_,?_,?_⟩⟩
  · have hh := point_correct (w:=⟨3708311877264,1041805768688⟩) (a:=⟨782500000000,1007693864222⟩)
      (k:=4000000000000) (b:=-4354300000000) (by decide +kernel) hY
    norm_num [low,val,unit] at hh ⊢
    exact hh
  · have hh := point_correct (w:=⟨8103418895724,1067568827368⟩) (a:=⟨782500000000,1007693864222⟩)
      (k:=6440000000000) (b:=-9112200000000) (by decide +kernel) hY
    norm_num [low,val,unit] at hh ⊢
    exact hh
  · have hh := point_correct (w:=⟨22324888811468,1101918985416⟩) (a:=⟨782500000000,1007693864222⟩)
      (k:=12080000000000) (b:=-23170100000000) (by decide +kernel) hY
    norm_num [low,val,unit] at hh ⊢
    exact hh
  · have hh := point_correct (w:=⟨71688029914175,1142832829647⟩) (a:=⟨782500000000,1007693864222⟩)
      (k:=27100000000000) (b:=-65900100000000) (by decide +kernel) hY
    norm_num [low,val,unit] at hh ⊢
    exact hh

theorem high_valid : high.Valid := by
  refine ⟨by norm_num [high],fun Y hY => ⟨?_,?_,?_,?_⟩⟩
  · have hh := point_correct (w:=⟨5491884571824,1054669274022⟩) (a:=⟨1000000000000,1000000000000⟩)
      (k:=4000000000000) (b:=-5361700000000) (by decide +kernel) hY
    norm_num [high,val,unit] at hh ⊢
    exact hh
  · have hh := point_correct (w:=⟨12174769808128,1081236377194⟩) (a:=⟨1000000000000,1000000000000⟩)
      (k:=6440000000000) (b:=-12299200000000) (by decide +kernel) hY
    norm_num [high,val,unit] at hh ⊢
    exact hh
  · have hh := point_correct (w:=⟨32255367041595,1114663581815⟩) (a:=⟨1000000000000,1000000000000⟩)
      (k:=12080000000000) (b:=-31365300000000) (by decide +kernel) hY
    norm_num [high,val,unit] at hh ⊢
    exact hh
  · have hh := point_correct (w:=⟨99961148868541,1154767961867⟩) (a:=⟨1000000000000,1000000000000⟩)
      (k:=27100000000000) (b:=-87249100000000) (by decide +kernel) hY
    norm_num [high,val,unit] at hh ⊢
    exact hh

end Far

end Clock
end Lieb
