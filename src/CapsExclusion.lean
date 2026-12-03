import CapRows0
import CapRows1
import CapRows2
import CapsContainer
namespace FifthCapsExclusion
open FifthStrict FifthStrict.CircleChart FifthCapRows FifthCapsContainer
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem no_pose_0 (H : Set ℂ) (g : ℂ ≃ᵢ ℂ) (hc : Convex ℝ H) (hv : ∀ z ∈ wormVertices, g z ∈ H) (hcap : containerCaps ids_0 H) : False := by
  obtain ⟨hand,k,t,b,t0,t1,hg⟩ := all_rigid_motions g
  let h : Fin 2 := ⟨if hand then 1 else 0,by cases hand <;> decide⟩
  have hh : (decide (h.val=1)) = hand := by cases hand <;> simp [h]
  have hg' : ∀ z, g z = unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) z) + b := by simpa [hh] using hg
  let B := unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b
  have caph : caps ids_0 h k t (10000000*B.re) (10000000*B.im) := by
    simpa [B] using caps_from_container ids_0 H g h k t b hc hv hcap hg'
  apply FifthRawTerminal.terminal_0 h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (FifthCharts.hand_0 j) (FifthCharts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 42 := by
    by_contra hn
    have hout : FifthCharts.hand_0 j = 99 := by
      unfold FifthCharts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «29» => exact row_0_29 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «30» => exact row_0_30 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «31» => exact row_0_31 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «32» => exact row_0_32 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «33» => exact row_0_33 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «34» => exact row_0_34 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «35» => exact row_0_35 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «36» => exact row_0_36 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «37» => exact row_0_37 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «38» => exact row_0_38 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «39» => exact row_0_39 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «40» => exact row_0_40 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
  case «41» => exact row_0_41 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_0,FifthCharts.quarter_0] using hrow)
theorem no_pose_1 (H : Set ℂ) (g : ℂ ≃ᵢ ℂ) (hc : Convex ℝ H) (hv : ∀ z ∈ wormVertices, g z ∈ H) (hcap : containerCaps ids_1 H) : False := by
  obtain ⟨hand,k,t,b,t0,t1,hg⟩ := all_rigid_motions g
  let h : Fin 2 := ⟨if hand then 1 else 0,by cases hand <;> decide⟩
  have hh : (decide (h.val=1)) = hand := by cases hand <;> simp [h]
  have hg' : ∀ z, g z = unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) z) + b := by simpa [hh] using hg
  let B := unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b
  have caph : caps ids_1 h k t (10000000*B.re) (10000000*B.im) := by
    simpa [B] using caps_from_container ids_1 H g h k t b hc hv hcap hg'
  apply FifthRawTerminal.terminal_1 h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_1 (FifthCharts.hand_1 j) (FifthCharts.quarter_1 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 39 := by
    by_contra hn
    have hout : FifthCharts.hand_1 j = 99 := by
      unfold FifthCharts.hand_1
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_1_0 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «1» => exact row_1_1 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «2» => exact row_1_2 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «3» => exact row_1_3 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «4» => exact row_1_4 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «5» => exact row_1_5 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «6» => exact row_1_6 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «7» => exact row_1_7 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «8» => exact row_1_8 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «9» => exact row_1_9 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «10» => exact row_1_10 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «11» => exact row_1_11 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «12» => exact row_1_12 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «13» => exact row_1_13 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «14» => exact row_1_14 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «15» => exact row_1_15 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «16» => exact row_1_16 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «17» => exact row_1_17 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «18» => exact row_1_18 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «19» => exact row_1_19 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «20» => exact row_1_20 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «21» => exact row_1_21 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «22» => exact row_1_22 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «23» => exact row_1_23 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «24» => exact row_1_24 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «25» => exact row_1_25 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «26» => exact row_1_26 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «27» => exact row_1_27 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «28» => exact row_1_28 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «29» => exact row_1_29 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «30» => exact row_1_30 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «31» => exact row_1_31 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «32» => exact row_1_32 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «33» => exact row_1_33 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «34» => exact row_1_34 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «35» => exact row_1_35 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «36» => exact row_1_36 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «37» => exact row_1_37 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
  case «38» => exact row_1_38 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_1,FifthCharts.quarter_1] using hrow)
theorem no_pose_2 (H : Set ℂ) (g : ℂ ≃ᵢ ℂ) (hc : Convex ℝ H) (hv : ∀ z ∈ wormVertices, g z ∈ H) (hcap : containerCaps ids_2 H) : False := by
  obtain ⟨hand,k,t,b,t0,t1,hg⟩ := all_rigid_motions g
  let h : Fin 2 := ⟨if hand then 1 else 0,by cases hand <;> decide⟩
  have hh : (decide (h.val=1)) = hand := by cases hand <;> simp [h]
  have hg' : ∀ z, g z = unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) z) + b := by simpa [hh] using hg
  let B := unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b
  have caph : caps ids_2 h k t (10000000*B.re) (10000000*B.im) := by
    simpa [B] using caps_from_container ids_2 H g h k t b hc hv hcap hg'
  apply FifthRawTerminal.terminal_2 h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_2 (FifthCharts.hand_2 j) (FifthCharts.quarter_2 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 39 := by
    by_contra hn
    have hout : FifthCharts.hand_2 j = 99 := by
      unfold FifthCharts.hand_2
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_2_0 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «1» => exact row_2_1 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «2» => exact row_2_2 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «3» => exact row_2_3 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «4» => exact row_2_4 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «5» => exact row_2_5 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «6» => exact row_2_6 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «7» => exact row_2_7 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «8» => exact row_2_8 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «9» => exact row_2_9 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «10» => exact row_2_10 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «11» => exact row_2_11 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «12» => exact row_2_12 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «13» => exact row_2_13 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «14» => exact row_2_14 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «15» => exact row_2_15 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «16» => exact row_2_16 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «17» => exact row_2_17 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «18» => exact row_2_18 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «19» => exact row_2_19 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «20» => exact row_2_20 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «21» => exact row_2_21 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «22» => exact row_2_22 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «23» => exact row_2_23 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «24» => exact row_2_24 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «25» => exact row_2_25 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «26» => exact row_2_26 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «27» => exact row_2_27 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «28» => exact row_2_28 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «29» => exact row_2_29 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «30» => exact row_2_30 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «31» => exact row_2_31 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «32» => exact row_2_32 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «33» => exact row_2_33 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «34» => exact row_2_34 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «35» => exact row_2_35 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «36» => exact row_2_36 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «37» => exact row_2_37 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
  case «38» => exact row_2_38 t (10000000*B.re) (10000000*B.im) (by simpa [FifthCharts.hand_2,FifthCharts.quarter_2] using hrow)
end FifthCapsExclusion

