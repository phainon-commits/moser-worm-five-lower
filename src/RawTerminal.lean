import RawRows
import Mathlib.Tactic.IntervalCases

namespace FifthRawTerminal

/-- A real pose satisfying the raw support inequalities selected by the
    actual outer-cap certificate cannot exist in any of the eight charts. -/
theorem terminal_0 (hand quarter : Nat) (t tx ty : ℝ)
    (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : ∀ j, FifthCharts.hand_0 j = hand → FifthCharts.quarter_0 j = quarter →
      FifthRaw.support_0 j t tx ty) : False := by
  apply FifthCharts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hqj
  have hjbound : j < 42 := by
    by_contra hn
    have hout : FifthCharts.hand_0 j = 99 := by
      unfold FifthCharts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact FifthRaw.row_0_0 t tx ty (hs 0 hj hqj)
  case «1» => exact FifthRaw.row_0_1 t tx ty (hs 1 hj hqj)
  case «2» => exact FifthRaw.row_0_2 t tx ty (hs 2 hj hqj)
  case «3» => exact FifthRaw.row_0_3 t tx ty (hs 3 hj hqj)
  case «4» => exact FifthRaw.row_0_4 t tx ty (hs 4 hj hqj)
  case «5» => exact FifthRaw.row_0_5 t tx ty (hs 5 hj hqj)
  case «6» => exact FifthRaw.row_0_6 t tx ty (hs 6 hj hqj)
  case «7» => exact FifthRaw.row_0_7 t tx ty (hs 7 hj hqj)
  case «8» => exact FifthRaw.row_0_8 t tx ty (hs 8 hj hqj)
  case «9» => exact FifthRaw.row_0_9 t tx ty (hs 9 hj hqj)
  case «10» => exact FifthRaw.row_0_10 t tx ty (hs 10 hj hqj)
  case «11» => exact FifthRaw.row_0_11 t tx ty (hs 11 hj hqj)
  case «12» => exact FifthRaw.row_0_12 t tx ty (hs 12 hj hqj)
  case «13» => exact FifthRaw.row_0_13 t tx ty (hs 13 hj hqj)
  case «14» => exact FifthRaw.row_0_14 t tx ty (hs 14 hj hqj)
  case «15» => exact FifthRaw.row_0_15 t tx ty (hs 15 hj hqj)
  case «16» => exact FifthRaw.row_0_16 t tx ty (hs 16 hj hqj)
  case «17» => exact FifthRaw.row_0_17 t tx ty (hs 17 hj hqj)
  case «18» => exact FifthRaw.row_0_18 t tx ty (hs 18 hj hqj)
  case «19» => exact FifthRaw.row_0_19 t tx ty (hs 19 hj hqj)
  case «20» => exact FifthRaw.row_0_20 t tx ty (hs 20 hj hqj)
  case «21» => exact FifthRaw.row_0_21 t tx ty (hs 21 hj hqj)
  case «22» => exact FifthRaw.row_0_22 t tx ty (hs 22 hj hqj)
  case «23» => exact FifthRaw.row_0_23 t tx ty (hs 23 hj hqj)
  case «24» => exact FifthRaw.row_0_24 t tx ty (hs 24 hj hqj)
  case «25» => exact FifthRaw.row_0_25 t tx ty (hs 25 hj hqj)
  case «26» => exact FifthRaw.row_0_26 t tx ty (hs 26 hj hqj)
  case «27» => exact FifthRaw.row_0_27 t tx ty (hs 27 hj hqj)
  case «28» => exact FifthRaw.row_0_28 t tx ty (hs 28 hj hqj)
  case «29» => exact FifthRaw.row_0_29 t tx ty (hs 29 hj hqj)
  case «30» => exact FifthRaw.row_0_30 t tx ty (hs 30 hj hqj)
  case «31» => exact FifthRaw.row_0_31 t tx ty (hs 31 hj hqj)
  case «32» => exact FifthRaw.row_0_32 t tx ty (hs 32 hj hqj)
  case «33» => exact FifthRaw.row_0_33 t tx ty (hs 33 hj hqj)
  case «34» => exact FifthRaw.row_0_34 t tx ty (hs 34 hj hqj)
  case «35» => exact FifthRaw.row_0_35 t tx ty (hs 35 hj hqj)
  case «36» => exact FifthRaw.row_0_36 t tx ty (hs 36 hj hqj)
  case «37» => exact FifthRaw.row_0_37 t tx ty (hs 37 hj hqj)
  case «38» => exact FifthRaw.row_0_38 t tx ty (hs 38 hj hqj)
  case «39» => exact FifthRaw.row_0_39 t tx ty (hs 39 hj hqj)
  case «40» => exact FifthRaw.row_0_40 t tx ty (hs 40 hj hqj)
  case «41» => exact FifthRaw.row_0_41 t tx ty (hs 41 hj hqj)

/-- The corresponding actual terminal has no supported pose in any chart. -/
theorem terminal_1 (hand quarter : Nat) (t tx ty : ℝ)
    (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : ∀ j, FifthCharts.hand_1 j = hand → FifthCharts.quarter_1 j = quarter →
      FifthRaw.support_1 j t tx ty) : False := by
  apply FifthCharts.terminal_1 hand quarter t hh hq ht0 ht1
  intro j hj hqj
  have hjbound : j < 39 := by
    by_contra hn
    have hout : FifthCharts.hand_1 j = 99 := by
      unfold FifthCharts.hand_1
      split <;> omega
    omega
  interval_cases j
  case «0» => exact FifthRaw.row_1_0 t tx ty (hs 0 hj hqj)
  case «1» => exact FifthRaw.row_1_1 t tx ty (hs 1 hj hqj)
  case «2» => exact FifthRaw.row_1_2 t tx ty (hs 2 hj hqj)
  case «3» => exact FifthRaw.row_1_3 t tx ty (hs 3 hj hqj)
  case «4» => exact FifthRaw.row_1_4 t tx ty (hs 4 hj hqj)
  case «5» => exact FifthRaw.row_1_5 t tx ty (hs 5 hj hqj)
  case «6» => exact FifthRaw.row_1_6 t tx ty (hs 6 hj hqj)
  case «7» => exact FifthRaw.row_1_7 t tx ty (hs 7 hj hqj)
  case «8» => exact FifthRaw.row_1_8 t tx ty (hs 8 hj hqj)
  case «9» => exact FifthRaw.row_1_9 t tx ty (hs 9 hj hqj)
  case «10» => exact FifthRaw.row_1_10 t tx ty (hs 10 hj hqj)
  case «11» => exact FifthRaw.row_1_11 t tx ty (hs 11 hj hqj)
  case «12» => exact FifthRaw.row_1_12 t tx ty (hs 12 hj hqj)
  case «13» => exact FifthRaw.row_1_13 t tx ty (hs 13 hj hqj)
  case «14» => exact FifthRaw.row_1_14 t tx ty (hs 14 hj hqj)
  case «15» => exact FifthRaw.row_1_15 t tx ty (hs 15 hj hqj)
  case «16» => exact FifthRaw.row_1_16 t tx ty (hs 16 hj hqj)
  case «17» => exact FifthRaw.row_1_17 t tx ty (hs 17 hj hqj)
  case «18» => exact FifthRaw.row_1_18 t tx ty (hs 18 hj hqj)
  case «19» => exact FifthRaw.row_1_19 t tx ty (hs 19 hj hqj)
  case «20» => exact FifthRaw.row_1_20 t tx ty (hs 20 hj hqj)
  case «21» => exact FifthRaw.row_1_21 t tx ty (hs 21 hj hqj)
  case «22» => exact FifthRaw.row_1_22 t tx ty (hs 22 hj hqj)
  case «23» => exact FifthRaw.row_1_23 t tx ty (hs 23 hj hqj)
  case «24» => exact FifthRaw.row_1_24 t tx ty (hs 24 hj hqj)
  case «25» => exact FifthRaw.row_1_25 t tx ty (hs 25 hj hqj)
  case «26» => exact FifthRaw.row_1_26 t tx ty (hs 26 hj hqj)
  case «27» => exact FifthRaw.row_1_27 t tx ty (hs 27 hj hqj)
  case «28» => exact FifthRaw.row_1_28 t tx ty (hs 28 hj hqj)
  case «29» => exact FifthRaw.row_1_29 t tx ty (hs 29 hj hqj)
  case «30» => exact FifthRaw.row_1_30 t tx ty (hs 30 hj hqj)
  case «31» => exact FifthRaw.row_1_31 t tx ty (hs 31 hj hqj)
  case «32» => exact FifthRaw.row_1_32 t tx ty (hs 32 hj hqj)
  case «33» => exact FifthRaw.row_1_33 t tx ty (hs 33 hj hqj)
  case «34» => exact FifthRaw.row_1_34 t tx ty (hs 34 hj hqj)
  case «35» => exact FifthRaw.row_1_35 t tx ty (hs 35 hj hqj)
  case «36» => exact FifthRaw.row_1_36 t tx ty (hs 36 hj hqj)
  case «37» => exact FifthRaw.row_1_37 t tx ty (hs 37 hj hqj)
  case «38» => exact FifthRaw.row_1_38 t tx ty (hs 38 hj hqj)
/-- The corresponding actual terminal has no supported pose in any chart. -/
theorem terminal_2 (hand quarter : Nat) (t tx ty : ℝ)
    (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : ∀ j, FifthCharts.hand_2 j = hand → FifthCharts.quarter_2 j = quarter →
      FifthRaw.support_2 j t tx ty) : False := by
  apply FifthCharts.terminal_2 hand quarter t hh hq ht0 ht1
  intro j hj hqj
  have hjbound : j < 39 := by
    by_contra hn
    have hout : FifthCharts.hand_2 j = 99 := by
      unfold FifthCharts.hand_2
      split <;> omega
    omega
  interval_cases j
  case «0» => exact FifthRaw.row_2_0 t tx ty (hs 0 hj hqj)
  case «1» => exact FifthRaw.row_2_1 t tx ty (hs 1 hj hqj)
  case «2» => exact FifthRaw.row_2_2 t tx ty (hs 2 hj hqj)
  case «3» => exact FifthRaw.row_2_3 t tx ty (hs 3 hj hqj)
  case «4» => exact FifthRaw.row_2_4 t tx ty (hs 4 hj hqj)
  case «5» => exact FifthRaw.row_2_5 t tx ty (hs 5 hj hqj)
  case «6» => exact FifthRaw.row_2_6 t tx ty (hs 6 hj hqj)
  case «7» => exact FifthRaw.row_2_7 t tx ty (hs 7 hj hqj)
  case «8» => exact FifthRaw.row_2_8 t tx ty (hs 8 hj hqj)
  case «9» => exact FifthRaw.row_2_9 t tx ty (hs 9 hj hqj)
  case «10» => exact FifthRaw.row_2_10 t tx ty (hs 10 hj hqj)
  case «11» => exact FifthRaw.row_2_11 t tx ty (hs 11 hj hqj)
  case «12» => exact FifthRaw.row_2_12 t tx ty (hs 12 hj hqj)
  case «13» => exact FifthRaw.row_2_13 t tx ty (hs 13 hj hqj)
  case «14» => exact FifthRaw.row_2_14 t tx ty (hs 14 hj hqj)
  case «15» => exact FifthRaw.row_2_15 t tx ty (hs 15 hj hqj)
  case «16» => exact FifthRaw.row_2_16 t tx ty (hs 16 hj hqj)
  case «17» => exact FifthRaw.row_2_17 t tx ty (hs 17 hj hqj)
  case «18» => exact FifthRaw.row_2_18 t tx ty (hs 18 hj hqj)
  case «19» => exact FifthRaw.row_2_19 t tx ty (hs 19 hj hqj)
  case «20» => exact FifthRaw.row_2_20 t tx ty (hs 20 hj hqj)
  case «21» => exact FifthRaw.row_2_21 t tx ty (hs 21 hj hqj)
  case «22» => exact FifthRaw.row_2_22 t tx ty (hs 22 hj hqj)
  case «23» => exact FifthRaw.row_2_23 t tx ty (hs 23 hj hqj)
  case «24» => exact FifthRaw.row_2_24 t tx ty (hs 24 hj hqj)
  case «25» => exact FifthRaw.row_2_25 t tx ty (hs 25 hj hqj)
  case «26» => exact FifthRaw.row_2_26 t tx ty (hs 26 hj hqj)
  case «27» => exact FifthRaw.row_2_27 t tx ty (hs 27 hj hqj)
  case «28» => exact FifthRaw.row_2_28 t tx ty (hs 28 hj hqj)
  case «29» => exact FifthRaw.row_2_29 t tx ty (hs 29 hj hqj)
  case «30» => exact FifthRaw.row_2_30 t tx ty (hs 30 hj hqj)
  case «31» => exact FifthRaw.row_2_31 t tx ty (hs 31 hj hqj)
  case «32» => exact FifthRaw.row_2_32 t tx ty (hs 32 hj hqj)
  case «33» => exact FifthRaw.row_2_33 t tx ty (hs 33 hj hqj)
  case «34» => exact FifthRaw.row_2_34 t tx ty (hs 34 hj hqj)
  case «35» => exact FifthRaw.row_2_35 t tx ty (hs 35 hj hqj)
  case «36» => exact FifthRaw.row_2_36 t tx ty (hs 36 hj hqj)
  case «37» => exact FifthRaw.row_2_37 t tx ty (hs 37 hj hqj)
  case «38» => exact FifthRaw.row_2_38 t tx ty (hs 38 hj hqj)
#print axioms terminal_0
#print axioms terminal_1
#print axioms terminal_2
end FifthRawTerminal
