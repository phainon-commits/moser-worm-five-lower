import Simple270RawRows
import Mathlib.Tactic.IntervalCases
namespace Simple270Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Simple270Charts.hand_0 j = hand → Simple270Charts.quarter_0 j = quarter → Simple270Raw.support_0 j t tx ty) : False := by
  apply Simple270Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 32 := by
    by_contra hn
    have hout : Simple270Charts.hand_0 j = 99 := by
      unfold Simple270Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Simple270Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Simple270Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Simple270Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Simple270Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Simple270Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Simple270Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Simple270Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Simple270Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Simple270Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Simple270Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Simple270Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Simple270Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Simple270Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Simple270Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Simple270Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Simple270Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Simple270Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Simple270Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Simple270Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Simple270Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Simple270Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Simple270Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Simple270Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Simple270Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Simple270Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Simple270Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Simple270Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Simple270Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Simple270Raw.row_0_28 t tx ty (hs 28 hj hk)
  case «29» => exact Simple270Raw.row_0_29 t tx ty (hs 29 hj hk)
  case «30» => exact Simple270Raw.row_0_30 t tx ty (hs 30 hj hk)
  case «31» => exact Simple270Raw.row_0_31 t tx ty (hs 31 hj hk)
end Simple270Terminal
