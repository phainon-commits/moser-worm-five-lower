import Mathlib.Data.Real.Basic
import Coverage.Core

namespace WormCoverage

def nativeScale : Nat := 72057594037927936

noncomputable def nativeReal (x : Int) : ℝ :=
  (x : ℝ) / (nativeScale : ℝ)

theorem nativeReal_mono {x y : Int} (h : x ≤ y) : nativeReal x ≤ nativeReal y :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (Nat.cast_nonneg nativeScale)

theorem validRows_sound_real
    (point : Nat → ℝ) (excluded : Prop) (rows : List Row)
    (checks : validRows rows = true)
    (allCuts : ∀ r ∈ rows, holdsSome nativeReal point r.cuts → excluded)
    (row : Row) (root : row ∈ rows) (placed : inBox nativeReal point 0 row.source) : excluded :=
  validRows_sound nativeReal nativeReal_mono le_trans le_total
    point excluded rows checks allCuts row root placed

end WormCoverage
