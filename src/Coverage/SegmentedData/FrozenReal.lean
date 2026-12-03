import Coverage.Real
import Coverage.SegmentedData.FrozenEquality
import Coverage.SegmentedData.FrozenFiveAreaOrdinary
import Coverage.SegmentedData.FrozenFiveAreaExceptional

namespace WormCoverage.GlobalData

def FrozenFiveAreaContains (point : Nat → ℝ) : Prop :=
  (∃ r ∈ FrozenFiveAreaOrdinary, inBox nativeReal point 0 r.source) ∨
  (∃ r ∈ FrozenFiveAreaExceptional, inBox nativeReal point 0 r.source)

theorem frozenEqualityExclusion
    (point : Nat → ℝ) (excluded : Prop)
    (cuts : ∀ r ∈ FrozenEquality, holdsSome nativeReal point r.cuts → excluded)
    (row : Row) (listed : row ∈ FrozenEquality)
    (inside : inBox nativeReal point 0 row.source) : excluded :=
  validRows_sound_real point excluded FrozenEquality FrozenEquality_valid cuts row listed inside

theorem frozenFiveAreaExclusion (point : Nat → ℝ) (excluded : Prop)
    (hOrdinary : ∀ r ∈ FrozenFiveAreaOrdinary, holdsSome nativeReal point r.cuts → excluded)
    (hExceptional : ∀ r ∈ FrozenFiveAreaExceptional,
       ∀ c ∈ r.tree.proofBoxes, inBox nativeReal point 0 c → excluded)
    (inside : FrozenFiveAreaContains point) : excluded := by
  rcases inside with ⟨row, mem, placed⟩ | ⟨row, mem, placed⟩
  · exact validRows_sound_real point excluded FrozenFiveAreaOrdinary FrozenFiveAreaOrdinary_valid
      hOrdinary row mem placed
  · exact validInlineRows_sound nativeReal nativeReal_mono le_trans le_total point excluded
      FrozenFiveAreaExceptional FrozenFiveAreaExceptional_valid hExceptional row mem placed

#print axioms frozenEqualityExclusion
#print axioms frozenFiveAreaExclusion

end WormCoverage.GlobalData
