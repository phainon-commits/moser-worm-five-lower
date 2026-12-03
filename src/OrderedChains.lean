import StripArea
import ChainArithmetic

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- Sound geometry for two chains synchronized at common ordered abscissas.
No cross-chain height comparison is needed, including for tied abscissas. -/
theorem orderedChains_le_volume {d : Plane} (hd : d ≠ 0) (quad : QuadAreaSound)
    {K : Set Plane} (hK : Convex ℝ K) (n : ℕ) (p u : ℕ → Plane) (x : ℕ → ℝ)
    (hx : Monotone x) (h0 : p 0 = u 0) (hn : p n = u n)
    (hp : ∀ i ≤ n, p i ∈ K ∧ abscissa d (p i) = x i)
    (hu : ∀ i ≤ n, u i ∈ K ∧ abscissa d (u i) = x i) :
    ENNReal.ofReal (edgeArea n p - edgeArea n u) ≤ volume K := by
  rw [← sum_strip_edges n p u h0 hn]
  apply strips_le_volume quad (Finset.range n) hd hK x (fun i => x (i+1))
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hx (by omega))
    · exact Or.inr (hx (by omega))
  · intro i hi
    have h : i < n := Finset.mem_range.mp hi
    refine ⟨(hp i h.le).1, ?_, ?_⟩
    · rw [(hp i h.le).2]
    · exact (hp i h.le).2 ▸ hx (Nat.le_succ i)
  · intro i hi
    have h : i+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    refine ⟨(hp _ h).1, ?_, ?_⟩
    · rw [(hp _ h).2]
      exact hx (Nat.le_succ i)
    · rw [(hp _ h).2]
  · intro i hi
    have h : i < n := Finset.mem_range.mp hi
    refine ⟨(hu i h.le).1, ?_, ?_⟩
    · rw [(hu i h.le).2]
    · exact (hu i h.le).2 ▸ hx (Nat.le_succ i)
  · intro i hi
    have h : i+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    refine ⟨(hu _ h).1, ?_, ?_⟩
    · rw [(hu _ h).2]
      exact hx (Nat.le_succ i)
    · rw [(hu _ h).2]

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.orderedChains_le_volume

