import Dec03.TerminalAngleCapBlock035
import Dec03.IntegerCapBudget
open MoserWorm FifthStrict.IntegerCaps MeasureTheory
open scoped ENNReal
namespace FifthStrict.TerminalCoreBudget035
open TerminalAngleCapBlock035 (cases)
theorem accepted : cases.all provesCore = true := by decide +kernel
theorem obstructs (d : CutData) (h : d ∈ cases) (K : Set ℂ) (g : ℂ ≃ᵢ ℂ)
    (conv : Convex ℝ K) (worm : ∀ z ∈ wormVertices, g z ∈ K)
    (core : ∀ p ∈ d.core.toList, planeG p ∈ K)
    (upper : volume K ≤ ENNReal.ofReal gridBudget) : False :=
  from_core d ((List.all_eq_true.mp TerminalAngleCapBlock035.accepted) d h) ((List.all_eq_true.mp accepted) d h)
    K g conv worm core upper
#print axioms obstructs
end FifthStrict.TerminalCoreBudget035
