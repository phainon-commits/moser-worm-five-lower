import LastFanCached
import RootMembership

open WormCoverage MoserWorm Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace MoserWorm.GlobalStrict.Four.Ordinary
open LastRect

def book (b : Raw) : Box := List.ofFn b

theorem fromBook (b : Raw) (p : Placement)
    (h : inBox nativeReal (FifthStrict.nativeCoord p) 0 (book b)) : InRaw b p := by
  intro i
  fin_cases i <;>
    simp [book,List.ofFn_succ,inBox,Ok,raw,coords,FifthStrict.nativeCoord,
      nativeReal,nativeScale,LastRect.scale,Rat.cast_div] at h ⊢ <;> tauto

theorem singletonCut {p : Placement} {b : Raw}
    (h : holdsSome nativeReal (FifthStrict.nativeCoord p) #[book b]) : InRaw b p := by
  obtain ⟨i,c,hi,hc⟩ := h
  have he : c=book b := by
    cases i with
    | zero => simpa using hi.symm
    | succ i => simp at hi
  rw [he] at hc
  exact fromBook b p hc

theorem area_le_five (p : Placement) (w : ℂ ≃ᵢ ℂ) :
    placementArea p ≤ FifthStrict.normArea5 p w := by
  have hf : IsCompact (FifthStrict.normHull5 p w) :=
    ((placedVertices_finite p).union ((List.finite_toSet FifthStrict.wormVertices).image w)).isCompact_convexHull ℝ
  exact ENNReal.toReal_mono hf.measure_lt_top.ne
    (measure_mono (convexHull_mono Set.subset_union_left))

end MoserWorm.GlobalStrict.Four.Ordinary

