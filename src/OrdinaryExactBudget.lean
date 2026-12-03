import OrdinaryShared

open MoserWorm Set Complex WormCoverage FifthStrict
open MoserWorm.GlobalStrict.Four.LastRect
noncomputable section
namespace MoserWorm.GlobalStrict.Four.Ordinary

theorem excludesOfStrictArea {b : Raw} {r : Row}
    (hcut : r.cuts = #[book b])
    (harea : ∀ p, InRaw b p → U4 < placementArea p)
    (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hm : holdsSome nativeReal (nativeCoord p) r.cuts) : U4 < normArea5 p w := by
  rw [hcut] at hm
  exact (harea p (singletonCut hm)).trans_le (area_le_five p w)

end MoserWorm.GlobalStrict.Four.Ordinary

