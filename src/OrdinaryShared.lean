import OrdinaryAreaBridge

open MoserWorm Set Complex WormCoverage FifthStrict
open FifthStrict.Inner
open MoserWorm.GlobalStrict.Four.LastRect
noncomputable section
namespace MoserWorm.GlobalStrict.Four.Ordinary

theorem insideFromSamples {b : Raw} {angles : Fin 3 → Angle} {r : Fin 13 → Rect}
    (checks : ∀ i, AngleCheck b (angles i) i)
    (encloses : ∀ j, Encloses (r (index j)) (output b angles j))
    (left : insideRect (r 0) ((-(1/2):ℂ)))
    (right : insideRect (r 1) (((1:ℂ)/2)))
    (p : Placement) (hp : InRaw b p) (j : Fin 13) :
    insideRect (r j) (labeledVertex p j) := by
  by_cases h0 : j=0
  · subst j
    exact left
  by_cases h1 : j=1
  · subst j
    exact right
  have e : ∃ i : Fin 11, index i=j := by
    have n0 : j.val ≠ 0 := fun e => h0 (Fin.ext e)
    have n1 : j.val ≠ 1 := fun e => h1 (Fin.ext e)
    refine ⟨⟨j.val-2,by omega⟩, Fin.ext ?_⟩
    change j.val-2+2=j.val
    omega
  obtain ⟨i,rfl⟩ := e
  exact inside_of_encloses (encloses i) (output_sound p hp checks i)

theorem excludesAtSixTwentyFifths {b : Raw} {r : Row}
    (hcut : r.cuts = #[book b])
    (harea : ∀ p, InRaw b p → (6/25:ℝ) ≤ placementArea p)
    (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hm : holdsSome nativeReal (nativeCoord p) r.cuts) : U4 < normArea5 p w := by
  rw [hcut] at hm
  exact (show U4 < (6/25:ℝ) by norm_num [U4,U4Q]).trans_le
    ((harea p (singletonCut hm)).trans (area_le_five p w))

end MoserWorm.GlobalStrict.Four.Ordinary

