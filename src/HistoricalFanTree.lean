import HistoricalFan

open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate WormCoverage
namespace FifthStrict.HistoricalFan

def aboveScreen (b : PlacementBox) (f : Leaf) : Bool :=
  admissible b f && decide (Historical.screenCutoff ≤ bound b f)

theorem at_leaf (b : PlacementBox) (f : Leaf) (ok : aboveScreen b f = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hb : b.Mem (placementCoordinates p)) :
    U4 < normArea5 p w := by
  simp only [aboveScreen, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨good,large⟩ := ok
  exact (Historical.screen_above_exact _ large).trans_le (high_five b f good p w hb)

theorem at_tree (b : PlacementBox) (tree : BoxTree 9 Leaf)
    (ok : BoxTree.check aboveScreen b tree = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hb : b.Mem (placementCoordinates p)) :
    U4 < normArea5 p w := by
  have h := BoxTree.check_sound aboveScreen
    (fun x => U4 < normArea5 (placementFromCoordinates x) w)
    (fun c f good x inside => at_leaf c f good (placementFromCoordinates x) w
      (by simpa only [placementCoordinates_fromCoordinates] using inside)) tree b ok
  simpa only [placementFromCoordinates_coordinates] using h (placementCoordinates p) hb
#print axioms at_tree
end FifthStrict.HistoricalFan

