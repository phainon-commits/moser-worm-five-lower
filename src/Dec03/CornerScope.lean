import Dec03.RegisteredScope
import Dec03.CornerProof
open MoserWorm MoserWorm.LowerBound.Certificate.Chord WormCoverage WormCoverage.GlobalData WormCoverage.Historical
namespace FifthStrict.Endpoint

def CornerCertified (b : Box) : Prop :=
  ∃ (f : AnnotatedLeaf) (s : CornerProof.Search), CornerProof.rawCheck f s b = true

theorem corner_strict (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ) (hc : CornerCertified b)
    (inside : NativeInside p b) : U4 < normArea5 p w := by
  obtain ⟨f,s,ok⟩ := hc
  exact (screen_above_exact _ le_rfl).trans_le (CornerProof.raw_lower _ _ _ _ _ ok inside)

def OutsideCorners (p : Placement) : Prop := ∀ b, CornerCertified b → ¬ NativeInside p b

theorem outside_corners (p : Placement) (w : ℂ ≃ᵢ ℂ) (cap : normArea5 p w ≤ U4) : OutsideCorners p :=
  fun b proof inside => (not_lt_of_ge cap) (corner_strict b p w proof inside)

theorem corner_separation (bs : List Box) (rows : List Row) (hc : AllClear bs) (hr : AllRows rows)
    (old : ∀ p w, ¬ HasClear bs p → OutsideFast p → OutsideCorners p → RegisteredEarly p w)
    (stages : ∀ p w, ¬ HasClear bs p → OutsideFast p → OutsideCorners p → LinkedStages p w)
    (localGeom : ∀ p w, ¬ HasClear bs p → OutsideFast p → OutsideCorners p → LocalRest rows p w) :
    U4 - Tight.tight ≤ mu5 - mu4 := by
  apply separation_for_scope bs rows hc hr
  · intro p w h
    by_cases small : normArea5 p w ≤ U4
    · exact early_from_rest p w (from_original_annotations p w (old p w h (outside_of_small p w small) (outside_corners p w small)))
    · have strict := lt_of_not_ge small
      exact ⟨fun _ _ _ _ _ _ _ => strict,fun _ _ _ _ _ _ => strict,fun _ _ _ _ _ _ => strict⟩
  · intro p w h cand small
    exact tail_at p w (stages p w h (outside_of_small p w small) (outside_corners p w small)) cand small
  · intro p w h
    by_cases small : normArea5 p w ≤ U4
    · exact local_from_rest rows p w (localGeom p w h (outside_of_small p w small) (outside_corners p w small))
    · have strict := lt_of_not_ge small
      exact ⟨fun _ _ _ _ _ => strict,fun _ _ _ _ _ => strict⟩
#print axioms corner_separation
end FifthStrict.Endpoint
