import Dec03.AnnotatedRegistry
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical
namespace FifthStrict.Endpoint
def RegisteredEarly (p : Placement) (w : ℂ ≃ᵢ ℂ) : Prop :=
  ∀ part i b tag, OnArchive part → part.at i b tag →
    (tag = .highCut ∨ tag = .prior2483 ∨ tag = .prior4052) → ¬fast b →
    ¬ OriginalAnnotated.registeredAbove part.id i b →
    NativeInside p b → U4 < normArea5 p w

theorem from_original_annotations (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : RegisteredEarly p w) : EarlyRest p w := by
  intro part i b tag src atBox legal noFast inside
  by_cases yes : OriginalAnnotated.registeredAbove part.id i b
  · exact (screen_above_exact _ le_rfl).trans_le (OriginalAnnotated.registered_lower part.id i b p w yes inside)
  · exact h part i b tag src atBox legal noFast yes inside

theorem registered_separation (bs : List Box) (rows : List Row) (hc : AllClear bs) (hr : AllRows rows)
    (old : ∀ p w, ¬ HasClear bs p → OutsideFast p → RegisteredEarly p w)
    (stages : ∀ p w, ¬ HasClear bs p → OutsideFast p → LinkedStages p w)
    (localGeom : ∀ p w, ¬ HasClear bs p → OutsideFast p → LocalRest rows p w) :
    U4 - Tight.tight ≤ mu5 - mu4 :=
  separation_outside_fast bs rows hc hr (fun p w out fastOut => from_original_annotations p w (old p w out fastOut)) stages localGeom
#print axioms registered_separation
end FifthStrict.Endpoint
