import Dec03.HighRegistry
import Dec03.CornerScope
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical
namespace FifthStrict.Endpoint

structure SignedRegion where
  root : Box
  kept : List (Nat × Box)
  cover : ∀ p w, NativeInside p root →
    U4 < normArea5 p w ∨ ∃ i b, (i,b) ∈ kept ∧ NativeInside p b

def RegionCandidate (rs : List SignedRegion) (p : Placement) : Prop :=
  ∀ r ∈ rs, NativeInside p r.root → ∃ i b, (i,b) ∈ r.kept ∧ NativeInside p b

theorem region_of_small (rs : List SignedRegion) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (cap : normArea5 p w ≤ U4) : RegionCandidate rs p :=
  fun r _ hit => (r.cover p w hit).resolve_left (not_lt_of_ge cap)

def OutstandingEarly (p : Placement) (w : ℂ ≃ᵢ ℂ) : Prop :=
  ∀ part i b tag, OnArchive part → part.at i b tag →
    (tag = .highCut ∧ HighRegistry.passed part = false ∨ tag = .prior2483 ∨ tag = .prior4052) →
    ¬ fast b → ¬ OriginalAnnotated.registeredAbove part.id i b → NativeInside p b → U4 < normArea5 p w

def CurrentCandidate (bs : List Box) (rs : List SignedRegion) (p : Placement) : Prop :=
  ¬ HasClear bs p ∧ OutsideFast p ∧ OutsideCorners p ∧ RegionCandidate rs p

theorem all_slices_gap (bs : List Box) (rows : List Row) (rs : List SignedRegion)
    (hc : AllClear bs) (hr : AllRows rows)
    (old : ∀ p w, CurrentCandidate bs rs p → OutstandingEarly p w)
    (stages : ∀ p w, CurrentCandidate bs rs p → LinkedStages p w)
    (localGeom : ∀ p w, CurrentCandidate bs rs p → LocalRest rows p w) :
    U4 - Tight.tight ≤ mu5 - mu4 := by
  apply separation_for_scope bs rows hc hr
  · intro p w outside
    by_cases cap : normArea5 p w ≤ U4
    · exact early_from_rest p w (from_original_annotations p w (HighRegistry.from_remaining p w
        (old p w ⟨outside,outside_of_small p w cap,outside_corners p w cap,region_of_small rs p w cap⟩)))
    · have strict := lt_of_not_ge cap
      exact ⟨fun _ _ _ _ _ _ _ => strict,fun _ _ _ _ _ _ => strict,fun _ _ _ _ _ _ => strict⟩
  · intro p w outside cand cap
    exact tail_at p w (stages p w ⟨outside,outside_of_small p w cap,outside_corners p w cap,
      region_of_small rs p w cap⟩) cand cap
  · intro p w outside
    by_cases cap : normArea5 p w ≤ U4
    · exact local_from_rest rows p w (localGeom p w ⟨outside,outside_of_small p w cap,
        outside_corners p w cap,region_of_small rs p w cap⟩)
    · have strict := lt_of_not_ge cap
      exact ⟨fun _ _ _ _ _ => strict,fun _ _ _ _ _ => strict⟩

theorem all_slices_strict (bs : List Box) (rows : List Row) (rs : List SignedRegion)
    (hc : AllClear bs) (hr : AllRows rows)
    (old : ∀ p w, CurrentCandidate bs rs p → OutstandingEarly p w)
    (stages : ∀ p w, CurrentCandidate bs rs p → LinkedStages p w)
    (localGeom : ∀ p w, CurrentCandidate bs rs p → LocalRest rows p w) : mu4 < mu5 := by
  have h := all_slices_gap bs rows rs hc hr old stages localGeom
  have pos : 0 < U4 - Tight.tight := by norm_num [U4,U4Q,Tight.tight,Tight.tightQ]
  linarith
#print axioms all_slices_gap
#print axioms all_slices_strict
end FifthStrict.Endpoint
