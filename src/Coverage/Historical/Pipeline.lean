import Coverage.Historical.Bridge

namespace WormCoverage.Historical
open FifthStrict MoserWorm

/-- Semantic checks for genuine strict area exclusions.  The high scan needs
an integer witness on the high side of the original, larger cutoff. -/
structure FirstAreaSemantics : Prop where
  highBound : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ) part i b,
    OnArchive part → part.at i b .highCut →
    inBox nativeReal (nativeCoord p) 0 b →
    ∃ m : Int, screenCutoff ≤ m ∧ nativeReal m ≤ normArea5 p w
  priorA : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ) part i b,
    OnArchive part → part.at i b .prior2483 →
    inBox nativeReal (nativeCoord p) 0 b → U4 < normArea5 p w
  priorB : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ) part i b,
    OnArchive part → part.at i b .prior4052 →
    inBox nativeReal (nativeCoord p) 0 b → U4 < normArea5 p w

theorem candidate_of_small_pose (semantics : FirstAreaSemantics)
    (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : Partition.inPart (nativeCoord p)) (budget : normArea5 p w ≤ U4) :
    HistoricalExactCandidate (nativeCoord p) := by
  rcases exact_from_archived_partition (nativeCoord p) inside (U4 < normArea5 p w)
      (fun part archived i b source mem => by
        obtain ⟨m, mhi, bound⟩ := semantics.highBound p w part i b archived source mem
        exact lt_of_lt_of_le (screen_above_exact m mhi) bound)
      (fun part archived i b source mem => semantics.priorA p w part i b archived source mem)
      (fun part archived i b source mem => semantics.priorB p w part i b archived source mem)
    with wrong | survivor
  · exact False.elim ((not_lt_of_ge budget) wrong)
  · exact survivor

/-- Stable provenance is carried as explicit natural-number identifiers.  The
closed geometry is lower/upper endpoints, never a hash or a volume estimate. -/
abbrev SourceId := Nat × Nat × Nat × Nat

structure RootStep where
  id : SourceId
  box : Box
  tree : Cover

def inputDomain (rows : List RootStep) (point : Nat → ℝ) : Prop :=
  ∃ r ∈ rows, inBox nativeReal point 0 r.box

def stepAccepts (old : List RootStep) (cuts next : Array Box) : Bool :=
  old.all (fun r => verify cuts next r.box r.tree)

/-- A later ledger exhausts the old closed domain if every old row has a
valid split tree and each discharged binding has the required scope. -/
theorem stage_transport (point : Nat → ℝ) (old : List RootStep)
    (cuts next : Array Box) (valid : stepAccepts old cuts next = true)
    (inside : inputDomain old point) (excluded : Prop)
    (cutMeaning : holdsSome nativeReal point cuts → excluded) :
    excluded ∨ holdsSome nativeReal point next := by
  obtain ⟨row, listed, located⟩ := inside
  rcases cover_sound nativeReal nativeReal_mono le_trans le_total point
    cuts next row.box row.tree ((List.all_eq_true.mp valid) row listed) located with h | h
  · exact .inl (cutMeaning h)
  · exact .inr h

#print axioms candidate_of_small_pose
#print axioms stage_transport

end WormCoverage.Historical
