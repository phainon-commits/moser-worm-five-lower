import Coverage.Historical.LedgerTransfer

namespace WormCoverage.Historical.Later

abbrev Edit := SourceId × Option Box
abbrev Edits := List Edit

def editAt (edits : Edits) (id : SourceId) : Option Edit :=
  edits.find? fun entry => decide (entry.1 = id)

def applyEdits (edits : Edits) (before : Ledger) (id : SourceId) : Option Box :=
  match editAt edits id with
  | none => before id
  | some e => e.2

def applyTimeline : List Edits → Ledger → Ledger
  | [], before => before
  | edits :: tail, before => applyTimeline tail (applyEdits edits before)

theorem reused_equation (before : Ledger) (edits : Edits) (id : SourceId)
    (unaffected : editAt edits id = none) :
    applyEdits edits before id = before id := by simp [applyEdits,unaffected]

theorem reused_whole_timeline (before : Ledger) (stages : List Edits) (id : SourceId)
    (unaffected : ∀ edits ∈ stages, editAt edits id = none) :
    applyTimeline stages before id = before id := by
  induction stages generalizing before with
  | nil => rfl
  | cons edits rest ih =>
    rw [applyTimeline, ih _ (fun row h => unaffected row (.tail _ h))]
    exact reused_equation before edits id (unaffected edits (.head _))

theorem kept_without_touch (point : Nat → ℝ) (ledger : Ledger)
    (stages : List Edits) (id : SourceId) (b : Box)
    (untouched : ∀ edits ∈ stages, editAt edits id = none)
    (orig : ledger id = some b) (inside : inBox nativeReal point 0 b) :
    member point (applyTimeline stages ledger) :=
  ⟨id,b,(reused_whole_timeline ledger stages id untouched).trans orig,inside⟩

example : applyEdits [((1,2,3,4),none)] (fun _ => some [(0,1)]) (1,2,3,4) = none := by
  decide +kernel
example : applyEdits [((1,2,3,4),none)] (fun _ => some [(0,1)]) (1,2,3,5) = some [(0,1)] := by
  decide +kernel

#print axioms kept_without_touch
end WormCoverage.Historical.Later
