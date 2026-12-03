import Coverage.Real

namespace WormCoverage.Historical.Later

abbrev SourceId := Nat × Nat × Nat × Nat

inductive Account where
  | equality | fiveArea
  deriving DecidableEq

inductive Basis where
  | fourArea | fiveArea | noFit
  deriving DecidableEq

def allows : Account → Basis → Bool
  | .fiveArea, .noFit => false
  | _, _ => true

structure Discharge where
  area : Basis
  box : Box

structure VerifiablePatch where
  originalId : SourceId
  originalBox : Box
  removes : List Discharge
  remains : List (SourceId × Box)
  tree : Cover

def boxes (cells : List (SourceId × Box)) : Array Box :=
  (cells.map Prod.snd).toArray

def taken (p : VerifiablePatch) : Array Box := (p.removes.map Discharge.box).toArray

def check (account : Account) (p : VerifiablePatch) : Bool :=
  p.removes.all (fun c => allows account c.area) &&
    verify (taken p) (boxes p.remains) p.originalBox p.tree

def PatchMember (point : Nat → ℝ) (p : VerifiablePatch) : Prop :=
  inBox nativeReal point 0 p.originalBox

def Unchanged (old next : SourceId → Option Box) (id : SourceId) (b : Box) : Prop :=
  old id = some b ∧ next id = some b

theorem unchanged_transport (point : Nat → ℝ) (old next : SourceId → Option Box)
    (id : SourceId) (b : Box) (same : Unchanged old next id b)
    (inside : inBox nativeReal point 0 b) :
    ∃ b', next id = some b' ∧ inBox nativeReal point 0 b' :=
  ⟨b, same.2, inside⟩

theorem patch_transport (account : Account) (point : Nat → ℝ) (p : VerifiablePatch)
    (accepted : check account p = true)
    (inside : PatchMember point p) (excluded : Prop)
    (meaning : holdsSome nativeReal point (taken p) → excluded) :
    excluded ∨ holdsSome nativeReal point (boxes p.remains) := by
  have checked : verify (taken p) (boxes p.remains) p.originalBox p.tree = true := by
    simp [check] at accepted
    exact accepted.2
  rcases cover_sound nativeReal nativeReal_mono le_trans le_total point
    (taken p) (boxes p.remains) p.originalBox p.tree checked inside
    with h | h
  · exact .inl (meaning h)
  · exact .inr h

theorem patch_list_transport (account : Account) (point : Nat → ℝ)
    (ps : List VerifiablePatch)
    (accepted : ps.all (check account) = true)
    (row : VerifiablePatch) (listed : row ∈ ps) (inside : PatchMember point row)
    (excluded : Prop)
    (meaning : holdsSome nativeReal point (taken row) → excluded) :
    excluded ∨ holdsSome nativeReal point (boxes row.remains) :=
  patch_transport account point row (List.all_eq_true.mp accepted row listed) inside excluded meaning

example : allows .fiveArea .noFit = false := rfl
example : allows .equality .noFit = true := rfl

#print axioms patch_list_transport

end WormCoverage.Historical.Later
