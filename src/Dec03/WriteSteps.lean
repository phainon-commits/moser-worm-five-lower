import Dec03.EndpointRegistry
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint

def IsFrozen (b : Box) : Prop := ∃ a, resolve a = some b

def goodWrites (es : Edits) (bad : List Key) : Prop :=
  ∀ e ∈ es, ∀ b, e.2 = some b → e.1 ∈ bad ∨ IsFrozen b

def checkRows (bad : List Key) : Edits → List (Option Address) → Bool
  | [], refs => refs.isEmpty
  | (_,none) :: rows, refs => checkRows bad rows refs
  | (_,some _) :: _, [] => false
  | (k,some b) :: rows, ref :: rest =>
    (match ref with | none => bad.contains k | some a => decide (resolve a = some b)) &&
      checkRows bad rows rest

theorem checkRows_sound (bad : List Key) (es : Edits) (refs : List (Option Address))
    (h : checkRows bad es refs = true) : goodWrites es bad := by
  induction es generalizing refs with
  | nil => simp [goodWrites]
  | cons hd tail ih =>
    rcases hd with ⟨k,opt⟩
    cases opt with
    | none =>
      change checkRows bad tail refs = true at h
      intro e he b val
      rcases List.mem_cons.mp he with rfl | hm
      · cases val
      · exact ih refs h e hm b val
    | some v =>
      cases refs with
      | nil => simp [checkRows] at h
      | cons ref rest =>
        change (_ && checkRows bad tail rest) = true at h
        obtain ⟨hh,hr⟩ := Bool.and_eq_true_iff.mp h
        intro e he b val
        rcases List.mem_cons.mp he with rfl | hm
        · have same : v = b := Option.some.inj val
          subst b
          cases ref with
          | none => exact .inl (by simpa using hh)
          | some a => exact .inr ⟨a,of_decide_eq_true hh⟩
        · exact ih rest hr e hm b val

theorem good_append {a b : Edits} {bad : List Key}
    (ha : goodWrites a bad) (hb : goodWrites b bad) : goodWrites (a++b) bad :=
  fun e h v eq => (List.mem_append.mp h).elim (fun m => ha e m v eq) (fun m => hb e m v eq)

def passes (src : Ledger) (bad : List Key) : Prop :=
  ∀ k b, src k = some b → k ∈ bad ∨ IsFrozen b

def carries (before after : List Key) (es : Edits) : Bool :=
  before.all (fun k => after.contains k || (editAt es k).isSome)

theorem pass_step (src : Ledger) (before after : List Key) (es : Edits)
    (prev : passes src before) (pos : goodWrites es after)
    (carry : carries before after es = true) : passes (applyEdits es src) after := by
  intro k b h
  cases he : editAt es k with
  | none =>
    have old := prev k b (by simpa [applyEdits,he] using h)
    rcases old with bad | frozen
    · exact .inl (by simpa [he] using List.all_eq_true.mp carry k bad)
    · exact .inr frozen
  | some e =>
    have key : e.1=k := of_decide_eq_true (List.find?_some (p := fun t : Edit => decide (t.1 = k)) he)
    rw [← key]
    exact pos e (List.mem_of_find?_eq_some he) b (by simpa [applyEdits,he] using h)

theorem origin_empty : passes (fun _ => none) [] := by
  intro k b h; cases h

theorem finish_written (final : passes (applyTimeline archivedFiveAreaTimeline (fun _ => none)) [])
    (base : Ledger) (k : Key) (b : Box) (h : applyTimeline archivedFiveAreaTimeline base k = some b) :
    (changes[k]? = none ∧ base k = some b) ∨ IsFrozen b := by
  rw [override_general] at h
  cases v : changes[k]? with
  | none => exact .inl ⟨rfl,by simpa [amended,v] using h⟩
  | some entry =>
    have empty : applyTimeline archivedFiveAreaTimeline (fun _ => none) k = some b := by
      rw [override_general]
      simpa [amended,v] using h
    exact .inr (by simpa using final k b empty)
#print axioms pass_step
#print axioms finish_written
end FifthStrict.Endpoint
