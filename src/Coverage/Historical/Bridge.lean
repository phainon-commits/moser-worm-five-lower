import OriginalPartition
import Coverage.Historical.Archive
import Mathlib.Tactic.NormNum

namespace WormCoverage.Historical
open FifthStrict

def wire (group index : Nat) : String :=
  ((wireGroups[group]?.getD #[])[index]?).getD ""

def archivedPart (group index : Nat) (b : Box) : Part :=
  ⟨32*group+index,b,wire group index⟩

def OnArchive (p : Part) : Prop :=
  ∃ group index row b,
    Partition.partGroups[group]? = some row ∧ row.cuts[index]? = some b ∧
    p = archivedPart group index b

theorem archived_part_of_partition (x : Nat → ℝ) (h : Partition.inPart x) :
    ∃ p, OnArchive p ∧ inBox nativeReal x 0 p.box := by
  obtain ⟨r,hr,i,b,hidx,hmem⟩ := h
  obtain ⟨g,hg⟩ := List.getElem?_of_mem hr
  exact ⟨archivedPart g i b,⟨g,i,r,b,hg,hidx,rfl⟩,hmem⟩

def exactCutoff : Int := 17253400394321417

def screenCutoff : Int := 17253400394321425

def screenBudget : ℚ := 47887805927131 / 200000000000000

theorem cutoff_exact_bracket :
    nativeReal (exactCutoff - 1) < U4 ∧ U4 < nativeReal exactCutoff := by
  norm_num [exactCutoff,U4,U4Q,nativeReal,nativeScale]

theorem cutoff_screen_bracket :
    nativeReal (screenCutoff - 1) < (screenBudget : ℝ) ∧
    (screenBudget : ℝ) < nativeReal screenCutoff := by
  norm_num [screenCutoff,screenBudget,nativeReal,nativeScale]

theorem screen_above_exact (m : Int) (hm : screenCutoff ≤ m) :
    U4 < nativeReal m :=
  lt_of_lt_of_le cutoff_exact_bracket.2
    (nativeReal_mono (show exactCutoff ≤ m from le_trans (by decide) hm))

theorem exact_budget_iff (m : Int) : U4 < nativeReal m ↔ exactCutoff ≤ m := by
  constructor
  · intro h
    by_contra! small
    have pred : m ≤ exactCutoff-1 := by omega
    exact (not_lt_of_ge (le_of_lt (lt_of_le_of_lt (nativeReal_mono pred) cutoff_exact_bracket.1))) h
  · intro good
    exact lt_of_lt_of_le cutoff_exact_bracket.2 (nativeReal_mono good)

def HistoricalExactCandidate (point : Nat → ℝ) : Prop :=
  ∃ p i b kind, OnArchive p ∧ p.at i b kind ∧ ExactAllowed kind ∧
    inBox nativeReal point 0 b

theorem exact_from_archived_partition (point : Nat → ℝ) (h : Partition.inPart point)
    (forbidden : Prop)
    (screen : ∀ p, OnArchive p → ∀ i b, p.at i b .highCut →
      inBox nativeReal point 0 b → forbidden)
    (oldA : ∀ p, OnArchive p → ∀ i b, p.at i b .prior2483 →
      inBox nativeReal point 0 b → forbidden)
    (oldB : ∀ p, OnArchive p → ∀ i b, p.at i b .prior4052 →
      inBox nativeReal point 0 b → forbidden) :
    forbidden ∨ HistoricalExactCandidate point := by
  obtain ⟨p,archive,inside⟩ := archived_part_of_partition point h
  rcases exact_from_part point p inside forbidden (screen p archive) (oldA p archive)
      (oldB p archive) with bad | close
  · exact .inl bad
  · obtain ⟨i,b,kind,rel,keep,hit⟩ := close
    exact .inr ⟨p,i,b,kind,archive,rel,keep,hit⟩

def testParser (tokens : List Char) : Bool :=
  match tokens.foldl push (some []) with
  | some [_] => true
  | _ => false

example : testParser ['x','h','0'] = true := by decide +kernel
example : testParser ['x','h'] = false := by decide +kernel
example : testParser ['x','0'] = false := by decide +kernel
example : testParser ['x','y','0'] = false := by decide +kernel
example : testParser ['x','x','9'] = false := by decide +kernel

example : decide (U4Q < ((exactCutoff - 1 : Int) : ℚ)/72057594037927936) = false := by decide +kernel

#print axioms exact_from_archived_partition
#print axioms exact_budget_iff
end WormCoverage.Historical
