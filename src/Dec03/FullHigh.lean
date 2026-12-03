import Dec03.CornerGeometric
import Dec03.AnnotatedCodec
open MoserWorm MoserWorm.LowerBound.Certificate MoserWorm.LowerBound.Certificate.Chord
open WormCoverage WormCoverage.Historical FifthStrict
namespace FifthStrict.FullHigh

inductive Rule
  | plain (f : AnnotatedLeaf)
  | corner (f : AnnotatedLeaf) (s : CornerProof.Search)
  | cheap
  | chord (k : CrossPairs.Labels)

def readSearch : Nat → List Char → Option (CornerProof.Search × List Char)
  | 0, _ => none
  | _+1, '0' :: tail => some (.done,tail)
  | n+1, c :: tail => do
    let a := c.toNat - 'A'.toNat
    if c < 'A' || a ≥ 12 then none else
      let (l,t) ← readSearch n tail
      let (r,u) ← readSearch n t
      return (.branch (⟨(a/4)%3,Nat.mod_lt _ (by decide)⟩,⟨a%4,by omega⟩) l r,u)
  | _+1, [] => none

def parseRule (s : String) : Option Rule := do
  match s.splitOn ":" with
  | ["a",f] => return .plain (← OriginalAnnotated.parse f)
  | ["v"] => return .cheap
  | ["x",w] =>
    let [a,b,c,d] ← (w.splitOn ",").mapM String.toNat? | none
    return .chord (← OriginalAnnotated.readLabel a,← OriginalAnnotated.readLabel b,
      ← OriginalAnnotated.readLabel c,← OriginalAnnotated.readLabel d)
  | ["g",f,t] =>
    let (s,[]) ← readSearch 13 t.toList | none
    return .corner (← OriginalAnnotated.parse f) s
  | _ => none

def check (r : Rule) (b : Box) : Bool :=
  match r with
  | .plain f => OriginalAnnotated.rawCheck f b
  | .corner f t => CornerGeometric.rawCheck f t b
  | .cheap => ProjectionBands.accepted b || Endpoint.extraAngles b || VerticalPairs.rawCheck b
  | .chord k => CrossPairs.rawCheck k b

theorem rule_strict (r : Rule) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (h : check r b = true) (inside : inBox nativeReal (nativeCoord p) 0 b) : U4 < normArea5 p w := by
  cases r with
  | plain f => exact (screen_above_exact _ le_rfl).trans_le (OriginalAnnotated.raw_lower _ _ _ _ h inside)
  | corner f s => exact (screen_above_exact _ le_rfl).trans_le (CornerGeometric.raw_lower _ _ _ _ _ h inside)
  | chord k => exact Endpoint.fast_strict b p w (.inr (.inr (.inr ⟨k,h⟩))) inside
  | cheap =>
    simp only [check,Bool.or_eq_true] at h
    rcases h with (a|b')|c
    · exact Endpoint.fast_strict b p w (.inl a) inside
    · exact Endpoint.fast_strict b p w (.inr (.inl b')) inside
    · exact Endpoint.fast_strict b p w (.inr (.inr (.inl c))) inside

def firstMiss (rows : Array String) : Tree → Box → Nat → Option Nat
  | .leaf .highCut,b,off =>
    match rows[off]?.bind parseRule with
    | some r => if check r b then none else some (off+1)
    | none => some (off+1)
  | .leaf _,_,_ => none
  | .branch axis l r,b,off =>
    let pair := closedChildren b axis
    (firstMiss rows l pair.1 off).orElse (fun _ => firstMiss rows r pair.2 (off+l.leafCount))

private theorem orElse_none (x y : Option Nat) : (x.orElse (fun _ => y) = none) ↔ x = none ∧ y = none := by
  cases x <;> simp [Option.orElse]

theorem high_from_run (rows : Array String) {t : Tree} {root : Box} {off i : Nat} {b : Box} {tag : Tag}
    (atLeaf : At t root off i b tag) (kind : tag = .highCut) (valid : firstMiss rows t root off = none)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : inBox nativeReal (nativeCoord p) 0 b) : U4 < normArea5 p w := by
  induction atLeaf with
  | leaf k box off =>
    subst k
    simp only [firstMiss] at valid
    cases found : rows[off]?.bind parseRule with
    | none => simp [found] at valid
    | some r =>
      by_cases h : check r box = true
      · exact rule_strict _ _ _ _ h inside
      · simp [found,h] at valid
  | left h ih =>
    simp only [firstMiss,orElse_none] at valid
    exact ih kind valid.1 inside
  | right h ih =>
    simp only [firstMiss,orElse_none] at valid
    exact ih kind valid.2 inside

def archivedAt (id : Nat) : Option Part := do
  let row ← Partition.partGroups[id/32]?
  let b ← row.cuts[id%32]?
  return archivedPart (id/32) (id%32) b

-- Refuse a malformed or truncated source tree in the executable replay.
def partMiss (p : Part) (rows : Array String) : Option Nat :=
  match decode p.wire with
  | none => some 0
  | some t => if rows.size=t.leafCount then firstMiss rows t p.box 0 else some 0

theorem part_high (p : Part) (rows : Array String) (valid : partMiss p rows = none)
    (i : Nat) (b : Box) (atLeaf : p.at i b .highCut) (q : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : inBox nativeReal (nativeCoord q) 0 b) : U4 < normArea5 q w := by
  unfold partMiss at valid
  cases found : decode p.wire with
  | none => simp [found] at valid
  | some t =>
    simp only [found] at valid
    split at valid
    · apply high_from_run rows (t:=t) (root:=p.box) (off:=0) (i:=i) (b:=b) (tag:=.highCut) _ rfl valid q w inside
      simpa [Part.at,conservativeTree,found] using atLeaf
    · contradiction
#print axioms part_high
end FifthStrict.FullHigh
