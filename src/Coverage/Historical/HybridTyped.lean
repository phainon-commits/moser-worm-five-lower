import Coverage.Historical.EditCodec

namespace WormCoverage.Historical.Upstream

open WormCoverage.Historical.Later

inductive TightTree where
  | cut
  | keep
  | shrink (newRoot : Box) (next : TightTree)
  | branch (axis : Nat) (atValue : Int) (lo hi : TightTree)

def TightTree.check (b : Box) : TightTree → Bool
  | .cut | .keep => true
  | .shrink t n => contained t b && n.check t
  | .branch d u l r =>
    match split b d u with
    | none => false
    | some (lo,hi) => l.check lo && r.check hi

def TightTree.facts (cast : Int → ℝ) (point : Nat → ℝ) (h : Prop) (b : Box) :
    TightTree → Prop
  | .cut => inBox cast point 0 b → h
  | .keep => True
  | .shrink t n => (inBox cast point 0 b → inBox cast point 0 t) ∧ n.facts cast point h t
  | .branch d u l r =>
    match split b d u with
    | none => False
    | some (lo,hi) => l.facts cast point h lo ∧ r.facts cast point h hi

inductive TightRemainder (cast : Int → ℝ) (point : Nat → ℝ) :
    Box → TightTree → Prop
  | here (b) (h : inBox cast point 0 b) : TightRemainder cast point b .keep
  | tightened (b t n) (h : TightRemainder cast point t n) :
      TightRemainder cast point b (.shrink t n)
  | left {b d u l r lo hi}
      (splitCheck : split b d u = some (lo,hi))
      (h : TightRemainder cast point lo l) :
      TightRemainder cast point b (.branch d u l r)
  | right {b d u l r lo hi}
      (splitCheck : split b d u = some (lo,hi))
      (h : TightRemainder cast point hi r) :
      TightRemainder cast point b (.branch d u l r)

theorem TightTree.sound (cast : Int → ℝ) (point : Nat → ℝ) (h : Prop) (b : Box)
    (t : TightTree) (check : t.check b = true)
    (meaning : t.facts cast point h b) (mem : inBox cast point 0 b) :
    h ∨ TightRemainder cast point b t := by
  induction t generalizing b with
  | cut => exact .inl (meaning mem)
  | keep => exact .inr (.here b mem)
  | shrink root next ih =>
    simp [TightTree.check] at check
    have f : (inBox cast point 0 b → inBox cast point 0 root) ∧
        next.facts cast point h root := meaning
    exact (ih root check.2 f.2 (f.1 mem)).elim .inl
      (fun m => .inr (.tightened b root next m))
  | branch axis value l r il ir =>
    cases se : split b axis value with
    | none => simp [TightTree.check,se] at check
    | some pair =>
      obtain ⟨lo,hi⟩ := pair
      simp [TightTree.check,se] at check
      simp [TightTree.facts,se] at meaning
      rcases split_sound cast point le_total 0 b axis value lo hi se mem with ml | mr
      · exact (il lo check.1 meaning.1 ml).elim .inl (fun a => .inr (.left se a))
      · exact (ir hi check.2 meaning.2 mr).elim .inl (fun a => .inr (.right se a))

def tightPush (state : Option (List TightTree)) (token : String) :
    Option (List TightTree) := do
  let stack ← state
  match token.splitOn "," with
  | ["x"] => return .cut :: stack
  | ["h"] => return .keep :: stack
  | ["s",index,u] =>
    let r :: l :: rest := stack | none
    return .branch (← index.toNat?) (← u.toInt?) l r :: rest
  | "c" :: coordinates =>
    let child :: tail := stack | none
    let b ← readBox coordinates
    if b.length == 9 then return .shrink b child :: tail else none
  | _ => none

def tightDecode (wire : String) : Option TightTree :=
  match (wire.splitOn "|").foldl tightPush (some []) with
  | some [t] => some t
  | _ => none

theorem decoded_tight_cover (wire : String) (t : TightTree) (cast : Int → ℝ)
    (x : Nat → ℝ) (b : Box) (h : Prop) (_binding : tightDecode wire = some t)
    (check : t.check b = true) (meaning : t.facts cast x h b) (mem : inBox cast x 0 b) :
    h ∨ TightRemainder cast x b t :=
  t.sound cast x h b check meaning mem

#print axioms decoded_tight_cover
end WormCoverage.Historical.Upstream
