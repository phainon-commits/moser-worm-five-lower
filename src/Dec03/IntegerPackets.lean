import Dec03.PacketChain
open MoserWorm MoserWorm.LowerBound.Certificate.Chord WormCoverage WormCoverage.Historical
open WormCoverage.Historical.Later
namespace FifthStrict.DirectRoute

inductive IntegerAction where
  | fan (nums : List Nat)
  | corner (nums angles : List Nat)
  | cheap
  | chord (a b c d : Nat)
  | known (i : Nat)
  | land (p l s o : Nat)

def fanFrom : List Nat → Option AnnotatedLeaf
  | n :: rest => OriginalAnnotated.readFans n rest
  | _ => none

def cornerFrom : Nat → List Nat → Option (CornerProof.Search × List Nat)
  | 0,_ => none
  | _+1,0::xs => some (.done,xs)
  | fuel+1,(a+1)::xs => do
    if a ≥ 12 then none else
      let (l,t) ← cornerFrom fuel xs
      let (r,u) ← cornerFrom fuel t
      return (.branch (⟨(a/4)%3,Nat.mod_lt _ (by decide)⟩,⟨a%4,by omega⟩) l r,u)
  | _+1,[] => none

def integerAction : IntegerAction → Option Plan
  | .fan n => return .area (.plain (← fanFrom n))
  | .corner n angles => do
    let (t,[]) ← cornerFrom 13 angles | none
    return .area (.corner (← fanFrom n) t)
  | .cheap => some (.area .cheap)
  | .chord a b c d => return .area (.chord (← OriginalAnnotated.readLabel a,← OriginalAnnotated.readLabel b,
      ← OriginalAnnotated.readLabel c,← OriginalAnnotated.readLabel d))
  | .known i => some (.known i)
  | .land p l s o => some (.land (p,l,s,o))

structure IntegerPacket where
  actions : Array IntegerAction
  code : List Nat

private def pktParseNatList (s : String) : List Nat :=
  if s.isEmpty then [] else (s.splitOn ",").map String.toNat!

private def pktParseAction (s : String) : IntegerAction :=
  match s.splitOn ":" with
  | ["f", ns] => .fan (pktParseNatList ns)
  | ["c", ns, ag] => .corner (pktParseNatList ns) (pktParseNatList ag)
  | ["h"] => .cheap
  | ["d", ns] =>
    match pktParseNatList ns with
    | [a, b, c, d] => .chord a b c d
    | _ => .cheap
  | ["k", n] => .known n.toNat!
  | ["l", ns] =>
    match pktParseNatList ns with
    | [p, l, s, o] => .land p l s o
    | _ => .cheap
  | _ => .cheap

def parsePacket (acts code : String) : IntegerPacket :=
  let a := if acts.isEmpty then #[] else ((acts.splitOn "|").map pktParseAction).toArray
  ⟨a, pktParseNatList code⟩

def integerStep (actions : Array IntegerAction) (stack : List Plan) (n : Nat) : Option (List Plan) := do
  if n < 9 then
    let r :: l :: rest := stack | none
    return .split n l r :: rest
  else
    let row ← actions[n-9]?
    let t ← integerAction row
    return t :: stack

def numericalTree (d : IntegerPacket) : Option Plan := do
  let [t] ← d.code.foldlM (integerStep d.actions) [] | none
  return t

def integerCheck (dest : Ledger) (known : List Box) (d : IntegerPacket) (b : Box) : Bool :=
  match numericalTree d with
  | none => false
  | some t => valid dest known t b

theorem integer_sound (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (d : IntegerPacket) (b : Box) (ok : integerCheck dest known d b = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  unfold integerCheck at ok
  cases code : numericalTree d with
  | none => simp [code] at ok
  | some t => exact transfer _ _ signed t b (by simpa only [code] using ok) p w inside

theorem integer_strict (d : IntegerPacket) (b : Box) (ok : integerCheck EmptyLedger [] d b = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b) : U4 < normArea5 p w := by
  rcases integer_sound EmptyLedger [] (by intro z hz; cases hz) d b ok p w inside with yes|⟨k,z,h,_⟩
  · exact yes
  · cases h
#print axioms integer_sound
end FifthStrict.DirectRoute

