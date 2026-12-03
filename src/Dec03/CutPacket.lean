import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Later
namespace FifthStrict.DirectRoute

inductive CutPacket where
  | integer (d : IntegerPacket)
  | covered (i : Nat)
  | target (k : Endpoint.Key)
  | cut (axis : Nat) (atValue : Int) (left right : CutPacket)

def checkCut (ledger : Ledger) (pins : List Box) : CutPacket → Box → Bool
  | .integer d,b => integerCheck ledger pins d b
  | .covered i,b => (pins[i]?).any (fun c => contained b c)
  | .target k,b => (ledger k).any (fun c => contained b c)
  | .cut i v l r,b =>
    match WormCoverage.split b i v with
    | none => false
    | some (a,c) => checkCut ledger pins l a && checkCut ledger pins r c

theorem widen {a b : Box} {p : Placement} (h : contained a b = true) (inside : Endpoint.NativeInside p a) :
    Endpoint.NativeInside p b := by
  apply contained_sound nativeReal _ le_trans _ _ _ _ h inside
  intro x y xy
  unfold nativeReal
  exact div_le_div_of_nonneg_right (by exact_mod_cast xy) (by norm_num [nativeScale])

theorem cut_sound (ledger : Ledger) (pins : List Box) (signed : Endpoint.AllClear pins)
    (t : CutPacket) (b : Box) (ok : checkCut ledger pins t b = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ member (nativeCoord p) ledger := by
  induction t generalizing b with
  | integer d => exact integer_sound ledger pins signed d b ok p w inside
  | covered i =>
    cases found : pins[i]? with
    | none => simp [checkCut,found] at ok
    | some c =>
      have bound : contained b c = true := by simpa [checkCut,found] using ok
      exact .inl (signed c (List.mem_of_getElem? found) p w (widen bound inside))
  | target k =>
    cases found : ledger k with
    | none => simp [checkCut,found] at ok
    | some c =>
      have bound : contained b c = true := by simpa [checkCut,found] using ok
      exact .inr ⟨k,c,found,widen bound inside⟩
  | cut axis atValue left right il ir =>
    cases h : WormCoverage.split b axis atValue with
    | none => simp [checkCut,h] at ok
    | some pair =>
      obtain ⟨a,c⟩ := pair
      have checks : checkCut ledger pins left a = true ∧ checkCut ledger pins right c = true := by
        simpa [checkCut,h] using ok
      rcases split_sound nativeReal (nativeCoord p) le_total 0 b axis atValue a c h inside with ha|hc
      · exact il a checks.1 ha
      · exact ir c checks.2 hc

def VerifiedLink (a z : Ledger) (pins : List Box) : Prop :=
  ∀ k b, a k = some b → ∃ t, checkCut z pins t b = true

theorem link_sound {a z : Ledger} {pins : List Box} (signed : Endpoint.AllClear pins)
    (links : VerifiedLink a z pins) (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) a) :
    U4 < normArea5 p w ∨ member (nativeCoord p) z := by
  obtain ⟨k,b,found,inside⟩ := hit
  obtain ⟨t,ok⟩ := links k b found
  exact cut_sound _ _ signed t b ok p w inside
#print axioms cut_sound
#print axioms link_sound
end FifthStrict.DirectRoute
