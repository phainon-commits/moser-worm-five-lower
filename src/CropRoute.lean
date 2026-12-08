import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CropRoute
inductive Plan where
 | area (r : FullHigh.Rule)
 | land (key : Endpoint.Key)
 | cut (axis : Nat) (coordinate : Int) (left right : Plan)

def topology (ledger : Ledger) : Plan → Box → Bool
 | .area _, _ => true
 | .land k, b => decide (ledger k = some b)
 | .cut axis coordinate l r, b =>
   match WormCoverage.split b axis coordinate with
   | none => false
   | some (a,z) => topology ledger l a && topology ledger r z

def areaOK : Plan → Box → Prop
 | .area rule, b => EfficientHigh.check rule b = true
 | .land _, _ => True
 | .cut axis coordinate l r, b =>
   match WormCoverage.split b axis coordinate with
   | none => False
   | some (a,z) => areaOK l a ∧ areaOK r z

def areaCheck : Plan → Box → Bool
 | .area rule, b => EfficientHigh.check rule b
 | .land _, _ => true
 | .cut axis coordinate l r, b =>
   match WormCoverage.split b axis coordinate with
   | none => false
   | some (a,z) => areaCheck l a && areaCheck r z

theorem areaCheck_sound (t : Plan) (b : Box) (h : areaCheck t b = true) : areaOK t b := by
  induction t generalizing b with
  | area r => exact h
  | land k => trivial
  | cut axis coord l r ihl ihr =>
    cases e : WormCoverage.split b axis coord with
    | none => simp [areaCheck,e] at h
    | some pair =>
      rcases pair with ⟨a,z⟩
      have hs : areaCheck l a = true ∧ areaCheck r z = true := by simpa [areaCheck,e] using h
      simpa [areaOK,e] using And.intro (ihl a hs.1) (ihr z hs.2)
theorem transfer (ledger : Ledger) (t : Plan) (b : Box)
    (top : topology ledger t b = true) (areas : areaOK t b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ member (nativeCoord p) ledger := by
  induction t generalizing b with
  | area rule =>
    exact .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq rule b).symm.trans areas) inside)
  | land k => exact .inr ⟨k,b,of_decide_eq_true top,inside⟩
  | cut axis coordinate l r ihl ihr =>
    cases eq : WormCoverage.split b axis coordinate with
    | none => simp [topology,eq] at top
    | some pair =>
      rcases pair with ⟨a,z⟩
      have ht : topology ledger l a = true ∧ topology ledger r z = true := by
        simpa [topology,eq] using top
      have ha : areaOK l a ∧ areaOK r z := by simpa [areaOK,eq] using areas
      rcases WormCoverage.split_sound nativeReal (nativeCoord p) (fun x y => le_total x y) 0 b axis coordinate a z eq inside with hl | hr
      · exact ihl a ht.1 ha.1 hl
      · exact ihr z ht.2 ha.2 hr

structure Packet where
 actions : Array DirectRoute.IntegerAction
 code : List Int

def action (a : DirectRoute.IntegerAction) : Option Plan := do
 let p ← DirectRoute.integerAction a
 match p with
 | .area r => some (.area r)
 | .land k => some (.land k)
 | _ => none

def decode : Nat → Array DirectRoute.IntegerAction → List Plan → List Int → Option Plan
 | 0,_,_,_ => none
 | _+1,_,[t],[] => some t
 | _+1,actions,stack,n::xs =>
   if n < 0 then
     match xs,stack with
     | cut::rest, r::l::tail => decode (rest.length+1) actions (.cut ((-n-1).toNat) cut l r::tail) rest
     | _,_ => none
   else do
     let a ← actions[n.toNat]?
     let t ← action a
     decode (xs.length+1) actions (t::stack) xs
 | _+1,_,_,[] => none

def packetTree (d : Packet) : Option Plan := decode (d.code.length+1) d.actions [] d.code

def packetTopology (ledger : Ledger) (d : Packet) (b : Box) : Bool :=
 match packetTree d with
 | none => false
 | some t => topology ledger t b

def packetAreaOK (d : Packet) (b : Box) : Prop :=
 match packetTree d with
 | none => False
 | some t => areaOK t b

def packetAreaCheck (d : Packet) (b : Box) : Bool :=
 match packetTree d with
 | none => false
 | some t => areaCheck t b

theorem packetAreaCheck_sound (d : Packet) (b : Box) (h : packetAreaCheck d b = true) : packetAreaOK d b := by
  unfold packetAreaCheck at h
  unfold packetAreaOK
  cases e : packetTree d with
  | none => simp [e] at h
  | some t => exact areaCheck_sound t b (by simpa [e] using h)
theorem packet_sound (ledger : Ledger) (d : Packet) (b : Box)
    (top : packetTopology ledger d b = true) (areas : packetAreaOK d b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ member (nativeCoord p) ledger := by
  unfold packetTopology at top
  unfold packetAreaOK at areas
  cases h : packetTree d with
  | none => simp [h] at top
  | some t => exact transfer ledger t b (by simpa [h] using top) (by simpa [h] using areas) p w inside
#print axioms packet_sound

def batchPackets (rows : List (Ledger × Packet × Box)) : Bool :=
  rows.all fun r => packetTopology r.1 r.2.1 r.2.2 && packetAreaCheck r.2.1 r.2.2

theorem topology_of_batch {rows : List (Ledger × Packet × Box)}
    (ok : batchPackets rows = true) (i : Nat) {l : Ledger} {d : Packet} {b : Box}
    (hi : rows[i]? = some (l, d, b)) : packetTopology l d b = true :=
  (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ok) (l, d, b) (List.mem_of_getElem? hi))).1

theorem area_of_batch {rows : List (Ledger × Packet × Box)}
    (ok : batchPackets rows = true) (i : Nat) {l : Ledger} {d : Packet} {b : Box}
    (hi : rows[i]? = some (l, d, b)) : packetAreaCheck d b = true :=
  (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ok) (l, d, b) (List.mem_of_getElem? hi))).2
end FifthStrict.CropRoute
