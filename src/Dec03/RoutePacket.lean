import Dec03.DirectRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.DirectRoute

structure Packet where
  actions : Array String
  code : List Nat

def parseAction (text : String) : Option Plan := do
  match text.splitOn ":" with
  | ["k",index] => return .known (← index.toNat?)
  | ["h",ps,ls,ss,os] =>
    return .land (← ps.toNat?, ← ls.toNat?, ← ss.toNat?, ← os.toNat?)
  | _ => return .area (← FullHigh.parseRule text)

def parseStep (actions : Array String) (stack : List Plan) (n : Nat) : Option (List Plan) := do
  if n < 9 then
    let r :: l :: rest := stack | none
    return .split n l r :: rest
  else
    let entry ← actions[n-9]?
    let rule ← parseAction entry
    return rule :: stack

def decodePacket (d : Packet) : Option Plan := do
  let [t] ← d.code.foldlM (parseStep d.actions) [] | none
  return t

def packetCheck (v : Snapshot) (known : List Box) (part : Nat) (b : Box) (d : Packet) : Bool :=
  match decodePacket d with
  | none => false
  | some t => valid (shardLedger v part) known t b

theorem packet_root (v : Snapshot) (known : List Box) (g j : Nat) (b : Box) (d : Packet)
    (ok : packetCheck v known (32*g+j) b d = true) : RootPass known v g j b := by
  unfold packetCheck at ok
  cases h : decodePacket d with
  | none => simp [h] at ok
  | some t => exact ⟨t,by simpa only [h] using ok⟩

theorem snapshot_transport (a z : Snapshot) (known : List Box) (signed : Endpoint.AllClear known)
    (plans : ∀ k b, a.lookup k = some b →
      ∃ t, valid (shardLedger z k.1) known t b = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : a.has (nativeCoord p)) :
    U4 < normArea5 p w ∨ z.has (nativeCoord p) := by
  obtain ⟨k,b,src,inside⟩ := hit
  obtain ⟨t,ok⟩ := plans k b src
  exact to_snapshot z _ known signed t b ok p w inside
#print axioms packet_root
#print axioms snapshot_transport
end FifthStrict.DirectRoute

