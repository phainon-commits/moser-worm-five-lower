import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical
open FifthStrict
namespace FifthStrict.AngleRoots

def atRoot (id : Nat) : Option Box := do
  let row ← Partition.partGroups[id/32]?
  row.cuts[id%32]?
def ids : List Nat := (List.range 64).map (fun n => 128+2*n) ++ (List.range 64).map (fun n => 640+2*n)
def passed (id : Nat) : Bool := (atRoot id).any Endpoint.extraAngles
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem check : ids.all passed = true := by decide +kernel
theorem size : ids.length = 128 ∧ ids.Nodup := by decide +kernel
theorem whole (id : Nat) (listed : id ∈ ids) (b : Box) (located : atRoot id = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p b) : U4 < normArea5 p w := by
  have ok := (List.all_eq_true.mp check) id listed
  have sound : Endpoint.extraAngles b = true := by simpa [passed,located] using ok
  exact Endpoint.fast_strict b p w (.inr (.inl sound)) inside
#print axioms whole
end FifthStrict.AngleRoots
