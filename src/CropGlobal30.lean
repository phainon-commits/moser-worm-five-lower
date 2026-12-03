import CropShard30
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CropIntegerSnapshot.Block0030_000
namespace FifthStrict.CropShard30
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def globalLedger (shards : Nat → Ledger) : Ledger := fun k => shards k.1 k

theorem target_part (k : Endpoint.Key) (b : Box) (h : target k = some b) : k.1 = 30 := by
  simp [target, CropIntegerSnapshot.ledger, targetRows, List.findSome?] at h
  aesop

theorem global_shard (src dst : Nat → Ledger)
    (source30 : src 30 = source) (target30 : dst 30 = target)
    (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : ∃ k b, k.1 = 30 ∧ globalLedger src k = some b ∧ Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ member (nativeCoord p) (globalLedger dst) := by
  obtain ⟨k,b,part,found,inside⟩ := hit
  have localFound : source k = some b := by simpa [globalLedger,part,source30] using found
  rcases shard p w ⟨k,b,localFound,inside⟩ with yes | ⟨j,z,found,placed⟩
  · exact .inl yes
  · have jp : j.1 = 30 := target_part j z found
    exact .inr ⟨j,z,by simpa [globalLedger,jp,target30] using found,placed⟩
#print axioms global_shard
end FifthStrict.CropShard30
