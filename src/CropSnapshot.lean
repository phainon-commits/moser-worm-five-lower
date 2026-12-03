import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CropRoute

def SourcePackets (source dest : Snapshot) : Prop :=
  ∀ key b, source.lookup key = some b → ∃ packet : Packet,
    packetTopology dest.lookup packet b = true ∧ packetAreaOK packet b

theorem snapshot_transport (source dest : Snapshot) (proofs : SourcePackets source dest)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : source.has (nativeCoord p)) :
    U4 < normArea5 p w ∨ dest.has (nativeCoord p) := by
  obtain ⟨key,b,found,hit⟩ := inside
  obtain ⟨packet,top,area⟩ := proofs key b found
  exact packet_sound dest.lookup packet b top area p w hit
#print axioms snapshot_transport
end FifthStrict.CropRoute
