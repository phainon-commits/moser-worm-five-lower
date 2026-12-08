import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P260L333S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 260 333 3 0],[0,1,-9,-8289140286121458]⟩
def localLedger : Ledger := fun key => if key = (260,333,3,0) then some [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-2719696793371279,0),(-8289140286121458,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P260L333S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0260Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P260L333S3O0.localLedger,P260L333S3O0.packet,P260L333S3O0.box)]
private theorem batchOK_Part0260Block0001 : CropRoute.batchPackets batchRows_Part0260Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P260L333S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0260Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0260Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P260L333S3O0
