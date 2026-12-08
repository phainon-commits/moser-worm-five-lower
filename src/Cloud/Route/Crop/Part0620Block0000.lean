import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P620L105S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,8,3,1,5,4,0] [0],.land 620 105 0 0,.corner [1,72057594037927936,7,0,9,2,3,1,5,6,0] [0]],[0,1,2,-7,8595276974391595,-7,4365301648861322]⟩
def localLedger : Ledger := fun key => if key = (620,105,0,0) then some [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4365301648861322,8595276974391595),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P620L105S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0620Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P620L105S0O0.localLedger,P620L105S0O0.packet,P620L105S0O0.box)]
private theorem batchOK_Part0620Block0000 : CropRoute.batchPackets batchRows_Part0620Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P620L105S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0620Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0620Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P620L105S0O0
