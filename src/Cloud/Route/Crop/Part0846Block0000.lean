import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P846L561S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(389083076361564214,396157314113592655),(14148475504056880,15032755223060435),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,1,11,4,8,5,1,1,0] [6,0,0],.corner [1,72057594037927936,8,0,9,2,3,1,11,4,8,2,1,5,1,1,2,1,0,0] [0]],[0,1,-2,392620195237578434]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P846L561S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0846Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P846L561S0O0.localLedger,P846L561S0O0.packet,P846L561S0O0.box)]
private theorem batchOK_Part0846Block0000 : CropRoute.batchPackets batchRows_Part0846Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P846L561S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0846Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0846Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P846L561S0O0
