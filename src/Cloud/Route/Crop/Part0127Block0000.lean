import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P127L359S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,15069044353181679),(0,5439393586742556),(17221764975064777,25832647462597165),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 127 359 1 0,.corner [1,72057594037927936,8,0,9,10,1,11,6,7,8,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,0,9,10,1,11,6,7,4,2,1,5,1,1,10,1,0,0] [0],.corner [4,654782138079232,5,0,9,1,11,4,0,10349849005189632,4,0,2,1,4,0,32506080533135872,5,0,10,1,11,4,0,28546882361523200,4,0,1,11,4,0] [0]],[0,1,-7,19068114000921174,2,-6,4742693930147745,3,-5,14821913466941381]⟩
def localLedger : Ledger := fun key => if key = (127,359,1,0) then some [(9432317002704587,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,14821913466941381),(0,4742693930147745),(17221764975064777,19068114000921174),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P127L359S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0127Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P127L359S1O0.localLedger,P127L359S1O0.packet,P127L359S1O0.box)]
private theorem batchOK_Part0127Block0000 : CropRoute.batchPackets batchRows_Part0127Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P127L359S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0127Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0127Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P127L359S1O0
