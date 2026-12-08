import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P911L3370S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(424454265121706416,438602740625763297),(201615775932810547,205152894808824767),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-2719696793371279,0),(10763603109415485,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,5,0,6,1,8,0] [0],.corner [1,72057594037927936,5,5,0,12,1,4,0] [0],.corner [2,47274974469668096,6,8,5,0,6,12,1,0,24782619568259840,6,4,5,0,6,12,1,0] [0]],[0,1,2,-1,14148475504056880,-2,431528502873734856]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P911L3370S0O0
namespace FifthStrict.CloudRoute.Crop.P911L3370S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,5,2,1,4,8,0] [0],.corner [1,72057594037927936,7,2,5,6,12,1,4,8,2,2,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,2,12,1,4,8,5,2,1,4,1,1,1,1,0,0] [0],.corner [2,53359808838572544,4,0,12,1,4,0,18697785199355392,4,0,2,1,4,0] [0],.land 911 3370 1 0,.corner [1,72057594037927936,7,2,12,1,7,4,8,5,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,5,0,6,12,1,4,8,1,5,0] [0],.corner [1,72057594037927936,4,0,12,1,4,0] [0],.corner [2,49638941319622912,4,0,12,1,4,0,22418652718305024,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,5,12,1,4,8,0] [0]],[0,1,2,3,4,-9,12519495355172309,-8,-1793927126193805,5,-7,14606927473401402,-7,12501082478167797,-6,-22471129715962391,3,-5,13132520292418399,6,7,8,-1,14148475504056880,-6,-27196967933712784,9,7,8,-1,14148475504056880,-6,-27196967933712784,-2,445676978377791737,-4,-21280155316520054]⟩
def localLedger : Ledger := fun key => if key = (911,3370,1,0) then some [(9432317002704587,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,205152894808824767),(-21757574346970227,-21280155316520054),(12916323731298582,13132520292418399),(-22471129715962391,-21757574346970227),(12501082478167797,14606927473401402),(-1793927126193805,0),(12519495355172309,12916323731298582)] else (none)
end FifthStrict.CloudRoute.Crop.P911L3370S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0911Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P911L3370S0O0.localLedger,P911L3370S0O0.packet,P911L3370S0O0.box),(P911L3370S1O0.localLedger,P911L3370S1O0.packet,P911L3370S1O0.box)]
private theorem batchOK_Part0911Block0003 : CropRoute.batchPackets batchRows_Part0911Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P911L3370S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L3370S0O0
namespace FifthStrict.CloudRoute.Crop.P911L3370S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L3370S1O0
