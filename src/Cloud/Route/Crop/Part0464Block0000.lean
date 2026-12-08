import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P464L5S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,12,9,1,4,0] [6,0,0],.corner [1,72057594037927936,8,0,8,2,12,9,1,4,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,8,12,9,1,4,0] [0],.corner [1,72057594037927936,7,0,8,2,12,9,1,4,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,8,12,9,1,4,0] [6,0,2,5,0,0,0]],[0,1,2,-5,-8610882487532389,1,2,-5,-8610882487532389,-8,16318180760227669,-9,-10763603109415486,3,-1,9432317002704587,4,-2,127336279536511924]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P464L5S0O0
namespace FifthStrict.CloudRoute.Crop.P464L5S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,12,9,1,4,0] [0],.corner [1,72057594037927936,7,0,8,2,12,9,1,4,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,8,12,9,1,4,1,3,0] [0],.corner [1,72057594037927936,6,0,8,12,9,1,4,1,3,0] [2,6,0,0,0]],[0,0,1,2,-5,-8610882487532389,3,-8,5439393586742556,-9,-15069044353181680,-1,9432317002704587,3,-2,127336279536511924]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P464L5S1O0
namespace FifthStrict.CloudRoute.Crop.P464L5S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(113187804032455044,141484755040568805),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,1,10,11,0,12,2,2,5,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,0,12,9,1,4,0] [0],.corner [1,72057594037927936,5,0,12,9,1,10,0] [0],.corner [1,72057594037927936,9,0,8,2,12,9,3,1,4,10,2,2,7,1,1,12,1,2,0,4,1,1,12,1,0,0,0] [0],.corner [1,72057594037927936,7,0,8,12,9,3,1,4,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,10,0,8,2,12,9,3,1,4,7,10,2,2,7,1,1,12,1,2,0,4,1,1,12,1,0,0,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,0,8,12,9,1,4,1,3,0] [2,6,0,5,0,0,0],.corner [1,72057594037927936,6,0,8,12,9,1,4,1,3,0] [2,6,0,0,0],.corner [1,72057594037927936,5,0,2,3,1,4,0] [0],.corner [1,72057594037927936,6,0,8,12,9,1,10,2,0,3,1,1,8,1,0,0] [6,0,0],.corner [1,72057594037927936,7,0,8,12,9,1,4,10,2,0,3,1,1,8,1,0,0] [6,0,2,10,0,9,12,0,0,0,0]],[0,1,2,-9,-12916323731298583,1,3,4,-5,-8610882487532389,5,4,-5,-8610882487532389,-8,1359848396685639,6,-8,2719696793371278,7,-8,5439393586742556,-9,-15069044353181680,2,-9,-12916323731298583,-1,9432317002704587,8,-9,-8610882487532389,-3,194541538180782106,9,-8,10878787173485113,10,-2,127336279536511924]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P464L5S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0464Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P464L5S0O0.localLedger,P464L5S0O0.packet,P464L5S0O0.box),(P464L5S1O0.localLedger,P464L5S1O0.packet,P464L5S1O0.box),(P464L5S2O0.localLedger,P464L5S2O0.packet,P464L5S2O0.box)]
private theorem batchOK_Part0464Block0000 : CropRoute.batchPackets batchRows_Part0464Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P464L5S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0464Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0464Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P464L5S0O0
namespace FifthStrict.CloudRoute.Crop.P464L5S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0464Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0464Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P464L5S1O0
namespace FifthStrict.CloudRoute.Crop.P464L5S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0464Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0464Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P464L5S2O0
