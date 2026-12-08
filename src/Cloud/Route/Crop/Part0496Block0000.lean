import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P496L41S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,6,4,0] [0],.corner [1,72057594037927936,5,0,2,5,3,4,0] [0],.corner [1,72057594037927936,6,0,8,12,5,6,4,2,0,3,1,1,8,1,0,0] [2,6,0,0,0],.corner [1,72057594037927936,7,0,8,12,5,6,4,10,2,1,4,1,1,12,1,0,0] [2,0,0],.corner [1,72057594037927936,5,0,8,5,6,10,0] [0]],[0,1,2,3,4,-9,-10763603109415486,-9,-12916323731298583,-2,120262041784483484,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P496L41S0O0
namespace FifthStrict.CloudRoute.Crop.P496L41S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,8,12,5,6,4,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,8,12,5,6,0] [0],.corner [1,72057594037927936,5,0,8,5,6,10,0] [0]],[0,0,1,-3,191004419304767886,0,0,0,2,3,-9,-12916323731298583,-3,196310097618789216,2,-2,134410517288540364,-3,194541538180782106,-3,191004419304767886,-1,66026219018932111,-3,183930181552739446]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P496L41S1O0
namespace FifthStrict.CloudRoute.Crop.P496L41S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,5,6,10,2,0,4,1,1,2,1,0,0] [5,2,0,10,6,0,0,0,0],.corner [1,72057594037927936,5,0,12,5,6,10,0] [0],.corner [1,72057594037927936,5,0,12,9,6,10,0] [0],.corner [1,72057594037927936,6,0,2,12,5,6,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,5,6,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,5,6,10,11,1,1,0] [0]],[0,1,0,0,0,2,3,-8,5439393586742556,4,-9,-7534522176590841,5,-9,-6458161865649292,6,-9,-4305441243766195,-3,196310097618789216,5,-2,120262041784483484,-3,194541538180782106,-3,191004419304767886,-1,66026219018932111,-3,183930181552739446]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P496L41S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0496Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P496L41S0O0.localLedger,P496L41S0O0.packet,P496L41S0O0.box),(P496L41S1O0.localLedger,P496L41S1O0.packet,P496L41S1O0.box),(P496L41S2O0.localLedger,P496L41S2O0.packet,P496L41S2O0.box)]
private theorem batchOK_Part0496Block0000 : CropRoute.batchPackets batchRows_Part0496Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P496L41S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0496Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0496Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P496L41S0O0
namespace FifthStrict.CloudRoute.Crop.P496L41S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0496Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0496Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P496L41S1O0
namespace FifthStrict.CloudRoute.Crop.P496L41S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0496Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0496Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P496L41S2O0
