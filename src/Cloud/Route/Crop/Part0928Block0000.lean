import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P928L93S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(196310097618789216,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,2,6,12,9,1,8,4,10,2,0,4,1,1,2,1,0,2,0,2,1,1,1,1,0,0] [4,0,9,6,1,0,0,0,0],.corner [1,72057594037927936,5,6,9,1,8,11,0] [0]],[0,1,-2,382008838609535774]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P928L93S0O0
namespace FifthStrict.CloudRoute.Crop.P928L93S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,12,9,1,8,10,11,2,1,4,1,1,9,1,0,0] [6,10,0,2,0,1,0,0,0],.corner [1,72057594037927936,7,2,12,9,1,8,10,11,2,3,6,1,1,8,1,0,0] [6,0,0]],[0,1,-2,382008838609535774]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P928L93S1O0
namespace FifthStrict.CloudRoute.Crop.P928L93S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,1,4,0] [0],.corner [1,72057594037927936,6,10,11,0,12,9,1,2,0,3,1,1,11,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,7,1,8,3,4,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,2,6,7,1,8,10,11,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,6,7,1,8,0] [0]],[0,1,2,3,-9,-8610882487532389,-3,194541538180782106,-1,66026219018932111,4,-2,382008838609535774]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P928L93S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0928Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P928L93S0O0.localLedger,P928L93S0O0.packet,P928L93S0O0.box),(P928L93S1O0.localLedger,P928L93S1O0.packet,P928L93S1O0.box),(P928L93S2O0.localLedger,P928L93S2O0.packet,P928L93S2O0.box)]
private theorem batchOK_Part0928Block0000 : CropRoute.batchPackets batchRows_Part0928Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P928L93S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0928Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0928Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P928L93S0O0
namespace FifthStrict.CloudRoute.Crop.P928L93S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0928Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0928Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P928L93S1O0
namespace FifthStrict.CloudRoute.Crop.P928L93S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0928Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0928Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P928L93S2O0
