import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P705L116S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,7,9,1,10,0] [0],.corner [1,72057594037927936,5,11,6,12,1,10,0] [0],.corner [1,72057594037927936,9,11,6,7,12,9,1,3,4,10,2,0,4,1,1,6,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,11,6,7,1,10,0] [0],.corner [1,72057594037927936,6,11,6,7,9,1,10,0] [0]],[0,1,2,3,3,-8,-16318180760227671,-6,-5439393586742557,-9,-7534522176590841,3,-9,-6458161865649292,-2,318340698841279812,0,4,3,-9,-6458161865649292,-2,318340698841279812,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P705L116S0O0
namespace FifthStrict.CloudRoute.Crop.P705L116S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,11,0,6,2,12,9,1,5,10,2,1,6,1,1,6,1,2,1,5,1,1,2,1,0,0,0] [6,2,0,10,0,0,0],.corner [1,72057594037927936,8,11,0,6,2,1,3,5,10,2,2,6,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,10,11,0,12,9,1,2,0,3,1,1,11,1,0,0] [0],.corner [1,72057594037927936,8,11,0,6,2,12,1,5,10,2,1,5,1,1,6,1,0,0] [6,2,0,0,0],.corner [1,72057594037927936,9,11,6,2,12,9,1,4,5,10,2,1,5,1,1,2,1,0,2,3,5,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,0,2,1,4,10,0] [0],.corner [1,72057594037927936,8,11,0,6,2,1,3,5,10,2,2,6,1,1,2,1,0,0] [10,6,0,0,0]],[0,1,-1,66026219018932111,2,2,3,4,5,-9,-4305441243766195,-2,332489174345336692,-3,196310097618789216,-3,194541538180782106,6,-1,66026219018932111,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P705L116S1O0
namespace FifthStrict.CloudRoute.Crop.P705L116S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,6,2,1,3,4,10,2,1,5,1,1,2,1,0,0] [6,0,2,1,0,0,0],.corner [1,72057594037927936,5,11,2,1,3,10,0] [0],.corner [1,72057594037927936,7,11,6,2,1,3,4,10,2,1,5,1,1,2,1,0,0] [1,2,0,0,0]],[0,1,-1,66026219018932111,2,1,-1,66026219018932111,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P705L116S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0705Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P705L116S0O0.localLedger,P705L116S0O0.packet,P705L116S0O0.box),(P705L116S1O0.localLedger,P705L116S1O0.packet,P705L116S1O0.box),(P705L116S2O0.localLedger,P705L116S2O0.packet,P705L116S2O0.box)]
private theorem batchOK_Part0705Block0000 : CropRoute.batchPackets batchRows_Part0705Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P705L116S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0705Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0705Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P705L116S0O0
namespace FifthStrict.CloudRoute.Crop.P705L116S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0705Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0705Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P705L116S1O0
namespace FifthStrict.CloudRoute.Crop.P705L116S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0705Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0705Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P705L116S2O0
