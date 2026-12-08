import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P798L7S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-23117422743655867,-21757574346970227),(4305441243766194,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,5,2,6,3,1,11,4,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,5,0,6,1,11,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,5,2,6,1,11,4,2,3,5,1,1,11,1,0,0] [2,10,0,0,0]],[0,1,-5,8610882487532388,2,-3,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P798L7S0O0
namespace FifthStrict.CloudRoute.Crop.P798L7S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(367860363105478894,396157314113592655),(0,28296951008113761),(-10878787173485114,0),(0,17221764975064777),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(0,21757574346970226),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,5,2,1,4,0] [0],.corner [1,72057594037927936,5,5,0,6,1,8,0] [0]],[0,1,-2,382008838609535774]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P798L7S1O0
namespace FifthStrict.CloudRoute.Crop.P798L39S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(339563412097365133,343100530973379353),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 798 39 0 0,.corner [1,72057594037927936,8,2,7,3,1,11,4,5,0,2,1,5,1,1,3,1,0,0] [0]],[0,1,-9,5930558323831405]⟩
def localLedger : Ledger := fun key => if key = (798,39,0,0) then some [(0,9432317002704587),(339563412097365133,343100530973379353),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(0,10878787173485113),(0,5930558323831405)] else (none)
end FifthStrict.CloudRoute.Crop.P798L39S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0798Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P798L7S0O0.localLedger,P798L7S0O0.packet,P798L7S0O0.box),(P798L7S1O0.localLedger,P798L7S1O0.packet,P798L7S1O0.box),(P798L39S0O0.localLedger,P798L39S0O0.packet,P798L39S0O0.box)]
private theorem batchOK_Part0798Block0000 : CropRoute.batchPackets batchRows_Part0798Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P798L7S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0798Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0798Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P798L7S0O0
namespace FifthStrict.CloudRoute.Crop.P798L7S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0798Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0798Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P798L7S1O0
namespace FifthStrict.CloudRoute.Crop.P798L39S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0798Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0798Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P798L39S0O0
