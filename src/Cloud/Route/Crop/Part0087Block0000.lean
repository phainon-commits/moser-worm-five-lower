import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P87L17S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(0,10878787173485113),(-1076360310941549,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [2,53359808838572544,4,0,2,1,7,0,18697785199355392,4,0,2,1,4,0] [0],.corner [1,72057594037927936,4,0,2,1,7,0] [0],.corner [1,72057594037927936,5,0,2,1,11,7,0] [0]],[0,1,-1,66026219018932111,2,-3,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P87L17S0O0
namespace FifthStrict.CloudRoute.Crop.P87L17S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(10878787173485113,21757574346970226),(-4305441243766195,0),(-10878787173485114,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60202342547014400,4,0,2,1,7,0,11855251490913536,4,0,2,1,4,0] [0],.corner [2,53359808838572544,4,0,2,1,7,0,18697785199355392,4,0,2,1,4,0] [0],.corner [1,72057594037927936,4,0,2,1,7,0] [0],.corner [1,72057594037927936,5,0,2,10,11,7,0] [10,0,0],.corner [1,72057594037927936,5,0,2,1,11,7,0] [0]],[0,1,2,-1,66026219018932111,0,-7,2152720621883097,-5,-2152720621883098,3,-8,10878787173485113,4,-3,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P87L17S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0087Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P87L17S0O0.localLedger,P87L17S0O0.packet,P87L17S0O0.box),(P87L17S1O0.localLedger,P87L17S1O0.packet,P87L17S1O0.box)]
private theorem batchOK_Part0087Block0000 : CropRoute.batchPackets batchRows_Part0087Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P87L17S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0087Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0087Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P87L17S0O0
namespace FifthStrict.CloudRoute.Crop.P87L17S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0087Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0087Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P87L17S1O0
