import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P80L165S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,5,2,6,10,11,1,3,4,2,2,7,1,1,6,1,2,1,5,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,10,0,9,5,2,10,11,1,3,4,8,2,0,5,1,1,9,1,2,0,4,1,1,9,1,0,0,2,2,5,1,1,4,1,0,0] [0],.land 80 165 0 0],[0,1,2,-9,-8468054248086050,-7,-8001831526597491]⟩
def localLedger : Ledger := fun key => if key = (80,165,0,0) then some [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8001831526597491,0),(0,10878787173485113),(-8468054248086050,0)] else (none)
end FifthStrict.CloudRoute.Crop.P80L165S0O0
namespace FifthStrict.CloudRoute.Crop.P80L165S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,2,1,4,0] [0],.corner [1,72057594037927936,5,0,5,10,11,7,0] [0],.corner [2,49389478805551616,5,0,2,1,3,4,0,22668115232376320,4,0,2,1,4,0] [0],.corner [1,72057594037927936,8,0,5,2,10,1,11,4,8,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-5,-1076360310941549,-2,49519664264199081,3,-3,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P80L165S1O0
namespace FifthStrict.CloudRoute.Crop.P80L165S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,2,10,1,3,7,4,2,0,4,1,1,5,1,0,0] [10,0,9,12,0,5,0,0,0],.corner [1,72057594037927936,7,0,5,2,10,1,7,4,2,0,3,1,1,5,1,0,0] [10,0,9,12,0,6,5,0,0,0,0],.corner [2,49389478805551616,5,0,2,1,3,4,0,22668115232376320,4,0,2,1,4,0] [0],.corner [1,72057594037927936,8,0,9,5,2,10,11,7,4,2,0,4,1,1,9,1,0,0] [10,0,6,0,0]],[0,1,2,-4,1359848396685639,2,-5,-1076360310941549,-2,35371188760142201,3,-3,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P80L165S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0080Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P80L165S0O0.localLedger,P80L165S0O0.packet,P80L165S0O0.box),(P80L165S1O0.localLedger,P80L165S1O0.packet,P80L165S1O0.box),(P80L165S2O0.localLedger,P80L165S2O0.packet,P80L165S2O0.box)]
private theorem batchOK_Part0080Block0000 : CropRoute.batchPackets batchRows_Part0080Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P80L165S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0080Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0080Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P80L165S0O0
namespace FifthStrict.CloudRoute.Crop.P80L165S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0080Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0080Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P80L165S1O0
namespace FifthStrict.CloudRoute.Crop.P80L165S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0080Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0080Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P80L165S2O0
