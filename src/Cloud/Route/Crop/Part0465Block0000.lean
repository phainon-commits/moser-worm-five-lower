import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P465L70S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,12,9,1,6,10,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,10,0,7,2,8,12,9,1,3,6,4,2,0,4,1,1,7,1,0,2,0,3,1,1,9,1,0,0] [0],.land 465 70 0 0],[0,1,2,-9,-5995335939143681,-5,-8157289300550857]⟩
def localLedger : Ledger := fun key => if key = (465,70,0,0) then some [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8157289300550857,0),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-5995335939143681,0)] else (none)
end FifthStrict.CloudRoute.Crop.P465L70S0O0
namespace FifthStrict.CloudRoute.Crop.P465L70S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,10,0,7,8,2,12,9,1,3,4,10,2,1,8,1,1,8,1,2,3,7,1,1,9,1,0,0,0] [0],.corner [1,72057594037927936,8,0,7,2,12,9,1,3,10,2,0,4,1,1,7,1,0,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P465L70S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0465Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P465L70S0O0.localLedger,P465L70S0O0.packet,P465L70S0O0.box),(P465L70S2O0.localLedger,P465L70S2O0.packet,P465L70S2O0.box)]
private theorem batchOK_Part0465Block0000 : CropRoute.batchPackets batchRows_Part0465Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P465L70S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0465Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0465Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P465L70S0O0
namespace FifthStrict.CloudRoute.Crop.P465L70S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0465Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0465Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P465L70S2O0
