import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P526L35S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(28296951008113761,42445426512170641),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,2485257044418304,6,0,7,8,1,5,6,2,2,4,1,1,1,1,0,0,40997245134714624,6,7,1,5,4,6,0,2,1,4,1,1,5,1,0,0,24357880132799488,5,0,2,3,1,4,0,4217211725995520,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,0,9,7,3,1,11,4,2,2,6,1,1,3,1,0,0] [6,0,12,0,0]],[0,0,1,-4,-5439393586742557,-2,261746796825052290,0,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P526L35S2O0
namespace FifthStrict.CloudRoute.Crop.P526L43S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(254672559073023850,268821034577080730),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [3,29161108419770112,5,0,2,1,5,4,0,29161108419769856,5,0,2,1,4,6,0,13735377198387968,4,0,7,1,5,0] [0],.land 526 43 0 0,.corner [1,72057594037927936,8,0,2,7,1,11,5,4,12,2,1,5,1,1,7,1,0,0] [0]],[0,1,2,-6,-153321986866081,-4,-5022966265613908]⟩
def localLedger : Ledger := fun key => if key = (526,43,0,0) then some [(14148475504056880,16506554754733027),(254672559073023850,268821034577080730),(0,14148475504056880),(-5022966265613908,0),(6458161865649291,8610882487532388),(-5439393586742557,-153321986866081),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P526L43S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0526Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P526L35S2O0.localLedger,P526L35S2O0.packet,P526L35S2O0.box),(P526L43S0O0.localLedger,P526L43S0O0.packet,P526L43S0O0.box)]
private theorem batchOK_Part0526Block0000 : CropRoute.batchPackets batchRows_Part0526Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P526L35S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0526Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0526Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P526L35S2O0
namespace FifthStrict.CloudRoute.Crop.P526L43S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0526Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0526Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P526L43S0O0
