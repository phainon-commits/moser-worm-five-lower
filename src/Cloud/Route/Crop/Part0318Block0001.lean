import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P318L839S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 318 839 5 0,.corner [1,72057594037927936,6,0,5,1,11,6,4,2,0,3,1,1,5,1,0,0] [0]],[0,1,-5,11867024649797978]⟩
def localLedger : Ledger := fun key => if key = (318,839,5,0) then some [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,11867024649797978),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P318L839S5O0
namespace FifthStrict.CloudRoute.Crop.P318L839S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 318 839 6 0,.corner [1,72057594037927936,6,0,5,1,11,6,4,2,0,3,1,1,5,1,0,0] [0]],[0,1,-5,11868124248682997]⟩
def localLedger : Ledger := fun key => if key = (318,839,6,0) then some [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,11868124248682997),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P318L839S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0318Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P318L839S5O0.localLedger,P318L839S5O0.packet,P318L839S5O0.box),(P318L839S6O0.localLedger,P318L839S6O0.packet,P318L839S6O0.box)]
private theorem batchOK_Part0318Block0001 : CropRoute.batchPackets batchRows_Part0318Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P318L839S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0318Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0318Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P318L839S5O0
namespace FifthStrict.CloudRoute.Crop.P318L839S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0318Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0318Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P318L839S6O0
