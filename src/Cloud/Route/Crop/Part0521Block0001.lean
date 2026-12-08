import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P521L301S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,7,10,1,3,4,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,7,10,1,3,5,4,2,0,4,1,1,9,1,0,2,2,5,1,1,5,1,0,0] [0],.land 521 301 2 0],[0,1,2,-9,-3704968018825572,-7,-3220991026742008]⟩
def localLedger : Ledger := fun key => if key = (521,301,2,0) then some [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-5439393586742557),(-3220991026742008,0),(-5439393586742557,0),(-3704968018825572,0)] else (none)
end FifthStrict.CloudRoute.Crop.P521L301S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0521Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P521L301S2O0.localLedger,P521L301S2O0.packet,P521L301S2O0.box)]
private theorem batchOK_Part0521Block0001 : CropRoute.batchPackets batchRows_Part0521Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P521L301S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0521Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0521Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P521L301S2O0
