import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P386L1978S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,8,5,1,10,2,0,3,1,1,0,1,0,0] [0],.land 386 1978 2 0,.corner [1,72057594037927936,7,4,0,8,2,1,6,10,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,-7,-1154310054443957,-7,-8354630551038769]⟩
def localLedger : Ledger := fun key => if key = (386,1978,2,0) then some [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8354630551038769,-1154310054443957),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1978S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0386Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P386L1978S2O0.localLedger,P386L1978S2O0.packet,P386L1978S2O0.box)]
private theorem batchOK_Part0386Block0006 : CropRoute.batchPackets batchRows_Part0386Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P386L1978S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1978S2O0
