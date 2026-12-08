import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P460L75S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 460 75 0 0,.corner [1,72057594037927936,9,0,2,12,9,1,3,6,7,11,2,0,4,1,1,2,1,0,2,0,4,1,1,3,1,0,0] [0],.corner [1,72057594037927936,5,0,12,1,3,4,0] [0]],[0,1,-7,8698830222207561,2,-5,6920433669256751]⟩
def localLedger : Ledger := fun key => if key = (460,75,0,0) then some [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(0,21757574346970226),(0,6920433669256751),(-21757574346970227,-10878787173485114),(0,8698830222207561),(-10878787173485114,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P460L75S0O0
namespace FifthStrict.CloudRoute.Crop.P460L75S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,10,11,0,12,9,1,2,2,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,9,11,0,12,9,1,3,6,7,10,2,2,7,1,1,9,1,2,1,5,1,1,1,1,0,0,0] [6,0,0],.corner [1,72057594037927936,5,0,12,1,3,4,0] [0],.corner [1,72057594037927936,5,0,12,1,6,10,0] [0],.corner [1,72057594037927936,8,0,12,9,1,6,4,7,11,2,3,7,1,1,6,1,0,0] [6,0,0],.corner [1,72057594037927936,8,0,12,9,1,3,4,7,11,2,1,4,1,1,9,1,0,2,3,5,1,1,0,1,0,0] [2,6,1,12,0,0,0,0,0],.corner [1,72057594037927936,9,0,12,9,1,3,6,7,10,11,2,1,5,1,1,9,1,0,2,0,4,1,1,7,1,0,0] [6,0,0],.corner [1,72057594037927936,9,0,12,9,1,3,6,7,10,11,2,1,5,1,1,9,1,0,2,0,4,1,1,7,1,0,0] [6,2,0,0,0],.corner [1,72057594037927936,5,0,12,1,3,10,0] [0],.corner [1,72057594037927936,5,0,2,9,3,10,0] [0],.corner [1,72057594037927936,5,0,12,9,3,10,0] [0],.corner [1,72057594037927936,8,0,12,9,1,3,4,10,11,2,0,4,1,1,12,1,0,0] [2,0,0]],[0,1,-3,194541538180782106,0,2,3,4,-8,-5439393586742557,3,3,-8,-8159090380113836,3,3,-8,-4079545190056918,5,-8,-2719696793371279,-8,-5439393586742557,3,6,-8,-8159090380113836,7,7,8,-1,66026219018932111,-8,-4079545190056918,9,-8,-2719696793371279,-8,-5439393586742557,-9,-1076360310941549,-9,-2152720621883098,10,-4,10878787173485113,-9,-4305441243766195,-3,194541538180782106,-8,-10878787173485114,3,0,2,3,11,-9,-2152720621883098,10,-4,10878787173485113,-9,-4305441243766195,-3,194541538180782106,-8,-10878787173485114,-2,127336279536511924]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P460L75S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0460Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P460L75S0O0.localLedger,P460L75S0O0.packet,P460L75S0O0.box),(P460L75S1O0.localLedger,P460L75S1O0.packet,P460L75S1O0.box)]
private theorem batchOK_Part0460Block0000 : CropRoute.batchPackets batchRows_Part0460Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P460L75S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0460Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0460Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P460L75S0O0
namespace FifthStrict.CloudRoute.Crop.P460L75S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0460Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0460Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P460L75S1O0
