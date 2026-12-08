import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P195L228S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 195 228 0 0,.corner [1,72057594037927936,8,0,8,2,1,9,7,10,11,2,0,4,1,1,8,1,0,0] [0]],[0,1,-9,3946972727826013]⟩
def localLedger : Ledger := fun key => if key = (195,228,0,0) then some [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,3946972727826013)] else (none)
end FifthStrict.CloudRoute.Crop.P195L228S0O0
namespace FifthStrict.CloudRoute.Crop.P195L243S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 195 243 0 0,.corner [1,72057594037927936,5,0,5,2,1,7,0] [0]],[0,1,-7,-1668893509595131]⟩
def localLedger : Ledger := fun key => if key = (195,243,0,0) then some [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,-1668893509595131),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P195L243S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0195Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P195L228S0O0.localLedger,P195L228S0O0.packet,P195L228S0O0.box),(P195L243S0O0.localLedger,P195L243S0O0.packet,P195L243S0O0.box)]
private theorem batchOK_Part0195Block0000 : CropRoute.batchPackets batchRows_Part0195Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P195L228S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0195Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0195Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P195L228S0O0
namespace FifthStrict.CloudRoute.Crop.P195L243S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0195Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0195Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P195L243S0O0
