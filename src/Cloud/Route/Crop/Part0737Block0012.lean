import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P737L2543S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2543 9 0,.corner [1,72057594037927936,7,11,2,1,3,8,5,10,2,1,5,1,1,1,1,0,0] [0]],[0,1,-7,-1715851281901828]⟩
def localLedger : Ledger := fun key => if key = (737,2543,9,0) then some [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S9O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2543 10 0,.corner [1,72057594037927936,9,0,11,2,12,1,3,8,5,10,2,2,7,1,1,12,1,2,1,5,1,1,1,1,0,0,0] [0]],[0,1,-7,-1716075381019286]⟩
def localLedger : Ledger := fun key => if key = (737,2543,10,0) then some [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1716075381019286),(-5439393586742557,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S10O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,12,9,1,5,0] [0],.land 737 2543 11 0,.corner [1,72057594037927936,5,11,2,12,1,5,0] [0]],[0,1,-9,-16150819792315179,2,-7,-2045975943227191]⟩
def localLedger : Ledger := fun key => if key = (737,2543,11,0) then some [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,-2045975943227191),(-10878787173485114,-5439393586742557),(-16150819792315179,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S11O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0737Block0012 : List (Ledger × CropRoute.Packet × Box) := [(P737L2543S9O0.localLedger,P737L2543S9O0.packet,P737L2543S9O0.box),(P737L2543S10O0.localLedger,P737L2543S10O0.packet,P737L2543S10O0.box),(P737L2543S11O0.localLedger,P737L2543S11O0.packet,P737L2543S11O0.box)]
private theorem batchOK_Part0737Block0012 : CropRoute.batchPackets batchRows_Part0737Block0012 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P737L2543S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0012 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0012 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S9O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0012 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0012 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S10O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0012 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0012 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S11O0
