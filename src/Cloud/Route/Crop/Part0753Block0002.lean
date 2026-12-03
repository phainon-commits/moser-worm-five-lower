import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P753L298S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,3,1,0] [0],.corner [1,72057594037927936,9,0,6,2,12,9,3,1,5,10,2,1,7,1,1,2,1,2,3,6,1,1,3,1,0,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,3,1,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,12,9,1,0] [0],.corner [1,72057594037927936,5,0,2,9,3,10,0] [0],.corner [1,72057594037927936,6,0,2,9,3,1,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,6,2,12,9,1,5,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,9,1,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,9,1,5,1,4,0] [0],.corner [1,72057594037927936,5,0,2,12,9,1,0] [2,0,1,0,0],.corner [1,72057594037927936,8,0,6,2,12,9,1,5,10,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,6,2,12,9,1,5,10,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,0,12,9,1,10,0] [0],.corner [1,72057594037927936,5,0,2,9,1,10,0] [0],.corner [2,63860739689756672,5,0,12,9,1,10,0,8196854348171264,5,0,2,9,1,10,0] [0]],[0,0,0,1,2,3,-7,-8610882487532389,1,-8,2719696793371278,4,-8,5439393586742556,-9,-15069044353181680,5,-9,-12916323731298583,6,-9,-8610882487532389,7,8,-7,-8610882487532389,7,9,-7,-8610882487532389,-8,2719696793371278,10,-8,5439393586742556,11,8,-7,-8610882487532389,11,8,-7,-8610882487532389,-8,2719696793371278,12,9,-7,-8610882487532389,4,-8,8159090380113834,-8,5439393586742556,-9,-15069044353181680,13,-9,-12916323731298583,14,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,15,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S15O0
namespace FifthStrict.CloudRoute.Crop.P753L298S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,3,4,0] [0],.corner [1,72057594037927936,5,0,2,12,3,10,0] [0],.corner [1,72057594037927936,7,0,6,7,12,9,1,5,2,1,5,1,1,7,1,0,0] [5,0,9,0,0],.corner [1,72057594037927936,5,0,12,9,1,4,0] [0],.corner [1,72057594037927936,5,0,2,12,3,4,0] [0],.corner [1,72057594037927936,5,0,12,9,1,10,0] [0]],[0,0,0,1,2,-9,-8610882487532389,3,2,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,0,4,5,-9,-12916323731298583,2,-9,-8610882487532389,6,2,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S16O0
namespace FifthStrict.CloudRoute.Crop.P753L298S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,12,9,1,10,0] [0],.corner [1,72057594037927936,5,0,2,9,3,10,0] [0],.corner [1,72057594037927936,5,0,2,9,1,10,0] [0],.corner [1,72057594037927936,6,0,2,9,3,1,10,2,0,4,1,1,2,1,0,0] [0]],[0,0,0,1,2,-9,-8610882487532389,1,3,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,0,1,4,-9,-8610882487532389,1,3,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S17O0
namespace FifthStrict.CloudRoute.Crop.P753L298S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,3,4,0] [0],.corner [1,72057594037927936,5,0,2,12,3,10,0] [0],.corner [1,72057594037927936,5,0,12,9,1,10,0] [0]],[0,0,0,1,2,-9,-8610882487532389,3,2,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,0,1,2,-9,-8610882487532389,3,2,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S18O0
namespace FifthStrict.CloudRoute.Crop.P753L298S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,12,1,4,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,1,4,0] [0],.corner [1,72057594037927936,8,0,2,12,9,8,1,5,4,2,1,6,1,1,12,1,2,1,5,1,1,9,1,0,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,2,1,5,1,1,7,1,0,0] [0]],[0,0,0,1,2,-9,-8610882487532389,3,2,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,0,4,5,-9,-8610882487532389,3,5,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,297117985585194491]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S19O0
namespace FifthStrict.CloudRoute.Crop.P753L298S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,8,1,5,0] [0],.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,2,1,5,1,1,7,1,0,0] [10,0,0],.corner [1,72057594037927936,8,0,2,12,9,8,1,5,10,2,3,7,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,2,8,1,10,0] [0]],[0,1,1,1,2,3,4,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,297117985585194491]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S20O0
namespace FifthStrict.CloudRoute.Crop.P753L298S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,3,4,0] [0],.corner [1,72057594037927936,5,0,7,8,5,10,0] [0],.corner [1,72057594037927936,7,0,12,9,8,3,5,4,2,0,3,1,1,12,1,0,0] [6,2,0,0,0],.corner [1,72057594037927936,8,0,2,12,9,8,3,5,4,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,8,3,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,3,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,8,3,5,10,2,1,5,1,1,8,1,0,0] [6,2,0,10,5,8,0,0,0,0,0],.corner [1,72057594037927936,6,0,12,9,8,3,4,2,2,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,3,10,0] [0],.corner [1,72057594037927936,5,0,2,12,9,3,0] [0],.corner [1,72057594037927936,8,0,2,12,9,8,3,5,10,2,3,7,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,2,8,3,5,10,2,1,5,1,1,8,1,0,0] [6,2,0,10,0,0,0]],[0,0,0,1,2,-9,-8610882487532389,3,4,-9,-15069044353181680,5,-9,-12916323731298583,6,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,0,1,7,-9,-8610882487532389,8,1,-9,-15069044353181680,9,10,-8,5439393586742556,11,-9,-10763603109415486,-9,-12916323731298583,12,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,297117985585194491]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S21O0
namespace FifthStrict.CloudRoute.Crop.P753L298S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,8,5,0] [0],.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,8,5,10,1,1,0] [10,6,5,0,0,0,0],.corner [1,72057594037927936,8,0,2,12,7,8,1,5,10,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,7,8,5,0] [0],.corner [1,72057594037927936,6,0,2,12,9,8,5,0] [0],.corner [1,72057594037927936,8,0,2,12,9,8,1,5,10,1,2,0] [0],.corner [1,72057594037927936,6,0,2,12,9,8,5,0] [6,2,0,5,0,0,0],.corner [1,72057594037927936,7,0,2,12,7,8,5,10,2,1,5,1,1,12,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,7,0,2,12,7,8,5,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,8,5,10,1,1,0] [0]],[0,1,1,1,2,3,4,-7,-8610882487532389,3,5,-7,-8610882487532389,-8,2719696793371278,6,5,-7,-8610882487532389,7,-8,8159090380113834,-8,5439393586742556,8,-9,-15069044353181680,9,-9,-12916323731298583,10,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S22O0
namespace FifthStrict.CloudRoute.Crop.P753L298S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,7,8,4,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,5,4,2,1,5,1,1,12,1,0,0] [6,5,1,0,9,0,0,0,0],.corner [1,72057594037927936,7,0,2,12,7,8,5,4,2,1,4,1,1,12,1,0,0] [6,5,1,0,0,0,0],.corner [1,72057594037927936,7,0,2,12,9,8,5,4,2,0,3,1,1,2,1,0,0] [6,5,1,0,2,0,0,0,0],.corner [1,72057594037927936,7,0,2,7,8,5,4,10,2,1,4,1,1,7,1,0,0] [5,6,1,0,2,0,4,0,0,0,0],.corner [1,72057594037927936,9,0,2,12,7,8,1,3,4,10,2,1,5,1,1,12,1,0,2,1,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,9,8,5,4,10,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,7,8,1,3,4,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,5,4,1,3,0] [0],.corner [1,72057594037927936,5,0,2,12,9,3,0] [0],.corner [1,72057594037927936,8,0,2,7,8,1,3,4,10,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,9,7,8,5,10,2,2,7,1,1,9,1,2,3,5,1,1,5,1,0,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,3,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,5,10,1,3,0] [0],.corner [1,72057594037927936,8,0,2,7,9,8,1,3,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,5,10,1,1,0] [0],.corner [1,72057594037927936,5,0,7,8,5,10,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,5,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,5,10,0] [0],.corner [1,72057594037927936,6,0,2,7,8,5,10,2,0,3,1,1,2,1,0,0] [6,5,0,0,0]],[0,0,0,1,2,3,4,-8,5439393586742556,-9,-15069044353181680,5,6,7,-7,-8610882487532389,-8,2719696793371278,8,9,-7,-8610882487532389,10,9,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,11,12,-7,-8610882487532389,11,13,-7,-8610882487532389,-8,2719696793371278,14,15,-7,-8610882487532389,16,17,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,-9,-10763603109415486,-9,-12916323731298583,18,14,19,-7,-8610882487532389,-8,2719696793371278,14,20,-7,-8610882487532389,14,17,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,21,-9,-6458161865649292,18,-9,-4305441243766195,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,0,1,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S23O0
namespace FifthStrict.CloudRoute.Crop.P753L298S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,1,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,9,8,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,9,8,5,1,5,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,1,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,12,9,8,5,1,3,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,1,5,1,3,0] [0],.corner [1,72057594037927936,8,0,2,12,7,8,1,5,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,12,9,1,0] [0],.corner [1,72057594037927936,6,0,2,12,9,8,5,0] [0],.corner [1,72057594037927936,8,0,2,12,9,8,1,5,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,8,5,10,2,0,3,1,1,2,1,0,0] [6,5,2,0,1,0,0,0,0],.corner [1,72057594037927936,7,0,2,12,9,8,5,10,2,0,3,1,1,2,1,0,0] [6,2,0,5,1,0,9,8,0,0,0,0,0],.corner [1,72057594037927936,7,0,2,12,7,8,5,10,2,0,4,1,1,2,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,6,0,2,7,8,5,10,2,0,3,1,1,2,1,0,0] [6,0,0],.corner [1,72057594037927936,7,0,2,12,7,8,1,5,2,0,4,1,1,2,1,0,0] [5,2,0,6,1,0,0,0,0],.corner [1,72057594037927936,5,0,2,9,8,1,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,1,10,0] [0],.corner [1,72057594037927936,5,0,2,12,8,5,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,8,5,10,2,0,3,1,1,2,1,0,0] [6,2,0,5,1,0,8,0,0,0,0],.corner [1,72057594037927936,6,0,2,7,8,5,10,2,0,3,1,1,2,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,5,0,12,7,8,1,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,1,5,2,0,3,1,1,2,1,0,0] [5,2,0,0,0],.corner [1,72057594037927936,6,0,2,12,7,8,1,2,0,3,1,1,2,1,0,0] [5,2,0,1,0,6,0,0,0],.corner [1,72057594037927936,7,0,2,12,7,8,1,10,2,0,3,1,1,2,1,0,0] [5,2,0,0,0],.corner [1,72057594037927936,7,0,2,12,9,7,8,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,1,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,9,8,1,5,10,1,3,0] [0],.corner [1,72057594037927936,8,0,2,12,7,8,1,5,10,2,2,6,1,1,7,1,0,0] [5,2,0,0,0],.corner [1,72057594037927936,8,0,2,12,9,7,8,5,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,1,2,0] [5,2,0,1,0,6,8,0,0,0,0],.corner [1,72057594037927936,7,0,2,12,9,7,8,5,2,2,6,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,12,1,10,0] [0],.corner [1,72057594037927936,8,0,2,12,9,8,1,5,10,2,2,6,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,1,2,0] [5,0,0],.corner [1,72057594037927936,8,0,2,12,9,7,8,5,10,2,2,6,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,1,2,0] [0],.corner [1,72057594037927936,6,0,2,7,8,1,10,1,2,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,7,8,10,0] [5,2,0,6,0,0,0],.corner [1,72057594037927936,6,0,12,7,8,1,5,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,0,2,12,7,1,0] [0],.corner [1,72057594037927936,5,0,12,9,8,1,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,1,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,12,7,8,1,5,10,2,1,4,1,1,7,1,0,0] [5,6,8,0,0,0,0],.corner [1,72057594037927936,7,0,12,7,8,1,5,10,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,7,8,1,5,10,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,1,10,2,0,3,1,1,2,1,0,0] [2,0,5,1,0,6,0,0,0],.corner [1,72057594037927936,8,0,2,12,7,8,1,5,10,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,7,8,3,1,10,2,3,7,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,9,7,8,1,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,12,3,10,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,1,1,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,1,10,2,0,3,1,1,2,1,0,0] [2,0,5,1,0,6,0,12,0,0,0],.corner [1,72057594037927936,5,0,12,9,1,10,0] [0],.corner [1,72057594037927936,7,0,2,12,7,8,1,10,2,3,5,1,1,8,1,0,2,0,2,1,1,10,1,0,0] [5,2,0,1,0,6,0,0,0],.corner [1,72057594037927936,7,0,2,12,7,8,1,10,2,2,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,2,1,5,1,1,7,1,0,0] [5,2,0,1,0,0,0],.corner [1,72057594037927936,7,0,2,7,8,1,5,10,2,1,5,1,1,7,1,0,0] [5,0,0],.corner [1,72057594037927936,6,0,2,7,8,1,10,2,2,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,8,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,7,1,10,0] [0],.corner [1,72057594037927936,5,0,2,7,8,10,0] [5,0,0]],[0,0,0,1,2,-7,-8610882487532389,1,3,-7,-8610882487532389,-8,2719696793371278,4,5,-7,-8610882487532389,6,5,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,7,2,-7,-8610882487532389,7,3,-7,-8610882487532389,-8,2719696793371278,8,9,-7,-8610882487532389,10,9,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,-9,-15069044353181680,11,12,-8,5439393586742556,13,-9,-10763603109415486,-9,-12916323731298583,14,-9,-8610882487532389,15,2,-7,-8610882487532389,15,2,-7,-8610882487532389,-8,2719696793371278,16,3,-7,-8610882487532389,6,5,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,17,2,-7,-8610882487532389,7,2,-7,-8610882487532389,-8,2719696793371278,18,3,-7,-8610882487532389,10,9,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,-9,-15069044353181680,17,19,-7,-8610882487532389,17,20,-7,-8610882487532389,-8,2719696793371278,17,20,-7,-8610882487532389,21,-8,8159090380113834,-8,5439393586742556,22,-9,-10763603109415486,-9,-12916323731298583,22,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,0,0,23,24,25,-2,332489174345336692,-8,1359848396685639,26,-9,-16145404664123229,-3,196310097618789216,27,-7,-8610882487532389,0,25,28,7,28,-2,332489174345336692,-8,4079545190056917,-9,-16145404664123229,-3,196310097618789216,3,-7,-8610882487532389,-8,2719696793371278,8,5,-7,-8610882487532389,29,5,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,30,31,-7,-8610882487532389,32,33,-7,-8610882487532389,-8,2719696793371278,34,9,-7,-8610882487532389,35,9,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,-9,-15069044353181680,36,37,-7,-8610882487532389,38,37,-7,-8610882487532389,-8,2719696793371278,34,20,-7,-8610882487532389,8,20,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,39,40,-7,-8610882487532389,41,-8,2719696793371278,39,20,-7,-8610882487532389,21,-8,8159090380113834,-8,5439393586742556,-9,-10763603109415486,-9,-12916323731298583,22,-9,-8610882487532389,0,23,42,43,44,45,-6,27196967933712782,-4,16318180760227669,-2,332489174345336692,-8,1359848396685639,46,47,48,49,50,51,52,-7,-12916323731298583,-5,-12916323731298583,50,53,-5,-12916323731298583,-8,2039772595028458,-1,70742377520284405,28,54,53,-5,-12916323731298583,55,-8,2039772595028458,-1,70742377520284405,-9,-15607224508652455,48,-6,27196967933712782,-4,16318180760227669,-2,332489174345336692,-8,1359848396685639,-9,-16145404664123229,-3,196310097618789216,27,-7,-8610882487532389,0,45,44,45,-6,27196967933712782,-4,16318180760227669,43,44,45,-6,27196967933712782,-4,16318180760227669,-2,332489174345336692,44,-8,4079545190056917,47,48,44,49,-9,-15607224508652455,50,-6,27196967933712782,-4,16318180760227669,-2,332489174345336692,7,10,7,-6,27196967933712782,-4,16318180760227669,48,44,50,-6,27196967933712782,-4,16318180760227669,-2,332489174345336692,-8,4079545190056917,-9,-16145404664123229,-3,196310097618789216,2,-7,-8610882487532389,-8,2719696793371278,56,3,-7,-8610882487532389,8,5,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,57,31,-7,-8610882487532389,0,7,28,-2,332489174345336692,7,28,-2,332489174345336692,-8,4079545190056917,17,58,-2,332489174345336692,7,58,-2,332489174345336692,-8,4079545190056917,-9,-13992684042240132,-3,196310097618789216,33,-7,-8610882487532389,-8,2719696793371278,0,7,48,18,50,-6,27196967933712782,-4,16318180760227669,-2,332489174345336692,8,-8,6799241983428195,34,-9,-13992684042240132,-3,196310097618789216,3,-7,-8610882487532389,35,9,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,-9,-15069044353181680,59,19,-7,-8610882487532389,60,37,-7,-8610882487532389,-8,2719696793371278,61,20,-7,-8610882487532389,34,20,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,61,62,-7,-8610882487532389,61,37,-7,-8610882487532389,-8,2719696793371278,61,20,-7,-8610882487532389,63,20,-7,-8610882487532389,-8,8159090380113834,-8,5439393586742556,-9,-10763603109415486,-9,-12916323731298583,64,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S24O0
namespace FifthStrict.CloudRoute.Crop.P753L298S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,3,4,0] [0],.corner [1,72057594037927936,5,0,2,12,3,10,0] [0],.corner [1,72057594037927936,5,0,2,7,3,10,0] [0],.corner [1,72057594037927936,6,0,12,9,8,3,4,2,2,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,7,8,3,4,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,12,9,8,5,0] [0],.corner [1,72057594037927936,5,0,2,12,9,3,0] [0],.corner [1,72057594037927936,5,0,2,7,8,4,0] [0],.corner [1,72057594037927936,6,0,12,9,8,3,4,2,2,5,1,1,8,1,0,0] [2,0,0],.corner [1,72057594037927936,5,0,2,7,3,4,0] [0],.corner [1,72057594037927936,5,0,12,9,8,10,0] [0],.corner [1,72057594037927936,5,0,2,7,3,10,0] [10,0,0]],[0,0,0,1,2,3,-9,-6458161865649292,3,-9,-4305441243766195,-9,-8610882487532389,4,1,-9,-15069044353181680,5,6,-7,-8610882487532389,2,-8,2719696793371278,7,-8,5439393586742556,2,-9,-10763603109415486,-9,-12916323731298583,2,3,-9,-6458161865649292,3,-9,-4305441243766195,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,0,0,0,8,9,1,-9,-15069044353181680,10,11,-7,-8610882487532389,2,-8,2719696793371278,7,-8,5439393586742556,2,-9,-10763603109415486,-9,-12916323731298583,12,-9,-8610882487532389,-1,66026219018932111,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S25O0
namespace FifthStrict.CloudRoute.Crop.P753L298S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(32636361520455339,43515148693940453),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,8,5,0] [0],.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,7,8,4,0] [0]],[0,1,1,1,2,-3,194541538180782106,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S26O0
namespace FifthStrict.CloudRoute.Crop.P753L298S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(32636361520455339,43515148693940453),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,7,8,5,0] [0],.corner [1,72057594037927936,6,12,9,1,10,11,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,2,7,8,4,0] [0]],[0,1,1,2,-3,191004419304767886,-3,183930181552739446,-2,325414936593308252]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L298S27O0
namespace FifthStrict.CloudRoute.Crop.P753L403S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,12,1,0] [0],.land 753 403 0 0],[0,1,-5,-13749909758135366]⟩
def localLedger : Ledger := fun key => if key = (753,403,0,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S0O0
namespace FifthStrict.CloudRoute.Crop.P753L403S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,11,6,2,12,9,3,1,5,2,0,4,1,1,11,1,0,2,0,4,1,1,9,1,0,0] [0],.land 753 403 1 0],[0,1,-5,-14444875709017625]⟩
def localLedger : Ledger := fun key => if key = (753,403,1,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S1O0
namespace FifthStrict.CloudRoute.Crop.P753L403S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,12,9,1,3,4,2,0,4,1,1,6,1,0,0] [0],.land 753 403 2 0],[0,1,-7,-16865252102226785]⟩
def localLedger : Ledger := fun key => if key = (753,403,2,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-16865252102226785,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S2O0
