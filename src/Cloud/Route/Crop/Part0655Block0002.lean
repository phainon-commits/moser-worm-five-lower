import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P655L3187S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 655 3187 1 0,.corner [1,72057594037927936,7,0,2,1,9,8,5,11,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,16863061551368032]⟩
def localLedger : Ledger := fun key => if key = (655,3187,1,0) then some [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16863061551368032),(-5439393586742557,0),(6458161865649291,8610882487532388)] else (none)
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
end FifthStrict.CloudRoute.Crop.P655L3187S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(194541538180782106,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(12916323731298582,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,7,2,12,1,3,10,11,2,2,6,1,1,1,1,0,0] [1,5,0,9,0,0,0],.corner [1,72057594037927936,5,7,8,1,10,11,0] [0],.corner [1,72057594037927936,6,2,1,3,5,10,6,2,0,2,1,1,1,1,0,0] [5,0,6,8,0,0,0],.corner [1,72057594037927936,5,2,1,3,10,11,0] [0],.corner [1,72057594037927936,6,6,2,1,3,10,11,2,1,3,1,1,1,1,0,0] [6,5,0,0,5,0,10,4,8,0,0,0,0]],[0,1,2,-7,8610882487532388,3,-9,16145404664123228,-9,15069044353181679,3,-1,66026219018932111,4,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S0O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(194541538180782106,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,7,12,1,10,11,0] [0],.corner [1,72057594037927936,5,7,12,1,5,10,0] [0],.corner [1,72057594037927936,7,2,12,1,3,10,4,6,2,0,3,1,1,12,1,0,0] [5,0,6,0,0],.corner [1,72057594037927936,5,2,1,3,10,11,0] [0],.corner [1,72057594037927936,7,2,12,1,3,10,4,6,2,0,3,1,1,12,1,0,0] [5,0,6,0,2,9,8,12,0,4,1,0,0,0,0,0,0],.corner [1,72057594037927936,8,7,2,12,1,3,10,4,6,2,1,4,1,1,12,1,0,2,0,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,6,7,1,5,10,0] [0],.corner [1,72057594037927936,5,6,7,12,1,10,0] [0],.corner [1,72057594037927936,5,6,7,12,1,5,0] [0],.corner [1,72057594037927936,7,6,2,12,1,3,10,4,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,7,2,1,3,4,0] [0]],[0,1,-7,8610882487532388,2,-8,-5439393586742557,3,4,-8,-5439393586742557,-9,10763603109415485,5,-1,66026219018932111,6,7,8,-7,8610882487532388,-8,-5439393586742557,3,9,-8,-5439393586742557,-9,10763603109415485,10,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S1O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(194541538180782106,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,7,12,1,5,4,0] [0],.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,8,7,8,12,1,3,4,11,6,2,0,4,1,1,8,1,0,0] [2,6,0,5,0,1,4,8,0,0,0,0,0],.corner [1,72057594037927936,7,7,8,12,1,3,4,11,2,0,3,1,1,8,1,0,0] [2,6,0,5,0,0,0],.corner [1,72057594037927936,6,7,8,12,1,3,4,1,3,0] [2,6,0,5,0,8,0,0,0],.corner [1,72057594037927936,8,7,2,12,1,3,5,4,6,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,7,2,1,3,4,0] [0],.corner [1,72057594037927936,5,6,7,12,1,5,0] [0],.corner [1,72057594037927936,6,6,7,12,1,3,4,1,3,0] [2,5,0,6,0,0,0],.corner [1,72057594037927936,6,7,12,1,3,4,11,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,5,7,12,1,3,4,0] [2,6,0,0,0]],[0,1,2,3,4,-8,-8159090380113836,-9,7534522176590839,-3,196310097618789216,5,-7,8610882487532388,4,5,-7,8610882487532388,-8,-5439393586742557,-9,6458161865649291,6,-1,66026219018932111,7,1,8,9,10,-8,-8159090380113836,-9,7534522176590839,-3,196310097618789216,7,-7,8610882487532388,7,-8,-5439393586742557,-9,6458161865649291,6,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S2O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,11,7,12,1,5,0] [0],.corner [1,72057594037927936,5,11,2,1,3,10,0] [0],.corner [1,72057594037927936,7,11,7,2,1,3,5,10,2,1,4,1,1,2,1,0,0] [0]],[0,1,2,-9,8610882487532388,-3,194541538180782106,2,-1,66026219018932111,3,2,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S3O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,7,2,12,1,3,5,6,2,0,4,1,1,2,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,7,7,2,1,3,10,11,6,2,0,3,1,1,2,1,0,0] [5,0,6,0,0],.corner [1,72057594037927936,5,7,2,1,3,6,0] [0],.corner [1,72057594037927936,7,6,7,2,12,1,3,5,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,6,7,2,1,3,10,11,2,1,4,1,1,2,1,0,0] [5,0,6,0,0],.corner [1,72057594037927936,5,6,7,2,1,3,0] [0]],[0,1,2,-9,8610882487532388,-3,194541538180782106,3,-1,66026219018932111,0,4,5,-9,8610882487532388,-3,194541538180782106,6,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S4O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,6,7,12,1,5,0] [0],.corner [1,72057594037927936,5,6,7,1,5,10,0] [0],.corner [1,72057594037927936,5,6,7,2,1,10,0] [0],.corner [1,72057594037927936,7,6,2,12,1,3,10,11,2,1,4,1,1,12,1,0,0] [5,0,6,0,0],.corner [1,72057594037927936,7,6,2,12,1,3,5,10,2,1,4,1,1,12,1,0,0] [10,0,6,5,0,0,0],.corner [1,72057594037927936,5,6,0,7,1,5,0] [0]],[0,1,2,3,-9,12916323731298582,4,-5,8610882487532388,-9,8610882487532388,-3,194541538180782106,0,5,-3,194541538180782106,-1,66026219018932111,6,-2,268821034577080730]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S5O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,11,7,12,1,3,4,1,3,0] [0],.corner [1,72057594037927936,7,11,7,8,12,1,3,4,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,11,7,8,1,3,4,10,2,0,3,1,1,7,1,0,0] [6,0,2,0,0],.corner [1,72057594037927936,7,11,7,8,1,3,4,10,2,0,3,1,1,7,1,0,0] [6,0,2,1,5,0,0,0,0],.corner [1,72057594037927936,6,11,7,8,1,3,4,0] [0],.corner [1,72057594037927936,8,11,7,0,8,12,1,3,4,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,11,7,8,1,3,4,1,3,0] [0],.corner [1,72057594037927936,7,11,7,8,1,3,4,10,2,0,3,1,1,7,1,0,0] [6,0,0],.corner [1,72057594037927936,6,11,7,8,1,3,10,0] [6,0,2,5,0,1,4,0,0,0,0],.corner [1,72057594037927936,6,11,7,8,1,3,10,0] [6,0,2,5,0,0,0],.corner [1,72057594037927936,7,11,7,8,1,3,4,10,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,11,7,0,1,3,0] [0],.corner [1,72057594037927936,6,7,8,12,1,3,4,2,0,4,1,1,8,1,0,0] [2,6,0,10,0,5,0,8,0,0,0],.corner [1,72057594037927936,6,11,7,12,1,3,4,1,4,0] [0],.corner [1,72057594037927936,7,11,7,12,1,3,4,10,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,11,7,1,3,4,10,2,0,3,1,1,7,1,0,0] [6,0,0],.corner [1,72057594037927936,7,11,7,8,1,3,4,10,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,11,6,7,8,1,3,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,11,7,12,1,3,4,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,11,7,1,3,4,10,2,0,2,1,1,7,1,0,0] [6,0,0],.corner [1,72057594037927936,8,11,6,7,8,1,3,4,10,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,6,7,1,3,4,0] [0],.corner [1,72057594037927936,5,11,0,1,3,4,0] [0],.corner [1,72057594037927936,6,6,7,1,3,4,11,1,2,0] [0],.corner [1,72057594037927936,6,11,0,7,1,3,4,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,5,11,7,1,3,4,0] [0],.corner [1,72057594037927936,5,7,1,3,10,11,0] [0],.corner [1,72057594037927936,5,7,1,3,4,11,0] [0],.corner [1,72057594037927936,5,6,7,1,3,10,0] [0],.corner [1,72057594037927936,6,11,7,12,1,3,4,2,2,4,1,1,1,1,0,0] [2,0,0]],[0,1,2,3,4,5,6,-7,8610882487532388,-8,-14958332363542032,7,6,-7,8610882487532388,7,6,-7,8610882487532388,-8,-12238635570170754,-8,-13598483966856393,-8,-16318180760227671,8,9,7,6,-7,8610882487532388,-8,-13598483966856393,-8,-16318180760227671,8,10,11,12,-7,8610882487532388,-8,-13598483966856393,-8,-16318180760227671,-9,16145404664123228,-9,15069044353181679,-9,12916323731298582,2,-5,25832647462597165,-9,8610882487532388,-3,194541538180782106,13,-1,66026219018932111,0,1,14,15,16,17,15,-7,8610882487532388,18,19,-7,8610882487532388,-8,-13598483966856393,-8,-16318180760227671,20,17,15,-7,8610882487532388,21,0,22,23,-6,-27196967933712784,24,25,-6,-27196967933712784,-2,247598321320995409,26,-4,-16318180760227671,22,23,-6,-27196967933712784,26,-4,-16318180760227671,27,-2,247598321320995409,22,23,-6,-27196967933712784,28,-4,-16318180760227671,24,25,-6,-27196967933712784,29,-4,-16318180760227671,-2,247598321320995409,-8,-11558711371827934,-8,-12238635570170754,-3,196310097618789216,-7,8610882487532388,-8,-13598483966856393,-8,-16318180760227671,-9,16145404664123228,-9,15069044353181679,-9,12916323731298582,14,-5,25832647462597165,-9,8610882487532388,-3,194541538180782106,30,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S6O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,7,12,1,3,4,6,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,7,8,12,1,3,4,1,4,0] [6,0,2,5,0,0,0],.corner [1,72057594037927936,7,7,8,12,1,3,4,11,1,4,0] [6,0,2,1,5,0,0,0,0],.corner [1,72057594037927936,7,7,8,1,3,4,11,6,1,2,0] [0],.corner [1,72057594037927936,5,7,0,1,3,4,0] [0],.corner [1,72057594037927936,6,7,8,1,3,4,6,1,2,0] [0],.corner [1,72057594037927936,7,7,8,12,1,3,4,6,1,4,0] [0],.corner [1,72057594037927936,6,7,8,1,3,4,11,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,7,8,1,3,4,11,6,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,7,8,1,3,10,4,6,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,7,12,1,3,4,0] [0],.corner [1,72057594037927936,6,7,8,12,1,3,4,1,4,0] [6,0,2,0,0],.corner [1,72057594037927936,6,7,8,1,3,10,4,2,0,3,1,1,8,1,0,0] [6,0,2,0,0],.corner [1,72057594037927936,6,6,7,12,1,3,4,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,6,7,12,1,3,4,2,1,4,1,1,12,1,0,0] [6,0,0],.corner [1,72057594037927936,7,6,7,12,1,3,4,11,2,1,4,1,1,12,1,0,0] [6,0,2,5,0,1,0,0,0],.corner [1,72057594037927936,7,6,7,8,1,3,4,11,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,7,12,1,3,4,0] [2,6,0,0,0],.corner [1,72057594037927936,5,7,12,1,3,4,0] [2,6,0,5,0,0,0],.corner [1,72057594037927936,6,6,7,8,1,3,4,1,4,0] [0],.corner [1,72057594037927936,7,6,7,8,12,1,3,4,1,5,0] [0],.corner [1,72057594037927936,5,7,12,1,3,4,0] [2,6,0,5,0,1,10,0,4,0,0,0,0],.corner [1,72057594037927936,6,6,7,12,1,3,4,2,1,4,1,1,12,1,0,0] [2,5,0,6,0,0,0],.corner [1,72057594037927936,6,6,7,12,1,3,4,0] [0],.corner [1,72057594037927936,5,6,0,1,3,4,0] [0],.corner [1,72057594037927936,6,6,7,12,1,3,4,1,3,0] [2,5,0,6,0,0,0],.corner [1,72057594037927936,6,7,12,1,3,4,11,1,3,0] [0],.corner [1,72057594037927936,5,11,0,12,1,3,0] [0],.corner [1,72057594037927936,7,6,7,12,1,3,4,11,2,1,4,1,1,12,1,0,0] [0],.corner [1,72057594037927936,7,6,0,7,12,1,3,4,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,6,7,8,12,1,3,4,0] [0],.corner [1,72057594037927936,6,6,7,12,1,3,4,0] [2,0,0],.corner [1,72057594037927936,5,6,7,1,3,4,0] [0],.corner [1,72057594037927936,5,11,0,1,3,4,0] [0],.corner [1,72057594037927936,6,6,7,1,3,4,11,2,0,2,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,11,6,0,1,3,0] [0],.corner [1,72057594037927936,5,7,1,3,4,11,0] [0],.corner [1,72057594037927936,5,7,1,3,4,11,0] [2,0,0],.corner [1,72057594037927936,6,6,7,8,1,3,4,0] [0],.corner [1,72057594037927936,6,6,7,1,3,4,11,1,2,0] [0],.corner [1,72057594037927936,5,6,7,1,3,4,0] [2,0,0],.corner [1,72057594037927936,6,6,7,12,1,3,4,0] [2,5,0,6,0,0,0],.corner [1,72057594037927936,6,7,12,1,3,10,4,2,0,3,1,1,12,1,0,0] [2,6,0,0,0],.corner [1,72057594037927936,7,6,7,8,1,3,10,4,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,6,7,12,1,3,4,1,4,0] [0],.corner [1,72057594037927936,6,6,7,12,1,3,4,2,1,4,1,1,12,1,0,0] [6,0,2,0,0],.corner [1,72057594037927936,8,6,7,8,12,1,3,10,4,2,1,5,1,1,8,1,0,0] [6,0,5,0,2,1,4,0,0,0,0],.corner [1,72057594037927936,8,6,7,8,1,3,10,4,11,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,7,1,3,10,4,0] [0],.corner [1,72057594037927936,6,6,7,1,3,10,4,2,1,3,1,1,1,1,0,0] [6,0,2,0,0]],[0,1,2,3,4,5,-7,8610882487532388,-8,-9518938776799475,4,5,-7,8610882487532388,6,5,-7,8610882487532388,-8,-6799241983428197,-8,-8159090380113836,6,5,-7,8610882487532388,6,5,-7,8610882487532388,-8,-4079545190056918,6,5,-7,8610882487532388,7,5,-7,8610882487532388,-8,-1359848396685640,-8,-2719696793371279,-8,-5439393586742557,8,5,-7,8610882487532388,9,5,-7,8610882487532388,-8,-8159090380113836,6,5,-7,8610882487532388,6,5,-7,8610882487532388,-8,-2719696793371279,-8,-5439393586742557,8,5,-7,8610882487532388,9,5,-7,8610882487532388,-8,-8159090380113836,6,5,-7,8610882487532388,10,5,-7,8610882487532388,-8,-2719696793371279,-8,-5439393586742557,-9,16145404664123228,-9,15069044353181679,-9,12916323731298582,7,-5,25832647462597165,-9,8610882487532388,-3,194541538180782106,0,1,11,12,13,-9,15069044353181679,-9,12916323731298582,7,-5,25832647462597165,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,0,14,15,16,17,18,-7,8610882487532388,-8,-9518938776799475,17,19,-7,8610882487532388,20,19,-7,8610882487532388,-8,-6799241983428197,-8,-8159090380113836,20,19,-7,8610882487532388,21,22,-7,8610882487532388,-8,-4079545190056918,21,0,23,24,25,-6,-27196967933712784,26,-2,247598321320995409,24,-4,-16318180760227671,-9,13992684042240130,-3,196310097618789216,-7,8610882487532388,21,0,23,24,25,-6,-27196967933712784,24,-4,-16318180760227671,26,-2,247598321320995409,24,25,-6,-27196967933712784,24,-4,-16318180760227671,26,-2,247598321320995409,-8,-679924198342820,-9,13992684042240130,-3,196310097618789216,-7,8610882487532388,-8,-1359848396685640,-8,-2719696793371279,-8,-5439393586742557,17,0,27,24,28,-6,-27196967933712784,24,25,-6,-27196967933712784,-2,247598321320995409,29,-4,-16318180760227671,-8,-9518938776799475,-3,196310097618789216,-7,8610882487532388,17,0,24,25,-6,-27196967933712784,24,30,-6,-27196967933712784,-2,247598321320995409,29,-4,-16318180760227671,24,25,-6,-27196967933712784,24,-4,-16318180760227671,24,30,-6,-27196967933712784,24,-4,-16318180760227671,-2,247598321320995409,31,25,-6,-27196967933712784,24,-4,-16318180760227671,24,30,-6,-27196967933712784,24,-4,-16318180760227671,-2,247598321320995409,-8,-6119317785085377,-8,-6799241983428197,-3,196310097618789216,-7,8610882487532388,-8,-8159090380113836,20,0,31,25,-6,-27196967933712784,24,30,-6,-27196967933712784,-2,247598321320995409,32,-4,-16318180760227671,31,25,-6,-27196967933712784,24,30,-6,-27196967933712784,-2,247598321320995409,32,-4,-16318180760227671,-8,-4079545190056918,-3,196310097618789216,-7,8610882487532388,20,0,31,25,-6,-27196967933712784,24,30,-6,-27196967933712784,-2,247598321320995409,32,-4,-16318180760227671,31,25,-6,-27196967933712784,32,-4,-16318180760227671,24,30,-6,-27196967933712784,24,-4,-16318180760227671,-2,247598321320995409,31,25,-6,-27196967933712784,32,-4,-16318180760227671,24,30,-6,-27196967933712784,24,-4,-16318180760227671,-2,247598321320995409,-8,-679924198342820,-8,-1359848396685640,-3,196310097618789216,-7,8610882487532388,-8,-2719696793371279,-8,-5439393586742557,17,0,33,34,-6,-27196967933712784,35,36,-6,-27196967933712784,-2,247598321320995409,37,-4,-16318180760227671,33,36,-6,-27196967933712784,33,25,-6,-27196967933712784,-2,247598321320995409,37,-4,-16318180760227671,-8,-9518938776799475,-3,196310097618789216,-7,8610882487532388,17,0,33,25,-6,-27196967933712784,33,25,-6,-27196967933712784,-2,247598321320995409,38,-4,-16318180760227671,33,25,-6,-27196967933712784,39,25,-6,-27196967933712784,-4,-16318180760227671,33,25,-6,-27196967933712784,40,-4,-16318180760227671,-2,247598321320995409,33,25,-6,-27196967933712784,39,25,-6,-27196967933712784,-4,-16318180760227671,33,25,-6,-27196967933712784,41,-4,-16318180760227671,-2,247598321320995409,-8,-6119317785085377,-8,-6799241983428197,-3,196310097618789216,-7,8610882487532388,-8,-8159090380113836,20,0,33,25,-6,-27196967933712784,33,25,-6,-27196967933712784,-2,247598321320995409,42,-4,-16318180760227671,43,42,-4,-16318180760227671,-8,-4079545190056918,-3,196310097618789216,-7,8610882487532388,44,43,-7,8610882487532388,-8,-2719696793371279,-8,-5439393586742557,-9,16145404664123228,-9,15069044353181679,-9,12916323731298582,45,-5,25832647462597165,-9,8610882487532388,-3,194541538180782106,0,14,11,46,17,11,-7,8610882487532388,17,11,-7,8610882487532388,-8,-8159090380113836,47,-8,-5439393586742557,48,49,-7,8610882487532388,48,49,-7,8610882487532388,-8,-8159090380113836,50,-8,-5439393586742557,-9,16145404664123228,-9,15069044353181679,-9,12916323731298582,45,-5,25832647462597165,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S7O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,7,12,1,3,4,2,2,4,1,1,1,1,0,0] [2,10,0,6,0,1,5,0,9,0,4,12,0,0,0,0,0],.corner [1,72057594037927936,5,11,0,12,1,3,0] [0]],[0,1,-2,268821034577080730]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S8O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,6,7,12,1,3,4,1,3,0] [0],.corner [1,72057594037927936,6,6,7,12,1,3,4,1,4,0] [6,0,0],.corner [1,72057594037927936,6,6,7,12,1,3,4,1,4,0] [6,0,2,0,0],.corner [1,72057594037927936,6,6,7,1,3,4,11,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,6,0,7,12,1,3,4,11,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,6,0,7,12,1,3,4,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,5,6,7,1,3,4,0] [0],.corner [1,72057594037927936,7,6,0,7,1,3,4,11,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,5,6,0,1,3,4,0] [0],.corner [1,72057594037927936,6,6,7,1,3,10,4,2,0,2,1,1,7,1,0,0] [6,0,2,0,0],.corner [1,72057594037927936,6,6,7,12,1,3,4,1,4,0] [0],.corner [1,72057594037927936,5,7,12,1,3,4,0] [2,10,0,6,0,5,0,12,0,4,1,0,0,0,0]],[0,1,2,3,4,5,-7,8610882487532388,4,6,-7,8610882487532388,-8,-8159090380113836,7,6,-7,8610882487532388,7,6,-7,8610882487532388,-8,-2719696793371279,-8,-5439393586742557,4,8,-7,8610882487532388,4,9,-7,8610882487532388,-8,-8159090380113836,7,9,-7,8610882487532388,10,-8,-2719696793371279,-8,-5439393586742557,-9,16145404664123228,-9,15069044353181679,-9,12916323731298582,11,-5,25832647462597165,-9,8610882487532388,-3,194541538180782106,12,-1,66026219018932111,9,-2,268821034577080730]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S9O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,11,0,12,1,10,0] [0]],[0,1,-3,194541538180782106,0,1,-3,194541538180782106,-1,66026219018932111,0,1,-3,194541538180782106,0,1,-3,194541538180782106,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S10O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,5,10,11,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0],.corner [1,72057594037927936,5,0,12,1,10,11,0] [0],.corner [1,72057594037927936,7,0,2,12,1,3,5,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-5,8610882487532388,3,-9,8610882487532388,-3,194541538180782106,0,1,4,-5,8610882487532388,3,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,0,1,2,-5,8610882487532388,3,-9,8610882487532388,-3,194541538180782106,0,1,2,-5,8610882487532388,3,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S11O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,5,4,11,2,0,3,1,1,2,1,0,0] [6,10,0,0,0],.corner [1,72057594037927936,7,0,2,8,1,5,10,11,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,1,5,10,4,11,2,0,4,1,1,2,1,0,0] [6,2,0,5,1,0,9,0,10,0,0,0,0],.corner [1,72057594037927936,5,0,8,1,5,10,0] [0],.corner [1,72057594037927936,7,0,2,12,1,5,4,11,2,0,3,1,1,2,1,0,0] [6,0,0],.corner [1,72057594037927936,5,0,12,1,10,11,0] [0],.corner [1,72057594037927936,8,0,2,12,1,5,10,4,11,2,0,4,1,1,2,1,0,0] [6,2,0,5,1,0,0,0,0]],[0,1,2,-9,8610882487532388,-3,194541538180782106,0,3,4,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,0,5,6,-9,8610882487532388,-3,194541538180782106,0,7,6,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,-2,240524083568966969]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S12O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,11,0,12,1,10,0] [0]],[0,1,-3,194541538180782106,0,1,-3,194541538180782106,-1,66026219018932111,0,1,-3,194541538180782106,0,1,-3,194541538180782106,-1,66026219018932111,-2,268821034577080730]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S13O0
namespace FifthStrict.CloudRoute.Crop.P655L3783S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,12,9,1,10,11,2,1,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,5,10,11,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0],.corner [1,72057594037927936,5,0,12,1,10,11,0] [0],.corner [1,72057594037927936,8,0,7,12,1,3,5,4,11,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,7,0,7,12,1,3,5,4,2,1,4,1,1,12,1,0,0] [0]],[0,1,2,-5,8610882487532388,3,-9,8610882487532388,-3,194541538180782106,0,1,2,-5,8610882487532388,3,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,0,1,4,-5,8610882487532388,3,-9,8610882487532388,-3,194541538180782106,0,1,5,-5,8610882487532388,3,-9,8610882487532388,-3,194541538180782106,-1,66026219018932111,-2,268821034577080730]⟩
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
end FifthStrict.CloudRoute.Crop.P655L3783S14O0
