import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P519L37S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,7,1,11,4,5,12,2,1,4,1,1,7,1,0,2,0,4,1,1,4,1,0,0] [0],.land 519 37 0 0,.corner [1,72057594037927936,9,9,2,7,3,1,11,4,5,12,2,0,4,1,1,2,1,0,2,1,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,9,2,3,1,11,8,5,1,2,0] [0]],[0,1,2,-9,6784874599896959,3,-7,6547363402460724,-7,464581970072315]⟩
def localLedger : Ledger := fun key => if key = (519,37,0,0) then some [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(464581970072315,6547363402460724),(-10878787173485114,-5439393586742557),(0,6784874599896959)] else (none)
end FifthStrict.CloudRoute.Crop.P519L37S0O0
namespace FifthStrict.CloudRoute.Crop.P519L37S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 519 37 1 0,.corner [1,72057594037927936,7,2,3,1,11,5,9,0,1,2,0] [0],.corner [1,72057594037927936,7,2,3,1,11,8,5,0,1,1,0] [0]],[0,1,-9,7641753244006502,2,-7,7343155221224613]⟩
def localLedger : Ledger := fun key => if key = (519,37,1,0) then some [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)] else (none)
end FifthStrict.CloudRoute.Crop.P519L37S1O0
namespace FifthStrict.CloudRoute.Crop.P519L37S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,2,7,1,11,4,5,12,9,2,2,6,1,1,11,1,0,0] [0],.land 519 37 2 0,.corner [1,72057594037927936,8,2,7,3,1,11,5,12,9,2,3,7,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,2,3,1,11,5,12,9,1,1,0] [0]],[0,1,2,-9,3211116974630991,3,-7,5584145763949708,-7,120130097324391]⟩
def localLedger : Ledger := fun key => if key = (519,37,2,0) then some [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(120130097324391,5584145763949708),(-10878787173485114,-5439393586742557),(0,3211116974630991)] else (none)
end FifthStrict.CloudRoute.Crop.P519L37S2O0
namespace FifthStrict.CloudRoute.Crop.P519L37S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,3,1,4,0,0] [0],.corner [1,72057594037927936,6,2,3,1,11,5,0,1,1,0] [10,6,12,0,0,0,0],.corner [1,72057594037927936,7,2,7,1,11,5,4,0,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,2,3,1,11,5,0,1,1,0] [0],.corner [1,72057594037927936,7,2,7,1,11,4,5,0,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,2,3,1,11,5,0] [0],.corner [1,72057594037927936,5,2,1,11,4,0,0] [0],.corner [1,72057594037927936,6,2,3,1,11,5,0,1,1,0] [10,0,0]],[0,0,1,2,-6,-16318180760227671,-5,-3229080932824647,-1,11790396253380733,3,-3,21222713256085320,0,0,0,4,5,-7,4305441243766194,0,-4,-23797346941998687,0,-4,-23117422743655867,-5,-2690900777353873,0,6,-5,-2690900777353873,-6,-16318180760227671,-5,-3229080932824647,-1,11790396253380733,7,-3,21222713256085320,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P519L37S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0519Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P519L37S0O0.localLedger,P519L37S0O0.packet,P519L37S0O0.box),(P519L37S1O0.localLedger,P519L37S1O0.packet,P519L37S1O0.box),(P519L37S2O0.localLedger,P519L37S2O0.packet,P519L37S2O0.box),(P519L37S3O0.localLedger,P519L37S3O0.packet,P519L37S3O0.box)]
private theorem batchOK_Part0519Block0000 : CropRoute.batchPackets batchRows_Part0519Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P519L37S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0519Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0519Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P519L37S0O0
namespace FifthStrict.CloudRoute.Crop.P519L37S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0519Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0519Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P519L37S1O0
namespace FifthStrict.CloudRoute.Crop.P519L37S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0519Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0519Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P519L37S2O0
namespace FifthStrict.CloudRoute.Crop.P519L37S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0519Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0519Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P519L37S3O0
