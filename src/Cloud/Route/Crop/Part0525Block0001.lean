import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P525L457S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(308613621932240706,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,4,5,6,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,2,7,1,5,0] [0],.corner [1,72057594037927936,5,0,2,1,4,5,0] [0]],[0,1,2,-1,14148475504056880,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L457S1O0
namespace FifthStrict.CloudRoute.Crop.P525L522S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,10,1,4,5,0,2,0,3,1,1,7,1,0,0] [0],.land 525 522 0 0,.corner [1,72057594037927936,6,0,9,2,10,1,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,752397294482368,2,-5,4230288776064338]⟩
def localLedger : Ledger := fun key => if key = (525,522,0,0) then some [(0,9432317002704587),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4230288776064338),(-16318180760227671,-10878787173485114),(752397294482368,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P525L522S0O0
namespace FifthStrict.CloudRoute.Crop.P525L522S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,10,1,4,5,0,2,0,3,1,1,7,1,0,0] [0],.land 525 522 1 0,.corner [1,72057594037927936,6,0,9,2,10,1,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,2936690671769124,2,-5,2385868732000336]⟩
def localLedger : Ledger := fun key => if key = (525,522,1,0) then some [(0,9432317002704587),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2385868732000336),(-21757574346970227,-16318180760227671),(2936690671769124,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P525L522S1O0
namespace FifthStrict.CloudRoute.Crop.P525L534S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4843621399236970,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,7,1,4,5,12,1,1,0] [0],.land 525 534 0 0],[0,1,-7,2080281122596768]⟩
def localLedger : Ledger := fun key => if key = (525,534,0,0) then some [(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(2080281122596768,8610882487532388),(-16318180760227671,-10878787173485114),(-4843621399236970,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P525L534S0O0
namespace FifthStrict.CloudRoute.Crop.P525L693S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2690900777353873,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,7,10,1,4,5,0,2,3,7,1,1,1,1,0,0] [0],.land 525 693 0 0],[0,1,-7,4754432112216523]⟩
def localLedger : Ledger := fun key => if key = (525,693,0,0) then some [(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4754432112216523,8610882487532388),(-8159090380113836,-5439393586742557),(-2690900777353873,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P525L693S0O0
namespace FifthStrict.CloudRoute.Crop.P525L693S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,2,5,1,1,10,1,0,0] [0],.land 525 693 4 0],[0,1,-7,4714842949476145]⟩
def localLedger : Ledger := fun key => if key = (525,693,4,0) then some [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P525L693S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1163S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 1163 2 0,.corner [1,72057594037927936,6,9,10,1,4,5,6,2,1,4,1,1,1,1,0,0] [0]],[0,1,-5,8135517819088238]⟩
def localLedger : Ledger := fun key => if key = (525,1163,2,0) then some [(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8135517819088238),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1163S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1163S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,7,10,1,5,2,2,5,1,1,10,1,0,0] [0],.land 525 1163 3 0,.corner [1,72057594037927936,6,9,10,1,4,5,6,2,1,4,1,1,1,1,0,0] [0]],[0,1,-9,-1983504891500070,2,-5,6918146561221987]⟩
def localLedger : Ledger := fun key => if key = (525,1163,3,0) then some [(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,6918146561221987),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(-1983504891500070,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1163S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,1,4,12,1,3,0] [0],.land 525 1229 1 0],[0,1,-7,1329438830993737]⟩
def localLedger : Ledger := fun key => if key = (525,1229,1,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(1329438830993737,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1229S1O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,7,1,4,5,12,1,3,0] [0],.land 525 1229 2 0],[0,1,-7,1614514525678469]⟩
def localLedger : Ledger := fun key => if key = (525,1229,2,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(1614514525678469,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1229S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,1,4,12,1,3,0] [0],.land 525 1229 3 0],[0,1,-7,494012453205226]⟩
def localLedger : Ledger := fun key => if key = (525,1229,3,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(494012453205226,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1229S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,2,0,3,1,1,2,1,0,0] [0],.land 525 1229 4 0],[0,1,-7,403766081280244]⟩
def localLedger : Ledger := fun key => if key = (525,1229,4,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(403766081280244,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1229S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,4,0] [0],.land 525 1229 5 0],[0,1,-7,1013057714579228]⟩
def localLedger : Ledger := fun key => if key = (525,1229,5,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(1013057714579228,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1229S5O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,1,4,12,1,3,0] [0],.land 525 1229 12 0],[0,1,-7,2067266800537577]⟩
def localLedger : Ledger := fun key => if key = (525,1229,12,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(2067266800537577,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1229S12O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,1,4,12,1,3,0] [0],.land 525 1229 13 0],[0,1,-7,1265307572299982]⟩
def localLedger : Ledger := fun key => if key = (525,1229,13,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(1265307572299982,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1229S13O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,7,1,4,1,4,0] [0],.land 525 1229 14 0],[0,1,-7,638763189260496]⟩
def localLedger : Ledger := fun key => if key = (525,1229,14,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(638763189260496,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1229S14O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0525Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P525L457S1O0.localLedger,P525L457S1O0.packet,P525L457S1O0.box),(P525L522S0O0.localLedger,P525L522S0O0.packet,P525L522S0O0.box),(P525L522S1O0.localLedger,P525L522S1O0.packet,P525L522S1O0.box),(P525L534S0O0.localLedger,P525L534S0O0.packet,P525L534S0O0.box),(P525L693S0O0.localLedger,P525L693S0O0.packet,P525L693S0O0.box),(P525L693S4O0.localLedger,P525L693S4O0.packet,P525L693S4O0.box),(P525L1163S2O0.localLedger,P525L1163S2O0.packet,P525L1163S2O0.box),(P525L1163S3O0.localLedger,P525L1163S3O0.packet,P525L1163S3O0.box),(P525L1229S1O0.localLedger,P525L1229S1O0.packet,P525L1229S1O0.box),(P525L1229S2O0.localLedger,P525L1229S2O0.packet,P525L1229S2O0.box),(P525L1229S3O0.localLedger,P525L1229S3O0.packet,P525L1229S3O0.box),(P525L1229S4O0.localLedger,P525L1229S4O0.packet,P525L1229S4O0.box),(P525L1229S5O0.localLedger,P525L1229S5O0.packet,P525L1229S5O0.box),(P525L1229S12O0.localLedger,P525L1229S12O0.packet,P525L1229S12O0.box),(P525L1229S13O0.localLedger,P525L1229S13O0.packet,P525L1229S13O0.box),(P525L1229S14O0.localLedger,P525L1229S14O0.packet,P525L1229S14O0.box)]
private theorem batchOK_Part0525Block0001 : CropRoute.batchPackets batchRows_Part0525Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P525L457S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L457S1O0
namespace FifthStrict.CloudRoute.Crop.P525L522S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L522S0O0
namespace FifthStrict.CloudRoute.Crop.P525L522S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L522S1O0
namespace FifthStrict.CloudRoute.Crop.P525L534S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L534S0O0
namespace FifthStrict.CloudRoute.Crop.P525L693S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L693S0O0
namespace FifthStrict.CloudRoute.Crop.P525L693S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L693S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1163S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1163S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1163S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1163S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1229S1O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1229S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1229S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1229S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1229S5O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1229S12O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1229S13O0
namespace FifthStrict.CloudRoute.Crop.P525L1229S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1229S14O0
