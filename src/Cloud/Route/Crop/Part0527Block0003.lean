import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L405S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(9149062643003162,9687242798473936),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,5,4,12,2,2,6,1,1,1,1,0,0] [2,0,9,0,1,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L405S0O0
namespace FifthStrict.CloudRoute.Crop.P527L405S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,3,1,5,12,0] [0],.land 527 405 1 0],[0,1,-5,339517368708206]⟩
def localLedger : Ledger := fun key => if key = (527,405,1,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(339517368708206,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L405S1O0
namespace FifthStrict.CloudRoute.Crop.P527L423S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12378143575827807,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 423 0 0,.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,1,5,1,1,7,1,0,0] [0]],[0,1,-5,8336875559867824]⟩
def localLedger : Ledger := fun key => if key = (527,423,0,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8336875559867824),(-21757574346970227,-16318180760227671),(12378143575827807,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L423S0O0
namespace FifthStrict.CloudRoute.Crop.P527L423S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(11839963420357033,12378143575827807),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 423 1 0,.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,1,5,1,1,7,1,0,0] [0]],[0,1,-5,7815167770394120]⟩
def localLedger : Ledger := fun key => if key = (527,423,1,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,7815167770394120),(-21757574346970227,-16318180760227671),(11839963420357033,12378143575827807),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L423S1O0
namespace FifthStrict.CloudRoute.Crop.P527L423S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(11301783264886259,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 423 2 0,.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,1,5,1,1,7,1,0,0] [0]],[0,1,-5,7293787122397348]⟩
def localLedger : Ledger := fun key => if key = (527,423,2,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,7293787122397348),(-21757574346970227,-16318180760227671),(11301783264886259,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L423S2O0
namespace FifthStrict.CloudRoute.Crop.P527L435S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12378143575827807,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 435 0 0,.corner [1,72057594037927936,5,0,7,1,4,6,0] [0]],[0,1,-5,10691254402697645]⟩
def localLedger : Ledger := fun key => if key = (527,435,0,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10691254402697645),(-21757574346970227,-16318180760227671),(12378143575827807,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S0O0
namespace FifthStrict.CloudRoute.Crop.P527L435S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(11839963420357033,12378143575827807),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,7,10,1,4,5,6,2,2,6,1,1,10,1,0,0] [0],.land 527 435 1 0,.corner [1,72057594037927936,5,2,7,1,4,5,0] [0]],[0,1,-6,-21179916718029834,2,-5,10229340725332554,0,-4,-16894866332224491]⟩
def localLedger : Ledger := fun key => if key = (527,435,1,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16894866332224491),(8610882487532388,10229340725332554),(-21179916718029834,-16318180760227671),(11839963420357033,12378143575827807),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S1O0
namespace FifthStrict.CloudRoute.Crop.P527L435S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,1,4,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,4,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,7,1,11,4,12,2,2,5,1,1,1,1,0,0] [10,6,0,2,12,0,0,0,0]],[0,1,-3,3537118876014220,2,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L435S4O0
namespace FifthStrict.CloudRoute.Crop.P527L435S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 435 5 0,.corner [1,72057594037927936,7,9,7,10,1,4,5,12,2,2,6,1,1,1,1,0,0] [0]],[0,1,-5,12492902500092613]⟩
def localLedger : Ledger := fun key => if key = (527,435,5,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12492902500092613),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S5O0
namespace FifthStrict.CloudRoute.Crop.P527L435S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 435 6 0,.corner [1,72057594037927936,5,2,0,7,1,4,0] [0]],[0,1,-5,12103640891916263]⟩
def localLedger : Ledger := fun key => if key = (527,435,6,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12103640891916263),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S6O0
namespace FifthStrict.CloudRoute.Crop.P527L435S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 435 7 0,.corner [1,72057594037927936,9,2,0,9,7,1,11,4,5,6,2,3,8,1,1,1,1,2,2,5,1,1,4,1,0,0,0] [0]],[0,1,-5,12103640891916263]⟩
def localLedger : Ledger := fun key => if key = (527,435,7,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12103640891916263),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S7O0
namespace FifthStrict.CloudRoute.Crop.P527L435S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 435 8 0,.corner [1,72057594037927936,7,2,7,1,11,4,5,6,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,2,0,7,1,11,4,5,6,2,3,7,1,1,11,1,0,0] [0]],[0,1,-9,8371410602962381,2,-5,12103640891916263]⟩
def localLedger : Ledger := fun key => if key = (527,435,8,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12103640891916263),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8371410602962381)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S8O0
namespace FifthStrict.CloudRoute.Crop.P527L435S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 435 12 0,.corner [1,72057594037927936,5,0,7,10,1,4,0] [0]],[0,1,-5,12492813869251946]⟩
def localLedger : Ledger := fun key => if key = (527,435,12,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12492813869251946),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S12O0
namespace FifthStrict.CloudRoute.Crop.P527L435S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 435 13 0,.corner [1,72057594037927936,5,0,9,7,1,4,0] [0]],[0,1,-5,12492810986948185]⟩
def localLedger : Ledger := fun key => if key = (527,435,13,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12492810986948185),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S13O0
namespace FifthStrict.CloudRoute.Crop.P527L435S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 435 14 0,.corner [1,72057594037927936,8,0,7,1,11,4,5,12,9,2,2,6,1,1,11,1,0,0] [0]],[0,1,-5,12492813869251946]⟩
def localLedger : Ledger := fun key => if key = (527,435,14,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12492813869251946),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L435S14O0
namespace FifthStrict.CloudRoute.Crop.P527L441S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 441 5 0,.corner [1,72057594037927936,5,0,2,7,1,4,0] [0]],[0,1,-5,10472469532799986]⟩
def localLedger : Ledger := fun key => if key = (527,441,5,0) then some [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10472469532799986),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L441S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P527L405S0O0.localLedger,P527L405S0O0.packet,P527L405S0O0.box),(P527L405S1O0.localLedger,P527L405S1O0.packet,P527L405S1O0.box),(P527L423S0O0.localLedger,P527L423S0O0.packet,P527L423S0O0.box),(P527L423S1O0.localLedger,P527L423S1O0.packet,P527L423S1O0.box),(P527L423S2O0.localLedger,P527L423S2O0.packet,P527L423S2O0.box),(P527L435S0O0.localLedger,P527L435S0O0.packet,P527L435S0O0.box),(P527L435S1O0.localLedger,P527L435S1O0.packet,P527L435S1O0.box),(P527L435S4O0.localLedger,P527L435S4O0.packet,P527L435S4O0.box),(P527L435S5O0.localLedger,P527L435S5O0.packet,P527L435S5O0.box),(P527L435S6O0.localLedger,P527L435S6O0.packet,P527L435S6O0.box),(P527L435S7O0.localLedger,P527L435S7O0.packet,P527L435S7O0.box),(P527L435S8O0.localLedger,P527L435S8O0.packet,P527L435S8O0.box),(P527L435S12O0.localLedger,P527L435S12O0.packet,P527L435S12O0.box),(P527L435S13O0.localLedger,P527L435S13O0.packet,P527L435S13O0.box),(P527L435S14O0.localLedger,P527L435S14O0.packet,P527L435S14O0.box),(P527L441S5O0.localLedger,P527L441S5O0.packet,P527L441S5O0.box)]
private theorem batchOK_Part0527Block0003 : CropRoute.batchPackets batchRows_Part0527Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L405S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L405S0O0
namespace FifthStrict.CloudRoute.Crop.P527L405S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L405S1O0
namespace FifthStrict.CloudRoute.Crop.P527L423S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L423S0O0
namespace FifthStrict.CloudRoute.Crop.P527L423S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L423S1O0
namespace FifthStrict.CloudRoute.Crop.P527L423S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L423S2O0
namespace FifthStrict.CloudRoute.Crop.P527L435S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S0O0
namespace FifthStrict.CloudRoute.Crop.P527L435S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S1O0
namespace FifthStrict.CloudRoute.Crop.P527L435S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S4O0
namespace FifthStrict.CloudRoute.Crop.P527L435S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S5O0
namespace FifthStrict.CloudRoute.Crop.P527L435S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S6O0
namespace FifthStrict.CloudRoute.Crop.P527L435S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S7O0
namespace FifthStrict.CloudRoute.Crop.P527L435S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S8O0
namespace FifthStrict.CloudRoute.Crop.P527L435S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S12O0
namespace FifthStrict.CloudRoute.Crop.P527L435S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S13O0
namespace FifthStrict.CloudRoute.Crop.P527L435S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L435S14O0
namespace FifthStrict.CloudRoute.Crop.P527L441S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L441S5O0
