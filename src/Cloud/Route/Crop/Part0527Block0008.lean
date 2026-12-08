import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L620S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,0,2,3,1,5,12,1,5,0] [2,0,9,0,0],.corner [1,72057594037927936,8,9,0,2,3,1,11,5,12,1,7,0] [0],.corner [1,72057594037927936,5,0,2,1,5,12,0] [0]],[0,1,-3,3537118876014220,2,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L620S9O0
namespace FifthStrict.CloudRoute.Crop.P527L620S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,10,1,8,5,12,2,1,5,1,1,3,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,8,5,12,1,4,0] [0],.land 527 620 13 0],[0,1,2,-8,-10495726121275727,1,0,-3,3537118876014220,1,-1,4716158501352293,-7,13154291773881019,1,-6,-673721210432057,-5,4630867029384343]⟩
def localLedger : Ledger := fun key => if key = (527,620,13,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L620S13O0
namespace FifthStrict.CloudRoute.Crop.P527L620S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 620 20 0,.corner [1,72057594037927936,7,9,2,10,1,8,5,12,1,4,0] [0]],[0,1,-7,13879767630654877]⟩
def localLedger : Ledger := fun key => if key = (527,620,20,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L620S20O0
namespace FifthStrict.CloudRoute.Crop.P527L624S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13454503886769356),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,11,5,0] [0],.corner [1,72057594037927936,8,0,9,2,3,1,11,8,5,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,3,1,11,5,0] [0],.corner [2,26698824953095168,5,0,2,1,11,5,0,45358769084832768,5,0,9,1,11,5,0] [0]],[0,1,0,-8,-2719696793371279,-6,-2719696793371279,2,-3,17685594380071100,3,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L624S0O0
namespace FifthStrict.CloudRoute.Crop.P527L624S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13454503886769356),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,11,5,0] [0],.corner [3,29829084452829184,4,0,7,1,5,0,25050289549562624,7,0,2,3,1,11,8,5,0,17178220035536128,7,0,9,3,1,11,8,5,0] [0],.corner [1,72057594037927936,6,0,9,3,1,11,5,0] [0],.corner [1,72057594037927936,7,0,9,2,7,1,11,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-8,-2719696793371279,-6,-2719696793371279,2,-3,17685594380071100,3,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L624S1O0
namespace FifthStrict.CloudRoute.Crop.P527L624S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,1,11,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,9,1,11,5,0] [0],.land 527 624 2 0],[0,1,2,-9,12989822477217,-5,4617120602169728]⟩
def localLedger : Ledger := fun key => if key = (527,624,2,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,21222713256085320),(-5439393586742557,0),(4617120602169728,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(12989822477217,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L624S2O0
namespace FifthStrict.CloudRoute.Crop.P527L628S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(14530864197710904,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 628 0 0,.corner [1,72057594037927936,5,0,7,1,4,5,0] [0]],[0,1,-5,12281553973899668]⟩
def localLedger : Ledger := fun key => if key = (527,628,0,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12281553973899668),(-10878787173485114,-5439393586742557),(14530864197710904,15069044353181679),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L628S0O0
namespace FifthStrict.CloudRoute.Crop.P527L628S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,1,5,0] [0],.land 527 628 1 0,.corner [1,72057594037927936,5,0,7,1,4,5,0] [0]],[0,1,-6,-10622778791659342,2,-5,11798404923571600]⟩
def localLedger : Ledger := fun key => if key = (527,628,1,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,11798404923571600),(-10622778791659342,-5439393586742557),(13992684042240130,14530864197710904),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L628S1O0
namespace FifthStrict.CloudRoute.Crop.P527L628S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(13454503886769356,13992684042240130),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,1,5,0] [0],.land 527 628 2 0,.corner [1,72057594037927936,5,0,7,1,4,5,0] [0]],[0,1,-6,-9791035277502109,2,-5,11284369826711055]⟩
def localLedger : Ledger := fun key => if key = (527,628,2,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,11284369826711055),(-9791035277502109,-5439393586742557),(13454503886769356,13992684042240130),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L628S2O0
namespace FifthStrict.CloudRoute.Crop.P527L628S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,13454503886769356),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,1,5,0] [0],.corner [1,72057594037927936,5,0,9,10,1,4,0] [0],.land 527 628 3 0,.corner [1,72057594037927936,5,0,7,1,4,5,0] [0]],[0,1,2,-9,172320692110122,-6,-8927997870830144,3,-5,10753436503472675]⟩
def localLedger : Ledger := fun key => if key = (527,628,3,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,10753436503472675),(-8927997870830144,-5439393586742557),(12916323731298582,13454503886769356),(-5439393586742557,0),(172320692110122,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L628S3O0
namespace FifthStrict.CloudRoute.Crop.P527L628S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,13454503886769356),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 628 7 0,.corner [1,72057594037927936,5,0,7,10,1,4,0] [0]],[0,1,-5,12471535261732546]⟩
def localLedger : Ledger := fun key => if key = (527,628,7,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12471535261732546),(-10878787173485114,-5439393586742557),(12916323731298582,13454503886769356),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L628S7O0
namespace FifthStrict.CloudRoute.Crop.P527L628S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,1,5,0] [0],.land 527 628 9 0,.corner [1,72057594037927936,6,0,7,10,1,4,5,1,4,0] [0]],[0,1,-6,-9825069520318103,2,-5,11512702327818739,2,-4,-772951723181687]⟩
def localLedger : Ledger := fun key => if key = (527,628,9,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-772951723181687),(8610882487532388,11512702327818739),(-9825069520318103,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L628S9O0
namespace FifthStrict.CloudRoute.Crop.P527L628S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,1,4,5,0] [0],.land 527 628 10 0],[0,1,-6,-9825063755710580,0,-5,11512695842635275,0,-4,-772961811244852]⟩
def localLedger : Ledger := fun key => if key = (527,628,10,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,-772961811244852),(8610882487532388,11512695842635275),(-9825063755710580,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L628S10O0
namespace FifthStrict.CloudRoute.Crop.P527L640S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15607224508652453,16145404664123228),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,8,5,12,0] [0],.corner [1,72057594037927936,7,9,10,1,8,5,4,12,2,0,3,1,1,10,1,0,0] [0],.land 527 640 0 0],[0,1,2,-9,402082095307578,-8,-9511361740642401]⟩
def localLedger : Ledger := fun key => if key = (527,640,0,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15607224508652453,16145404664123228),(-9511361740642401,-5439393586742557),(402082095307578,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L640S0O0
namespace FifthStrict.CloudRoute.Crop.P527L640S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15607224508652453,16145404664123228),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,9,1,5,12,0] [0],.corner [1,72057594037927936,5,9,10,1,5,12,0] [0],.land 527 640 1 0],[0,1,2,-9,525796337359415,-8,-9665389891930055]⟩
def localLedger : Ledger := fun key => if key = (527,640,1,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15607224508652453,16145404664123228),(-9665389891930055,-5439393586742557),(525796337359415,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L640S1O0
namespace FifthStrict.CloudRoute.Crop.P527L640S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,9,1,5,12,0] [0],.land 527 640 2 0],[0,1,-8,-9519439396934053]⟩
def localLedger : Ledger := fun key => if key = (527,640,2,0) then some [(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-9519439396934053,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L640S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0008 : List (Ledger × CropRoute.Packet × Box) := [(P527L620S9O0.localLedger,P527L620S9O0.packet,P527L620S9O0.box),(P527L620S13O0.localLedger,P527L620S13O0.packet,P527L620S13O0.box),(P527L620S20O0.localLedger,P527L620S20O0.packet,P527L620S20O0.box),(P527L624S0O0.localLedger,P527L624S0O0.packet,P527L624S0O0.box),(P527L624S1O0.localLedger,P527L624S1O0.packet,P527L624S1O0.box),(P527L624S2O0.localLedger,P527L624S2O0.packet,P527L624S2O0.box),(P527L628S0O0.localLedger,P527L628S0O0.packet,P527L628S0O0.box),(P527L628S1O0.localLedger,P527L628S1O0.packet,P527L628S1O0.box),(P527L628S2O0.localLedger,P527L628S2O0.packet,P527L628S2O0.box),(P527L628S3O0.localLedger,P527L628S3O0.packet,P527L628S3O0.box),(P527L628S7O0.localLedger,P527L628S7O0.packet,P527L628S7O0.box),(P527L628S9O0.localLedger,P527L628S9O0.packet,P527L628S9O0.box),(P527L628S10O0.localLedger,P527L628S10O0.packet,P527L628S10O0.box),(P527L640S0O0.localLedger,P527L640S0O0.packet,P527L640S0O0.box),(P527L640S1O0.localLedger,P527L640S1O0.packet,P527L640S1O0.box),(P527L640S2O0.localLedger,P527L640S2O0.packet,P527L640S2O0.box)]
private theorem batchOK_Part0527Block0008 : CropRoute.batchPackets batchRows_Part0527Block0008 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L620S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L620S9O0
namespace FifthStrict.CloudRoute.Crop.P527L620S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L620S13O0
namespace FifthStrict.CloudRoute.Crop.P527L620S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L620S20O0
namespace FifthStrict.CloudRoute.Crop.P527L624S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L624S0O0
namespace FifthStrict.CloudRoute.Crop.P527L624S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L624S1O0
namespace FifthStrict.CloudRoute.Crop.P527L624S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L624S2O0
namespace FifthStrict.CloudRoute.Crop.P527L628S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L628S0O0
namespace FifthStrict.CloudRoute.Crop.P527L628S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L628S1O0
namespace FifthStrict.CloudRoute.Crop.P527L628S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L628S2O0
namespace FifthStrict.CloudRoute.Crop.P527L628S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L628S3O0
namespace FifthStrict.CloudRoute.Crop.P527L628S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L628S7O0
namespace FifthStrict.CloudRoute.Crop.P527L628S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L628S9O0
namespace FifthStrict.CloudRoute.Crop.P527L628S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L628S10O0
namespace FifthStrict.CloudRoute.Crop.P527L640S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L640S0O0
namespace FifthStrict.CloudRoute.Crop.P527L640S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L640S1O0
namespace FifthStrict.CloudRoute.Crop.P527L640S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0008 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0008 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L640S2O0
