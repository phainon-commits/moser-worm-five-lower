import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L7611S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 7611 1 0,.corner [1,72057594037927936,5,0,1,11,4,12,0] [0]],[0,1,-5,12757584454512730]⟩
def localLedger : Ledger := fun key => if key = (270,7611,1,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12757584454512730),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7611S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7611S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 7611 2 0,.corner [1,72057594037927936,5,0,1,11,4,12,0] [0]],[0,1,-5,12757584454512730]⟩
def localLedger : Ledger := fun key => if key = (270,7611,2,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12757584454512730),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7611S2O0
namespace FifthStrict.CloudRoute.Crop.P270L7687S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,8,10,1,4,7,2,0,4,1,1,9,1,0,0] [0],.land 270 7687 0 0],[0,1,-9,695968992591267]⟩
def localLedger : Ledger := fun key => if key = (270,7687,0,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-2719696793371279),(695968992591267,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7687S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7688S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(6458161865649291,7534522176590839),(-14278408165199213,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,8,10,1,4,7,2,0,4,1,1,9,1,0,0] [0],.land 270 7688 0 0],[0,1,-9,817140322149506]⟩
def localLedger : Ledger := fun key => if key = (270,7688,0,0) then some [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(6458161865649291,7534522176590839),(-14278408165199213,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(817140322149506,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7688S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,6996342021120065),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,10,1,4,7,1,5,0] [0],.land 270 7691 0 0],[0,1,-9,2899382852455987]⟩
def localLedger : Ledger := fun key => if key = (270,7691,0,0) then some [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,6996342021120065),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-4079545190056918,-2719696793371279),(2899382852455987,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7691S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,6996342021120065),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,2,8,10,1,4,7,2,0,4,1,1,0,1,0,0] [0],.land 270 7691 1 0],[0,1,-9,2875997280886917]⟩
def localLedger : Ledger := fun key => if key = (270,7691,1,0) then some [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,6996342021120065),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-5439393586742557,-4079545190056918),(2875997280886917,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7691S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 7691 2 0,.corner [2,65605582151095040,6,4,7,0,2,5,1,0,6452011886832896,6,4,7,0,8,3,1,0] [0]],[0,1,-5,7470117099039740]⟩
def localLedger : Ledger := fun key => if key = (270,7691,2,0) then some [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(6458161865649291,7470117099039740),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7691S2O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 7691 3 0,.corner [2,65605582151095040,6,4,7,0,2,5,1,0,6452011886832896,6,4,7,0,8,3,1,0] [0]],[0,1,-5,7470115657887860]⟩
def localLedger : Ledger := fun key => if key = (270,7691,3,0) then some [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,7470115657887860),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7691S3O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 7691 4 0,.corner [2,65605582151095040,6,4,7,0,2,5,1,0,6452011886832896,6,4,7,0,8,3,1,0] [0]],[0,1,-5,7318812724806720]⟩
def localLedger : Ledger := fun key => if key = (270,7691,4,0) then some [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(6458161865649291,7318812724806720),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7691S4O0
namespace FifthStrict.CloudRoute.Crop.P270L7693S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4126638688683256,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,4,7,0] [0],.land 270 7693 0 0],[0,1,-9,2499256400250598]⟩
def localLedger : Ledger := fun key => if key = (270,7693,0,0) then some [(4126638688683256,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-4079545190056918,-2719696793371279),(2499256400250598,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7693S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7693S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4126638688683256,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,0,2,10,1,4,7,1,3,0] [0],.land 270 7693 1 0],[0,1,-9,2420318026557988]⟩
def localLedger : Ledger := fun key => if key = (270,7693,1,0) then some [(4126638688683256,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-4079545190056918),(2420318026557988,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7693S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7697S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,8,10,1,4,7,1,6,0] [0],.land 270 7697 3 0],[0,1,-9,3052359683446]⟩
def localLedger : Ledger := fun key => if key = (270,7697,3,0) then some [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-2719696793371279,0),(3052359683446,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7697S3O0
namespace FifthStrict.CloudRoute.Crop.P270L7701S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,8,10,1,4,7,2,0,4,1,1,9,1,0,0] [0],.land 270 7701 0 0],[0,1,-9,572300146823673]⟩
def localLedger : Ledger := fun key => if key = (270,7701,0,0) then some [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-2719696793371279),(572300146823673,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7701S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7784S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,8,10,1,4,7,9,2,0,4,1,1,2,1,0,0] [0],.land 270 7784 0 0],[0,1,-9,2558355156576745]⟩
def localLedger : Ledger := fun key => if key = (270,7784,0,0) then some [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2558355156576745,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7784S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7784S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,2,8,10,1,6,4,7,9,2,0,4,1,1,2,1,0,2,0,3,1,1,6,1,0,0] [0],.land 270 7784 1 0],[0,1,-9,2219989268221264]⟩
def localLedger : Ledger := fun key => if key = (270,7784,1,0) then some [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2219989268221264,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7784S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7785S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,2,8,10,1,6,4,7,9,2,0,4,1,1,2,1,0,2,0,3,1,1,6,1,0,0] [0],.land 270 7785 0 0],[0,1,-9,2156594438138576]⟩
def localLedger : Ledger := fun key => if key = (270,7785,0,0) then some [(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2156594438138576,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L7785S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0007 : List (Ledger × CropRoute.Packet × Box) := [(P270L7611S1O0.localLedger,P270L7611S1O0.packet,P270L7611S1O0.box),(P270L7611S2O0.localLedger,P270L7611S2O0.packet,P270L7611S2O0.box),(P270L7687S0O0.localLedger,P270L7687S0O0.packet,P270L7687S0O0.box),(P270L7688S0O0.localLedger,P270L7688S0O0.packet,P270L7688S0O0.box),(P270L7691S0O0.localLedger,P270L7691S0O0.packet,P270L7691S0O0.box),(P270L7691S1O0.localLedger,P270L7691S1O0.packet,P270L7691S1O0.box),(P270L7691S2O0.localLedger,P270L7691S2O0.packet,P270L7691S2O0.box),(P270L7691S3O0.localLedger,P270L7691S3O0.packet,P270L7691S3O0.box),(P270L7691S4O0.localLedger,P270L7691S4O0.packet,P270L7691S4O0.box),(P270L7693S0O0.localLedger,P270L7693S0O0.packet,P270L7693S0O0.box),(P270L7693S1O0.localLedger,P270L7693S1O0.packet,P270L7693S1O0.box),(P270L7697S3O0.localLedger,P270L7697S3O0.packet,P270L7697S3O0.box),(P270L7701S0O0.localLedger,P270L7701S0O0.packet,P270L7701S0O0.box),(P270L7784S0O0.localLedger,P270L7784S0O0.packet,P270L7784S0O0.box),(P270L7784S1O0.localLedger,P270L7784S1O0.packet,P270L7784S1O0.box),(P270L7785S0O0.localLedger,P270L7785S0O0.packet,P270L7785S0O0.box)]
private theorem batchOK_Part0270Block0007 : CropRoute.batchPackets batchRows_Part0270Block0007 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L7611S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7611S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7611S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7611S2O0
namespace FifthStrict.CloudRoute.Crop.P270L7687S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7687S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7688S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7688S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7691S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7691S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7691S2O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7691S3O0
namespace FifthStrict.CloudRoute.Crop.P270L7691S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7691S4O0
namespace FifthStrict.CloudRoute.Crop.P270L7693S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7693S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7693S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7693S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7697S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7697S3O0
namespace FifthStrict.CloudRoute.Crop.P270L7701S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7701S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7784S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7784S0O0
namespace FifthStrict.CloudRoute.Crop.P270L7784S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7784S1O0
namespace FifthStrict.CloudRoute.Crop.P270L7785S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0007 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0007 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L7785S0O0
