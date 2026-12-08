import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P268L33S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 268 33 0 0,.corner [1,72057594037927936,6,9,8,10,1,4,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-5,4239076199657263]⟩
def localLedger : Ledger := fun key => if key = (268,33,0,0) then some [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4239076199657263),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L33S0O0
namespace FifthStrict.CloudRoute.Crop.P268L622S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-16318180760227671,-13598483966856393),(3767261088295419,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 268 622 0 0,.corner [1,72057594037927936,8,0,2,3,10,1,6,4,7,1,4,0] [0]],[0,1,-7,7789827276298802]⟩
def localLedger : Ledger := fun key => if key = (268,622,0,0) then some [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-16318180760227671,-13598483966856393),(3767261088295419,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,7789827276298802),(-2719696793371279,0),(-1614540466412324,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P268L622S0O0
namespace FifthStrict.CloudRoute.Crop.P268L915S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4843621399236968,5381801554707742),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,5,10,1,4,12,2,1,5,1,1,5,1,0,0] [6,0,9,0,0],.corner [1,72057594037927936,7,9,8,5,10,1,4,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,8,5,1,4,12,1,4,0] [0],.corner [1,72057594037927936,8,9,8,5,10,1,4,7,0,2,1,5,1,1,5,1,0,0] [0]],[0,1,2,3,-8,-8159090380113836,-3,10611356628042660,-2,123799160660497704]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L915S0O0
namespace FifthStrict.CloudRoute.Crop.P268L915S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,4843621399236968),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,5,10,1,4,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,9,8,5,10,1,4,12,1,5,0] [0],.corner [1,72057594037927936,7,9,8,5,1,4,7,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,-3,10611356628042660,-2,123799160660497704]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L915S1O0
namespace FifthStrict.CloudRoute.Crop.P268L915S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,5,10,1,4,12,1,5,0] [0],.corner [1,72057594037927936,7,9,8,5,1,4,7,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,9,8,5,1,4,12,1,4,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,8,5,1,4,12,1,4,0] [6,0,0]],[0,1,2,-5,5381801554707742,3,-1,17685594380071100,-3,10611356628042660,0,1,4,-5,5381801554707742,3,-1,17685594380071100,-3,10611356628042660,-2,123799160660497704]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L915S2O0
namespace FifthStrict.CloudRoute.Crop.P268L929S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,6,4,12,1,1,0] [0],.land 268 929 0 0,.corner [1,72057594037927936,7,9,10,1,6,4,7,12,1,3,0] [0]],[0,1,-9,-1889083502576531,2,-7,10269293778922823]⟩
def localLedger : Ledger := fun key => if key = (268,929,0,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10269293778922823),(-10878787173485114,-5439393586742557),(-1889083502576531,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L929S0O0
namespace FifthStrict.CloudRoute.Crop.P268L929S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,10,1,6,4,7,12,1,1,0] [0],.land 268 929 1 0,.corner [1,72057594037927936,7,9,10,1,6,4,7,12,1,3,0] [0]],[0,1,-9,-1906055227700284,2,-7,10771734808902666]⟩
def localLedger : Ledger := fun key => if key = (268,929,1,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10771734808902666),(-10878787173485114,-5439393586742557),(-1906055227700284,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L929S1O0
namespace FifthStrict.CloudRoute.Crop.P268L929S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,6,4,7,0] [6,10,0,12,0,0,0],.corner [1,72057594037927936,7,9,10,1,6,4,7,8,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,6,4,7,8,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,6,4,7,0,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,6,4,7,0,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,1,6,4,7,0,2,1,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,9,1,6,4,7,0] [0],.corner [1,72057594037927936,5,9,1,4,7,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,1,6,4,7,0] [6,10,0,0,0]],[0,1,2,-9,-2152720621883098,3,4,-9,-2152720621883098,-6,-19037877553598949,5,-5,6996342021120065,-8,-8159090380113836,6,7,-8,-8159090380113836,-5,7534522176590839,8,-1,17685594380071100,5,-3,17685594380071100,6,5,-8,-8159090380113836,9,-5,7534522176590839,8,-1,17685594380071100,5,-3,17685594380071100,-2,116724922908469264]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L929S2O0
namespace FifthStrict.CloudRoute.Crop.P268L929S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,9,1,4,7,0] [10,0,5,0,0],.corner [1,72057594037927936,5,9,1,4,7,0,0] [10,0,5,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,1,4,7,0,0] [0],.corner [1,72057594037927936,5,9,1,6,4,7,0] [0],.corner [1,72057594037927936,5,9,10,1,4,7,0] [10,0,5,0,6,9,0,0,0]],[0,1,-8,-8159090380113836,0,-5,7534522176590839,2,-1,17685594380071100,3,-3,17685594380071100,4,3,-8,-8159090380113836,5,-5,7534522176590839,2,-1,17685594380071100,3,-3,17685594380071100,-2,116724922908469264]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L929S3O0
namespace FifthStrict.CloudRoute.Crop.P268L929S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,10,1,6,4,7,0,2,0,3,1,1,10,1,0,0] [0],.land 268 929 4 0,.corner [1,72057594037927936,6,9,1,6,4,7,0,1,1,0] [0]],[0,1,-9,-3119689578739727,2,-7,12306135701529767]⟩
def localLedger : Ledger := fun key => if key = (268,929,4,0) then some [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12306135701529767),(-10878787173485114,-5439393586742557),(-3119689578739727,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L929S4O0
namespace FifthStrict.CloudRoute.Crop.P268L992S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,10,1,4,1,5,0] [0],.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 268 992 0 0],[0,1,2,-9,-2352209188673340,-7,6881678212879391]⟩
def localLedger : Ledger := fun key => if key = (268,992,0,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(6881678212879391,8610882487532388),(-5439393586742557,0),(-2352209188673340,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L992S0O0
namespace FifthStrict.CloudRoute.Crop.P268L992S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,10,1,4,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,10,1,4,7,1,2,0] [0],.land 268 992 1 0],[0,1,2,-9,-2360724234560802,-7,6631574950885028]⟩
def localLedger : Ledger := fun key => if key = (268,992,1,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(6631574950885028,8610882487532388),(-5439393586742557,0),(-2360724234560802,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L992S1O0
namespace FifthStrict.CloudRoute.Crop.P268L992S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,6996342021120065),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,10,1,4,7,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,10,1,4,7,1,2,0] [0],.land 268 992 2 0],[0,1,2,-9,-2550304882170828,-7,6043998594125314]⟩
def localLedger : Ledger := fun key => if key = (268,992,2,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,6996342021120065),(-16318180760227671,-13598483966856393),(6043998594125314,8610882487532388),(-5439393586742557,0),(-2550304882170828,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L992S2O0
namespace FifthStrict.CloudRoute.Crop.P268L992S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,1,2,0] [0],.land 268 992 3 0],[0,1,-9,-4245901494964536]⟩
def localLedger : Ledger := fun key => if key = (268,992,3,0) then some [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4245901494964536,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L992S3O0
namespace FifthStrict.CloudRoute.Crop.P268L992S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,9,5,1,11,4,7,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,9,10,1,11,4,7,2,0,3,1,1,9,1,0,0] [0],.land 268 992 4 0],[0,1,2,-9,-2897354431183820,-7,4337818161919315]⟩
def localLedger : Ledger := fun key => if key = (268,992,4,0) then some [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4337818161919315,8610882487532388),(-5439393586742557,0),(-2897354431183820,0)] else (none)
end FifthStrict.CloudRoute.Crop.P268L992S4O0
namespace FifthStrict.CloudRoute.Crop.P268L992S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,11,4,7,2,0,4,1,1,9,1,0,0] [10,0,9,5,0,2,6,0,0,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,0,9,1,11,4,7,0] [0],.corner [1,72057594037927936,6,0,9,1,11,4,7,0] [12,5,0,9,2,10,0,6,0,0,0,0,0]],[0,1,-1,17685594380071100,2,-3,17685594380071100,3,-2,123799160660497704]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P268L992S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0268Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P268L33S0O0.localLedger,P268L33S0O0.packet,P268L33S0O0.box),(P268L622S0O0.localLedger,P268L622S0O0.packet,P268L622S0O0.box),(P268L915S0O0.localLedger,P268L915S0O0.packet,P268L915S0O0.box),(P268L915S1O0.localLedger,P268L915S1O0.packet,P268L915S1O0.box),(P268L915S2O0.localLedger,P268L915S2O0.packet,P268L915S2O0.box),(P268L929S0O0.localLedger,P268L929S0O0.packet,P268L929S0O0.box),(P268L929S1O0.localLedger,P268L929S1O0.packet,P268L929S1O0.box),(P268L929S2O0.localLedger,P268L929S2O0.packet,P268L929S2O0.box),(P268L929S3O0.localLedger,P268L929S3O0.packet,P268L929S3O0.box),(P268L929S4O0.localLedger,P268L929S4O0.packet,P268L929S4O0.box),(P268L992S0O0.localLedger,P268L992S0O0.packet,P268L992S0O0.box),(P268L992S1O0.localLedger,P268L992S1O0.packet,P268L992S1O0.box),(P268L992S2O0.localLedger,P268L992S2O0.packet,P268L992S2O0.box),(P268L992S3O0.localLedger,P268L992S3O0.packet,P268L992S3O0.box),(P268L992S4O0.localLedger,P268L992S4O0.packet,P268L992S4O0.box),(P268L992S5O0.localLedger,P268L992S5O0.packet,P268L992S5O0.box)]
private theorem batchOK_Part0268Block0000 : CropRoute.batchPackets batchRows_Part0268Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P268L33S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L33S0O0
namespace FifthStrict.CloudRoute.Crop.P268L622S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L622S0O0
namespace FifthStrict.CloudRoute.Crop.P268L915S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L915S0O0
namespace FifthStrict.CloudRoute.Crop.P268L915S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L915S1O0
namespace FifthStrict.CloudRoute.Crop.P268L915S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L915S2O0
namespace FifthStrict.CloudRoute.Crop.P268L929S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L929S0O0
namespace FifthStrict.CloudRoute.Crop.P268L929S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L929S1O0
namespace FifthStrict.CloudRoute.Crop.P268L929S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L929S2O0
namespace FifthStrict.CloudRoute.Crop.P268L929S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L929S3O0
namespace FifthStrict.CloudRoute.Crop.P268L929S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L929S4O0
namespace FifthStrict.CloudRoute.Crop.P268L992S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L992S0O0
namespace FifthStrict.CloudRoute.Crop.P268L992S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L992S1O0
namespace FifthStrict.CloudRoute.Crop.P268L992S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L992S2O0
namespace FifthStrict.CloudRoute.Crop.P268L992S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L992S3O0
namespace FifthStrict.CloudRoute.Crop.P268L992S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L992S4O0
namespace FifthStrict.CloudRoute.Crop.P268L992S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0268Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0268Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P268L992S5O0
