import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L8476S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,0] [0],.land 270 8476 3 0,.corner [1,72057594037927936,6,0,9,10,1,4,7,1,4,0] [0]],[0,1,-9,765364058529493,2,-4,-10892756979241246]⟩
def localLedger : Ledger := fun key => if key = (270,8476,3,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10892756979241246),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(765364058529493,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8476S3O0
namespace FifthStrict.CloudRoute.Crop.P270L8476S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,1,11,4,7,2,2,5,1,1,1,1,0,0] [0],.land 270 8476 6 0],[0,1,-6,-16205896293742129,0,-4,-11142568407979756]⟩
def localLedger : Ledger := fun key => if key = (270,8476,6,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-13598483966856393,-11142568407979756),(10225422953944710,10763603109415485),(-16205896293742129,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8476S6O0
namespace FifthStrict.CloudRoute.Crop.P270L8476S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,0] [0],.land 270 8476 7 0],[0,1,-9,326932509909482]⟩
def localLedger : Ledger := fun key => if key = (270,8476,7,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(326932509909482,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8476S7O0
namespace FifthStrict.CloudRoute.Crop.P270L8476S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8476 13 0,.corner [1,72057594037927936,7,0,2,5,1,11,4,7,1,4,0] [0]],[0,1,-9,6343648657780157]⟩
def localLedger : Ledger := fun key => if key = (270,8476,13,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6343648657780157)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8476S13O0
namespace FifthStrict.CloudRoute.Crop.P270L8477S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8477 11 0,.corner [1,72057594037927936,7,0,2,5,1,11,4,7,1,5,0] [0]],[0,1,-9,6108361157695932]⟩
def localLedger : Ledger := fun key => if key = (270,8477,11,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6108361157695932)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8477S11O0
namespace FifthStrict.CloudRoute.Crop.P270L8477S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,1,11,4,7,1,5,0] [0],.land 270 8477 12 0],[0,1,0,-9,6069023475958746,-6,-13347197158879956]⟩
def localLedger : Ledger := fun key => if key = (270,8477,12,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13347197158879956,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6069023475958746)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8477S12O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,4,7,2,0,3,1,1,9,1,0,0] [0],.land 270 8483 0 0,.corner [1,72057594037927936,7,0,9,8,10,1,4,7,2,2,5,1,1,10,1,0,0] [0]],[0,1,-9,783013845613143,2,-4,-13685021174128270]⟩
def localLedger : Ledger := fun key => if key = (270,8483,0,0) then some [(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-13685021174128270),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(783013845613143,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8483S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 8483 2 0,.corner [1,72057594037927936,7,5,1,6,4,7,0,8,0] [0],.corner [1,72057594037927936,7,0,8,5,1,4,7,9,2,1,4,1,1,5,1,0,0] [6,0,5,0,0]],[0,1,-5,9448317110466737,2,-4,-11062178073767282]⟩
def localLedger : Ledger := fun key => if key = (270,8483,2,0) then some [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-11062178073767282),(8610882487532388,9448317110466737),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8483S2O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,4,7,1,5,0] [0],.land 270 8483 5 0],[0,1,-9,38599091398296]⟩
def localLedger : Ledger := fun key => if key = (270,8483,5,0) then some [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(38599091398296,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8483S5O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 8483 10 0,.corner [1,72057594037927936,7,5,1,6,4,7,0,8,0] [0],.corner [1,72057594037927936,8,0,9,5,10,1,11,4,7,2,1,5,1,1,5,1,0,0] [12,5,0,9,2,10,0,0,0,0,0]],[0,1,-5,9415710328588635,2,-4,-11160931565244381]⟩
def localLedger : Ledger := fun key => if key = (270,8483,10,0) then some [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-11160931565244381),(8610882487532388,9415710328588635),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8483S10O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 8483 11 0,.corner [1,72057594037927936,7,5,1,6,4,7,0,8,0] [0],.corner [1,72057594037927936,8,0,9,8,5,1,11,4,7,2,2,6,1,1,5,1,0,0] [0]],[0,1,-5,9448309184131393,2,-4,-11062201852773314]⟩
def localLedger : Ledger := fun key => if key = (270,8483,11,0) then some [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-11062201852773314),(8610882487532388,9448309184131393),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8483S11O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8483 18 0,.corner [1,72057594037927936,7,5,1,6,4,7,0,8,0] [0],.corner [1,72057594037927936,8,0,8,5,1,11,4,7,9,1,2,0] [0]],[0,1,-5,9448317110466737,2,-4,-11062178073767282]⟩
def localLedger : Ledger := fun key => if key = (270,8483,18,0) then some [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-11062178073767282),(8610882487532388,9448317110466737),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8483S18O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,8,10,1,4,7,9,2,0,4,1,1,2,1,0,0] [0],.land 270 8486 0 0],[0,1,-9,3011403588147349]⟩
def localLedger : Ledger := fun key => if key = (270,8486,0,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(3011403588147349,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8486S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,8,10,1,4,7,9,2,0,4,1,1,2,1,0,0] [0],.land 270 8486 1 0],[0,1,-9,2580882522200822]⟩
def localLedger : Ledger := fun key => if key = (270,8486,1,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2580882522200822,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8486S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,10,1,4,7,9,1,2,0] [0],.land 270 8486 3 0,.corner [2,69741539252075008,7,7,0,8,5,1,6,4,0,2316054785852928,6,4,7,0,8,5,1,0] [0]],[0,1,-9,3016129845740297,2,-5,9435826647116203,0,-4,-11050146617290769]⟩
def localLedger : Ledger := fun key => if key = (270,8486,3,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-11050146617290769),(8610882487532388,9435826647116203),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(3016129845740297,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8486S3O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 8486 4 0,.corner [2,69741539252075008,7,7,0,8,5,1,6,4,0,2316054785852928,6,4,7,0,8,5,1,0] [0]],[0,1,-5,9625601850230132]⟩
def localLedger : Ledger := fun key => if key = (270,8486,4,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9625601850230132),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8486S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0029 : List (Ledger × CropRoute.Packet × Box) := [(P270L8476S3O0.localLedger,P270L8476S3O0.packet,P270L8476S3O0.box),(P270L8476S6O0.localLedger,P270L8476S6O0.packet,P270L8476S6O0.box),(P270L8476S7O0.localLedger,P270L8476S7O0.packet,P270L8476S7O0.box),(P270L8476S13O0.localLedger,P270L8476S13O0.packet,P270L8476S13O0.box),(P270L8477S11O0.localLedger,P270L8477S11O0.packet,P270L8477S11O0.box),(P270L8477S12O0.localLedger,P270L8477S12O0.packet,P270L8477S12O0.box),(P270L8483S0O0.localLedger,P270L8483S0O0.packet,P270L8483S0O0.box),(P270L8483S2O0.localLedger,P270L8483S2O0.packet,P270L8483S2O0.box),(P270L8483S5O0.localLedger,P270L8483S5O0.packet,P270L8483S5O0.box),(P270L8483S10O0.localLedger,P270L8483S10O0.packet,P270L8483S10O0.box),(P270L8483S11O0.localLedger,P270L8483S11O0.packet,P270L8483S11O0.box),(P270L8483S18O0.localLedger,P270L8483S18O0.packet,P270L8483S18O0.box),(P270L8486S0O0.localLedger,P270L8486S0O0.packet,P270L8486S0O0.box),(P270L8486S1O0.localLedger,P270L8486S1O0.packet,P270L8486S1O0.box),(P270L8486S3O0.localLedger,P270L8486S3O0.packet,P270L8486S3O0.box),(P270L8486S4O0.localLedger,P270L8486S4O0.packet,P270L8486S4O0.box)]
private theorem batchOK_Part0270Block0029 : CropRoute.batchPackets batchRows_Part0270Block0029 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L8476S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8476S3O0
namespace FifthStrict.CloudRoute.Crop.P270L8476S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8476S6O0
namespace FifthStrict.CloudRoute.Crop.P270L8476S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8476S7O0
namespace FifthStrict.CloudRoute.Crop.P270L8476S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8476S13O0
namespace FifthStrict.CloudRoute.Crop.P270L8477S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8477S11O0
namespace FifthStrict.CloudRoute.Crop.P270L8477S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8477S12O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8483S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8483S2O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8483S5O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8483S10O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8483S11O0
namespace FifthStrict.CloudRoute.Crop.P270L8483S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8483S18O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8486S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8486S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8486S3O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0029 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0029 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8486S4O0
