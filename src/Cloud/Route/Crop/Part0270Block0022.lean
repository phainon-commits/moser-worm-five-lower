import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L8053S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5305678314021329),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,0] [0],.land 270 8053 0 0],[0,1,-9,390085226476203]⟩
def localLedger : Ledger := fun key => if key = (270,8053,0,0) then some [(4716158501352293,5305678314021329),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(390085226476203,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8053S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8054S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5305678314021329),(125567720098504814,127336279536511924),(0,3537118876014220),(-11558711371827934,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,4,7,9,1,2,0] [0],.land 270 8054 0 0],[0,1,-9,2225641465897599]⟩
def localLedger : Ledger := fun key => if key = (270,8054,0,0) then some [(4716158501352293,5305678314021329),(125567720098504814,127336279536511924),(0,3537118876014220),(-11558711371827934,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2225641465897599,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8054S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8055S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,6,4,7,1,1,0] [0],.land 270 8055 0 0],[0,1,-9,653178310947784]⟩
def localLedger : Ledger := fun key => if key = (270,8055,0,0) then some [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(653178310947784,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8055S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8055S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,2,2,6,1,1,10,1,0,0] [0],.land 270 8055 1 0],[0,1,-9,515541821151878]⟩
def localLedger : Ledger := fun key => if key = (270,8055,1,0) then some [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(515541821151878,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8055S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8055S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 270 8055 6 0,.corner [1,72057594037927936,8,0,2,5,1,11,4,7,12,1,4,0] [0]],[0,1,-9,7305375424670528]⟩
def localLedger : Ledger := fun key => if key = (270,8055,6,0) then some [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8055S6O0
namespace FifthStrict.CloudRoute.Crop.P270L8055S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 270 8055 7 0,.corner [1,72057594037927936,7,0,2,1,11,4,7,12,1,2,0] [0],.corner [1,72057594037927936,6,0,2,1,11,4,7,0] [0]],[0,1,-9,6826374730031223,2,-8,-768210333493992]⟩
def localLedger : Ledger := fun key => if key = (270,8055,7,0) then some [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-768210333493992),(4305441243766194,6826374730031223)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8055S7O0
namespace FifthStrict.CloudRoute.Crop.P270L8058S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,2,2,6,1,1,10,1,0,0] [0],.land 270 8058 0 0],[0,1,-9,760311380035554]⟩
def localLedger : Ledger := fun key => if key = (270,8058,0,0) then some [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(760311380035554,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8058S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8058S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 270 8058 4 0,.corner [1,72057594037927936,7,0,2,1,11,4,7,12,1,2,0] [0],.corner [1,72057594037927936,6,0,2,1,11,4,7,0] [0]],[0,1,-9,6849559260912926,2,-8,-804388289732614]⟩
def localLedger : Ledger := fun key => if key = (270,8058,4,0) then some [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-804388289732614),(4305441243766194,6849559260912926)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8058S4O0
namespace FifthStrict.CloudRoute.Crop.P270L8076S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,10,1,6,4,7,0,1,1,0] [0],.land 270 8076 0 0],[0,1,-9,260996208485076]⟩
def localLedger : Ledger := fun key => if key = (270,8076,0,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-2719696793371279,0),(260996208485076,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8076S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8076S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,10,1,6,4,7,0,1,1,0] [0],.land 270 8076 1 0],[0,1,-9,157148965685436]⟩
def localLedger : Ledger := fun key => if key = (270,8076,1,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(157148965685436,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8076S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8076S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,10,1,6,4,7,0,1,2,0] [0],.land 270 8076 2 0],[0,1,-9,47627907931249]⟩
def localLedger : Ledger := fun key => if key = (270,8076,2,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(47627907931249,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8076S2O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,10,1,6,4,7,9,1,1,0] [0],.land 270 8109 0 0],[0,1,-9,2544984149427067]⟩
def localLedger : Ledger := fun key => if key = (270,8109,0,0) then some [(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2544984149427067,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8109S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,10,1,6,4,7,9,1,1,0] [0],.land 270 8109 1 0],[0,1,-9,2544909209529267]⟩
def localLedger : Ledger := fun key => if key = (270,8109,1,0) then some [(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2544909209529267,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8109S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-1359848396685640,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,1,11,4,7,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,1,11,4,7,1,2,0] [0],.land 270 8109 14 0,.corner [1,72057594037927936,7,0,2,1,11,6,4,7,1,2,0] [0]],[0,1,2,0,-9,7818442788043144,3,-7,12657061949101999,-7,11266179607672119,-6,-16073403275008650]⟩
def localLedger : Ledger := fun key => if key = (270,8109,14,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16073403275008650,-13598483966856393),(11266179607672119,12657061949101999),(-1359848396685640,0),(6458161865649291,7818442788043144)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8109S14O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,5,1,11,4,7,0,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,7,0,2,5,1,6,4,2,0,3,1,1,0,1,0,0] [4,8,0,2,0,0,0],.land 270 8109 16 0,.corner [1,72057594037927936,7,2,1,11,6,4,7,0,1,1,0] [0]],[0,1,2,0,-9,5546159162100734,0,-8,-3177195862237635,3,-7,12693056879051765,-7,11361615567519712,-6,-15857913598886346]⟩
def localLedger : Ledger := fun key => if key = (270,8109,16,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-15857913598886346,-13598483966856393),(11361615567519712,12693056879051765),(-5439393586742557,-3177195862237635),(4305441243766194,5546159162100734)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8109S16O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,1,11,4,7,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,1,11,4,7,1,2,0] [0],.land 270 8109 17 0,.corner [1,72057594037927936,7,0,2,1,11,6,4,7,1,2,0] [0]],[0,1,2,0,-9,5624649337558428,3,-7,12679308290109329,-7,11297112491640721,-6,-15999356891375276]⟩
def localLedger : Ledger := fun key => if key = (270,8109,17,0) then some [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-15999356891375276,-13598483966856393),(11297112491640721,12679308290109329),(-2719696793371279,-1359848396685640),(4305441243766194,5624649337558428)] else (none)
end FifthStrict.CloudRoute.Crop.P270L8109S17O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0022 : List (Ledger × CropRoute.Packet × Box) := [(P270L8053S0O0.localLedger,P270L8053S0O0.packet,P270L8053S0O0.box),(P270L8054S0O0.localLedger,P270L8054S0O0.packet,P270L8054S0O0.box),(P270L8055S0O0.localLedger,P270L8055S0O0.packet,P270L8055S0O0.box),(P270L8055S1O0.localLedger,P270L8055S1O0.packet,P270L8055S1O0.box),(P270L8055S6O0.localLedger,P270L8055S6O0.packet,P270L8055S6O0.box),(P270L8055S7O0.localLedger,P270L8055S7O0.packet,P270L8055S7O0.box),(P270L8058S0O0.localLedger,P270L8058S0O0.packet,P270L8058S0O0.box),(P270L8058S4O0.localLedger,P270L8058S4O0.packet,P270L8058S4O0.box),(P270L8076S0O0.localLedger,P270L8076S0O0.packet,P270L8076S0O0.box),(P270L8076S1O0.localLedger,P270L8076S1O0.packet,P270L8076S1O0.box),(P270L8076S2O0.localLedger,P270L8076S2O0.packet,P270L8076S2O0.box),(P270L8109S0O0.localLedger,P270L8109S0O0.packet,P270L8109S0O0.box),(P270L8109S1O0.localLedger,P270L8109S1O0.packet,P270L8109S1O0.box),(P270L8109S14O0.localLedger,P270L8109S14O0.packet,P270L8109S14O0.box),(P270L8109S16O0.localLedger,P270L8109S16O0.packet,P270L8109S16O0.box),(P270L8109S17O0.localLedger,P270L8109S17O0.packet,P270L8109S17O0.box)]
private theorem batchOK_Part0270Block0022 : CropRoute.batchPackets batchRows_Part0270Block0022 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L8053S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8053S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8054S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8054S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8055S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8055S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8055S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8055S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8055S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8055S6O0
namespace FifthStrict.CloudRoute.Crop.P270L8055S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8055S7O0
namespace FifthStrict.CloudRoute.Crop.P270L8058S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8058S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8058S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8058S4O0
namespace FifthStrict.CloudRoute.Crop.P270L8076S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8076S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8076S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8076S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8076S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8076S2O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8109S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8109S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8109S14O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8109S16O0
namespace FifthStrict.CloudRoute.Crop.P270L8109S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0022 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0022 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L8109S17O0
