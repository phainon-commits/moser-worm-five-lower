import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P262L96S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,5,1,11,4,7,12,1,2,0] [0],.land 262 96 1 0],[0,1,-7,201934201531889]⟩
def localLedger : Ledger := fun key => if key = (262,96,1,0) then some [(14148475504056880,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P262L96S1O0
namespace FifthStrict.CloudRoute.Crop.P262L101S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(12969435878718806,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 101 0 0,.corner [1,72057594037927936,9,9,2,5,3,1,11,4,7,12,2,0,4,1,1,2,1,0,2,0,3,1,1,11,1,0,0] [0]],[0,1,-9,3934093874043614]⟩
def localLedger : Ledger := fun key => if key = (262,101,0,0) then some [(12969435878718806,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,3934093874043614)] else (none)
end FifthStrict.CloudRoute.Crop.P262L101S0O0
namespace FifthStrict.CloudRoute.Crop.P262L101S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 101 5 0,.corner [1,72057594037927936,8,9,2,3,1,6,4,7,12,1,2,0] [0]],[0,1,-7,4034542880708426]⟩
def localLedger : Ledger := fun key => if key = (262,101,5,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4034542880708426),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P262L101S5O0
namespace FifthStrict.CloudRoute.Crop.P262L101S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 101 8 0,.corner [1,72057594037927936,8,0,2,3,1,11,6,4,7,1,2,0] [0]],[0,1,-7,4034219342111195]⟩
def localLedger : Ledger := fun key => if key = (262,101,8,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4034219342111195),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P262L101S8O0
namespace FifthStrict.CloudRoute.Crop.P262L121S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 121 1 0,.corner [1,72057594037927936,8,0,2,3,1,11,6,4,7,2,0,4,1,1,2,1,0,0] [0],.corner [4,27125435950363904,6,2,1,6,4,7,0,2,2,5,1,1,4,1,0,0,31714309004309504,5,0,2,3,1,4,0,5934404618225664,5,0,2,1,4,7,0,7283444465028864,5,0,2,5,1,4,0] [0]],[0,1,-9,3448789581077871,2,-7,3392279854105507]⟩
def localLedger : Ledger := fun key => if key = (262,121,1,0) then some [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,3392279854105507),(-5439393586742557,0),(0,3448789581077871)] else (none)
end FifthStrict.CloudRoute.Crop.P262L121S1O0
namespace FifthStrict.CloudRoute.Crop.P262L122S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(15327515129394953,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-1614540466412324,-1076360310941549),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,5,1,11,6,4,12,0] [0],.land 262 122 0 0,.corner [1,72057594037927936,7,9,2,5,1,11,4,12,0] [0],.corner [1,72057594037927936,9,9,2,3,1,11,6,4,7,12,2,0,4,1,1,2,1,0,2,0,3,1,1,6,1,0,0] [0]],[0,1,2,-9,2999805197811006,-8,-9698210684862450,3,-7,2908601180461260]⟩
def localLedger : Ledger := fun key => if key = (262,122,0,0) then some [(15327515129394953,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-1614540466412324,-1076360310941549),(-16318180760227671,-13598483966856393),(0,2908601180461260),(-9698210684862450,-5439393586742557),(0,2999805197811006)] else (none)
end FifthStrict.CloudRoute.Crop.P262L122S0O0
namespace FifthStrict.CloudRoute.Crop.P262L122S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 122 1 0,.corner [1,72057594037927936,9,0,2,3,10,1,11,6,4,7,2,1,5,1,1,3,1,0,2,0,3,1,1,6,1,0,0] [0]],[0,1,-7,4202585513460516]⟩
def localLedger : Ledger := fun key => if key = (262,122,1,0) then some [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4202585513460516),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P262L122S1O0
namespace FifthStrict.CloudRoute.Crop.P262L122S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 122 2 0,.corner [1,72057594037927936,7,0,2,3,1,11,4,7,1,4,0] [0],.corner [1,72057594037927936,8,0,2,3,1,11,6,4,7,0] [0]],[0,1,-9,3416837802729573,2,-7,4202581190004874]⟩
def localLedger : Ledger := fun key => if key = (262,122,2,0) then some [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4202581190004874),(-5439393586742557,0),(0,3416837802729573)] else (none)
end FifthStrict.CloudRoute.Crop.P262L122S2O0
namespace FifthStrict.CloudRoute.Crop.P262L122S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 122 3 0,.corner [1,72057594037927936,9,0,2,3,10,1,11,6,4,7,2,1,5,1,1,3,1,0,2,0,3,1,1,6,1,0,0] [0]],[0,1,-7,3617290500128043]⟩
def localLedger : Ledger := fun key => if key = (262,122,3,0) then some [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,3617290500128043),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P262L122S3O0
namespace FifthStrict.CloudRoute.Crop.P262L122S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 122 4 0,.corner [1,72057594037927936,8,0,2,3,1,11,6,4,7,2,0,4,1,1,2,1,0,0] [0]],[0,1,-9,3416837802729573,1,-7,3617286897248341]⟩
def localLedger : Ledger := fun key => if key = (262,122,4,0) then some [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,3617286897248341),(-5439393586742557,0),(0,3416837802729573)] else (none)
end FifthStrict.CloudRoute.Crop.P262L122S4O0
namespace FifthStrict.CloudRoute.Crop.P262L127S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(-269090077735388,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,1,11,4,12,2,2,6,1,1,5,1,0,0] [0],.land 262 127 0 0,.corner [1,72057594037927936,8,0,2,5,1,11,4,7,12,1,4,0] [0],.corner [1,72057594037927936,9,0,9,2,3,1,11,6,4,7,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0]],[0,1,2,-9,2805308781135711,3,-7,4230842898962489,-7,455853633706501]⟩
def localLedger : Ledger := fun key => if key = (262,127,0,0) then some [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(-269090077735388,0),(-13598483966856393,-10878787173485114),(455853633706501,4230842898962489),(-5439393586742557,-2719696793371279),(0,2805308781135711)] else (none)
end FifthStrict.CloudRoute.Crop.P262L127S0O0
namespace FifthStrict.CloudRoute.Crop.P262L127S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 127 3 0,.corner [1,72057594037927936,7,0,2,3,1,11,4,7,1,4,0] [0]],[0,1,-9,3967350615419939]⟩
def localLedger : Ledger := fun key => if key = (262,127,3,0) then some [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,3967350615419939)] else (none)
end FifthStrict.CloudRoute.Crop.P262L127S3O0
namespace FifthStrict.CloudRoute.Crop.P262L127S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 127 4 0,.corner [1,72057594037927936,8,0,2,3,1,11,4,7,12,2,0,4,1,1,2,1,0,0] [0]],[0,1,-9,4186745092563158]⟩
def localLedger : Ledger := fun key => if key = (262,127,4,0) then some [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4186745092563158)] else (none)
end FifthStrict.CloudRoute.Crop.P262L127S4O0
namespace FifthStrict.CloudRoute.Crop.P262L129S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,5,1,11,4,7,12,1,2,0] [0],.land 262 129 0 0],[0,1,-7,532945171263918]⟩
def localLedger : Ledger := fun key => if key = (262,129,0,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(532945171263918,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P262L129S0O0
namespace FifthStrict.CloudRoute.Crop.P262L129S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,5,1,11,4,7,12,1,2,0] [0],.land 262 129 1 0],[0,1,-7,209851889964776]⟩
def localLedger : Ledger := fun key => if key = (262,129,1,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(209851889964776,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P262L129S1O0
namespace FifthStrict.CloudRoute.Crop.P262L132S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 262 132 0 0,.corner [1,72057594037927936,7,0,2,5,1,11,4,12,1,4,0] [0],.corner [1,72057594037927936,8,0,9,2,1,11,6,4,12,2,2,6,1,1,1,1,0,0] [0]],[0,1,-9,3455162354694585,2,-7,2839377611596844]⟩
def localLedger : Ledger := fun key => if key = (262,132,0,0) then some [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(0,2839377611596844),(-5439393586742557,-2719696793371279),(0,3455162354694585)] else (none)
end FifthStrict.CloudRoute.Crop.P262L132S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0262Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P262L96S1O0.localLedger,P262L96S1O0.packet,P262L96S1O0.box),(P262L101S0O0.localLedger,P262L101S0O0.packet,P262L101S0O0.box),(P262L101S5O0.localLedger,P262L101S5O0.packet,P262L101S5O0.box),(P262L101S8O0.localLedger,P262L101S8O0.packet,P262L101S8O0.box),(P262L121S1O0.localLedger,P262L121S1O0.packet,P262L121S1O0.box),(P262L122S0O0.localLedger,P262L122S0O0.packet,P262L122S0O0.box),(P262L122S1O0.localLedger,P262L122S1O0.packet,P262L122S1O0.box),(P262L122S2O0.localLedger,P262L122S2O0.packet,P262L122S2O0.box),(P262L122S3O0.localLedger,P262L122S3O0.packet,P262L122S3O0.box),(P262L122S4O0.localLedger,P262L122S4O0.packet,P262L122S4O0.box),(P262L127S0O0.localLedger,P262L127S0O0.packet,P262L127S0O0.box),(P262L127S3O0.localLedger,P262L127S3O0.packet,P262L127S3O0.box),(P262L127S4O0.localLedger,P262L127S4O0.packet,P262L127S4O0.box),(P262L129S0O0.localLedger,P262L129S0O0.packet,P262L129S0O0.box),(P262L129S1O0.localLedger,P262L129S1O0.packet,P262L129S1O0.box),(P262L132S0O0.localLedger,P262L132S0O0.packet,P262L132S0O0.box)]
private theorem batchOK_Part0262Block0000 : CropRoute.batchPackets batchRows_Part0262Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P262L96S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L96S1O0
namespace FifthStrict.CloudRoute.Crop.P262L101S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L101S0O0
namespace FifthStrict.CloudRoute.Crop.P262L101S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L101S5O0
namespace FifthStrict.CloudRoute.Crop.P262L101S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L101S8O0
namespace FifthStrict.CloudRoute.Crop.P262L121S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L121S1O0
namespace FifthStrict.CloudRoute.Crop.P262L122S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L122S0O0
namespace FifthStrict.CloudRoute.Crop.P262L122S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L122S1O0
namespace FifthStrict.CloudRoute.Crop.P262L122S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L122S2O0
namespace FifthStrict.CloudRoute.Crop.P262L122S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L122S3O0
namespace FifthStrict.CloudRoute.Crop.P262L122S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L122S4O0
namespace FifthStrict.CloudRoute.Crop.P262L127S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L127S0O0
namespace FifthStrict.CloudRoute.Crop.P262L127S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L127S3O0
namespace FifthStrict.CloudRoute.Crop.P262L127S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L127S4O0
namespace FifthStrict.CloudRoute.Crop.P262L129S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L129S0O0
namespace FifthStrict.CloudRoute.Crop.P262L129S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L129S1O0
namespace FifthStrict.CloudRoute.Crop.P262L132S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0262Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0262Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P262L132S0O0
