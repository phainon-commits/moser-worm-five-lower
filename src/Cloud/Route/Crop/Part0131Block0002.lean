import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P131L1004S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,2,5,6,1,0] [0],.corner [1,72057594037927936,4,4,5,1,7,0] [0]],[0,1,-1,58951981266903670]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1004S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,29181230727117316),(224607048626902978,226375608064910089),(-22097536446141637,-21757574346970227),(-7534522176590841,-6458161865649292),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,0,2,1,10,0] [10,0,0],.corner [1,72057594037927936,6,4,0,5,6,1,10,1,3,0] [0],.land 131 1008 0 0,.corner [1,72057594037927936,7,4,0,5,2,6,1,10,1,6,0] [0]],[0,1,2,3,-9,569013599959604,-7,-10183313937140827,-5,-7144968014582696]⟩
def localLedger : Ledger := fun key => if key = (131,1008,0,0) then some [(61310060517579817,66026219018932111),(28296951008113761,29181230727117316),(224607048626902978,226375608064910089),(-22097536446141637,-21757574346970227),(-7144968014582696,-6458161865649292),(-20397725950284588,-19037877553598949),(-10183313937140827,-9687242798473938),(-5439393586742557,-4079545190056918),(0,569013599959604)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1008S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,6,1,10,1,3,0] [0],.land 131 1008 1 0,.corner [4,47614023048690688,4,4,5,1,7,0,727127416789248,5,0,2,12,1,10,0,12221816811128576,5,4,0,2,1,10,0,11494626761319424,5,4,0,2,12,1,0] [0],.corner [1,72057594037927936,7,4,0,2,12,1,7,10,2,0,3,1,1,0,1,0,0] [0]],[0,1,2,-9,1429901528601418,3,-7,-8628645405038677,-7,-10369275131802329]⟩
def localLedger : Ledger := fun key => if key = (131,1008,1,0) then some [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-19037877553598949,-17678029156913310),(-10369275131802329,-8628645405038677),(-5439393586742557,-4079545190056918),(0,1429901528601418)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1008S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,10,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1008S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [4,47614023048690688,4,4,5,1,7,0,727127416789248,5,0,2,12,1,10,0,12221816811128576,5,4,0,2,1,10,0,11494626761319424,5,4,0,2,12,1,0] [0],.corner [1,72057594037927936,7,4,11,2,5,6,1,10,2,0,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,4,11,2,6,1,7,10,2,0,3,1,1,11,1,0,0] [0],.corner [2,58535634126924032,4,4,5,1,7,0,13521959911003904,5,4,0,2,1,10,0] [0],.corner [2,58660905993724672,4,4,5,1,7,0,13396688044203264,5,4,0,2,1,10,0] [0]],[0,0,0,0,0,1,2,-7,-9687242798473938,-3,225933468205408311,0,-8,-4759469388399738,0,-2,28739090867615538,-4,-21927555396555932,-3,225491328345906533,3,-1,62489100142917890,0,-2,29181230727117316,-4,-22097536446141637,-3,224607048626902978,4,-1,63668139768255964]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1008S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,10,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1008S4O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,30065510446120871),(222838489188895868,226375608064910089),(-22437498545313047,-21757574346970227),(-7534522176590841,-6458161865649292),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [4,47614023048690688,4,4,5,1,7,0,727127416789248,5,0,2,12,1,10,0,12221816811128576,5,4,0,2,1,10,0,11494626761319424,5,4,0,2,12,1,0] [0],.corner [1,72057594037927936,8,4,0,2,5,6,1,7,10,2,0,4,1,1,0,1,0,0] [0],.corner [2,58660905993724672,4,4,5,1,7,0,13396688044203264,5,4,0,2,1,10,0] [0]],[0,1,-3,224607048626902978,2,-1,63668139768255964]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P131L1008S5O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5381801554707744,-4305441243766195),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]
def packet : CropRoute.Packet := ⟨#[.land 131 1023 0 0,.corner [1,72057594037927936,8,4,0,5,2,1,9,7,8,2,1,5,1,1,5,1,0,0] [0]],[0,1,-7,-4418815221073589]⟩
def localLedger : Ledger := fun key => if key = (131,1023,0,0) then some [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5381801554707744,-4305441243766195),(-21757574346970227,-19037877553598949),(-6458161865649292,-4418815221073589),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1023S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38027998269629696,5,4,0,2,1,10,0,34029595768298240,5,4,0,2,1,9,0] [0],.corner [1,72057594037927936,8,4,0,5,2,6,1,9,10,2,0,4,1,1,0,1,0,0] [0],.land 131 1023 1 0],[0,1,2,0,-9,4048044312103312,-7,-7498243339720565,-5,-6242030156364110]⟩
def localLedger : Ledger := fun key => if key = (131,1023,1,0) then some [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-19037877553598949,-16318180760227671),(-7498243339720565,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1023S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38027998269629696,5,4,0,2,1,10,0,34029595768298240,5,4,0,2,1,9,0] [0],.land 131 1023 2 0,.corner [1,72057594037927936,8,4,0,5,2,1,9,7,10,2,1,5,1,1,5,1,0,0] [0]],[0,1,0,-9,3680978604618465,2,-7,-5046467849909377,-5,-5936201874596455]⟩
def localLedger : Ledger := fun key => if key = (131,1023,2,0) then some [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5936201874596455,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-5046467849909377),(-5439393586742557,-4079545190056918),(2152720621883097,3680978604618465)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1023S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38027998269629696,5,4,0,2,1,10,0,34029595768298240,5,4,0,2,1,9,0] [0],.corner [1,72057594037927936,8,4,0,5,2,6,1,9,10,2,0,4,1,1,0,1,0,0] [0],.land 131 1023 3 0,.corner [1,72057594037927936,7,4,0,2,1,9,7,10,2,1,4,1,1,2,1,0,0] [0]],[0,1,2,0,-9,4048044312103312,3,-7,-4989424896741132,-7,-8355488756983761,-5,-6242030156364110]⟩
def localLedger : Ledger := fun key => if key = (131,1023,3,0) then some [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-19037877553598949,-16318180760227671),(-8355488756983761,-4989424896741132),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1023S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38027998269629696,5,4,0,2,1,10,0,34029595768298240,5,4,0,2,1,9,0] [0],.land 131 1023 4 0,.corner [1,72057594037927936,8,4,0,5,2,1,9,7,10,2,1,5,1,1,5,1,0,0] [0]],[0,1,0,-9,4048044312103312,2,-7,-5494789303311094,-5,-6242030156364110]⟩
def localLedger : Ledger := fun key => if key = (131,1023,4,0) then some [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-5494789303311094),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1023S4O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38027998269629696,5,4,0,2,1,10,0,34029595768298240,5,4,0,2,1,9,0] [0],.land 131 1023 5 0,.corner [1,72057594037927936,7,4,0,2,1,9,7,10,2,1,4,1,1,2,1,0,0] [0]],[0,1,0,-9,4048044312103312,2,-7,-5838694258920270,-5,-6242030156364110]⟩
def localLedger : Ledger := fun key => if key = (131,1023,5,0) then some [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6242030156364110,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5838694258920270),(-5439393586742557,-4079545190056918),(2152720621883097,4048044312103312)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1023S5O0
namespace FifthStrict.CloudRoute.Crop.P131L1255S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,2,6,1,10,0] [0],.land 131 1255 0 0,.corner [1,72057594037927936,6,4,2,12,1,7,8,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,-1031870511230651,-7,-5879736102756454]⟩
def localLedger : Ledger := fun key => if key = (131,1255,0,0) then some [(56593902016227524,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-5879736102756454,-1031870511230651),(-8159090380113836,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1255S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1255S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,5,2,6,1,0] [0],.land 131 1255 1 0,.corner [1,72057594037927936,7,4,5,2,12,1,7,8,2,0,3,1,1,5,1,0,0] [0]],[0,1,2,-7,-324051647299846,-7,-7645766131418474]⟩
def localLedger : Ledger := fun key => if key = (131,1255,1,0) then some [(56593902016227524,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(-7645766131418474,-324051647299846),(-8159090380113836,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1255S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1255S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,10,4,11,0,2,2,0,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,4,5,6,1,10,0] [0],.land 131 1255 2 0,.corner [1,72057594037927936,6,4,2,12,1,7,10,2,1,4,1,1,12,1,0,0] [0]],[0,1,2,3,-7,-1589065224616153,-7,-8349399169711616,-5,-4163760881792880]⟩
def localLedger : Ledger := fun key => if key = (131,1255,2,0) then some [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4163760881792880,-2152720621883098),(-21757574346970227,-10878787173485114),(-8349399169711616,-1589065224616153),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P131L1255S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0131Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P131L1004S3O0.localLedger,P131L1004S3O0.packet,P131L1004S3O0.box),(P131L1008S0O0.localLedger,P131L1008S0O0.packet,P131L1008S0O0.box),(P131L1008S1O0.localLedger,P131L1008S1O0.packet,P131L1008S1O0.box),(P131L1008S2O0.localLedger,P131L1008S2O0.packet,P131L1008S2O0.box),(P131L1008S3O0.localLedger,P131L1008S3O0.packet,P131L1008S3O0.box),(P131L1008S4O0.localLedger,P131L1008S4O0.packet,P131L1008S4O0.box),(P131L1008S5O0.localLedger,P131L1008S5O0.packet,P131L1008S5O0.box),(P131L1023S0O0.localLedger,P131L1023S0O0.packet,P131L1023S0O0.box),(P131L1023S1O0.localLedger,P131L1023S1O0.packet,P131L1023S1O0.box),(P131L1023S2O0.localLedger,P131L1023S2O0.packet,P131L1023S2O0.box),(P131L1023S3O0.localLedger,P131L1023S3O0.packet,P131L1023S3O0.box),(P131L1023S4O0.localLedger,P131L1023S4O0.packet,P131L1023S4O0.box),(P131L1023S5O0.localLedger,P131L1023S5O0.packet,P131L1023S5O0.box),(P131L1255S0O0.localLedger,P131L1255S0O0.packet,P131L1255S0O0.box),(P131L1255S1O0.localLedger,P131L1255S1O0.packet,P131L1255S1O0.box),(P131L1255S2O0.localLedger,P131L1255S2O0.packet,P131L1255S2O0.box)]
private theorem batchOK_Part0131Block0002 : CropRoute.batchPackets batchRows_Part0131Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P131L1004S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1004S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1008S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1008S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1008S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1008S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1008S4O0
namespace FifthStrict.CloudRoute.Crop.P131L1008S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1008S5O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1023S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1023S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1023S2O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1023S3O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1023S4O0
namespace FifthStrict.CloudRoute.Crop.P131L1023S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1023S5O0
namespace FifthStrict.CloudRoute.Crop.P131L1255S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1255S0O0
namespace FifthStrict.CloudRoute.Crop.P131L1255S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1255S1O0
namespace FifthStrict.CloudRoute.Crop.P131L1255S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0131Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0131Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P131L1255S2O0
