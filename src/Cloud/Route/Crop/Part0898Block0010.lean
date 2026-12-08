import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P898L2260S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,9,10,2,0,3,1,1,6,1,0,0] [6,0,10,5,0,0,0],.corner [1,72057594037927936,5,0,6,1,9,10,0] [0]],[0,1,-2,389083076361564214]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P898L2260S9O0
namespace FifthStrict.CloudRoute.Crop.P898L2260S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,7,1,9,10,0] [0],.land 898 2260 10 0],[0,1,-7,-14402028822450793]⟩
def localLedger : Ledger := fun key => if key = (898,2260,10,0) then some [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-14402028822450793,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2260S10O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 898 2261 0 0,.corner [1,72057594037927936,7,11,6,2,1,8,5,10,2,0,3,1,1,6,1,0,0] [0]],[0,1,-7,-1130615355796466]⟩
def localLedger : Ledger := fun key => if key = (898,2261,0,0) then some [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1130615355796466),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S0O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 898 2261 1 0,.corner [1,72057594037927936,6,11,2,1,8,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-1130615355796466]⟩
def localLedger : Ledger := fun key => if key = (898,2261,1,0) then some [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1130615355796466),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S1O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60868816228890624,6,1,9,10,11,0,2,2,1,4,1,1,10,1,0,0,11188777809037312,5,11,0,2,1,10,0] [0],.land 898 2261 2 0,.corner [1,72057594037927936,6,11,6,2,1,8,10,1,3,0] [0]],[0,1,2,-7,-1957533893456919,-5,-6450377483765374]⟩
def localLedger : Ledger := fun key => if key = (898,2261,2,0) then some [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6450377483765374,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S2O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2261 5 0,.corner [1,72057594037927936,7,11,0,2,1,8,5,10,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,-911800942285251]⟩
def localLedger : Ledger := fun key => if key = (898,2261,5,0) then some [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-911800942285251),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S5O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2261 6 0,.corner [1,72057594037927936,7,11,0,2,1,8,5,10,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,-911801662861192]⟩
def localLedger : Ledger := fun key => if key = (898,2261,6,0) then some [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-911801662861192),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S6O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2261 7 0,.corner [1,72057594037927936,6,11,0,2,1,8,10,1,3,0] [0]],[0,1,-7,-3639696088418195]⟩
def localLedger : Ledger := fun key => if key = (898,2261,7,0) then some [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3639696088418195),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S7O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2261 8 0,.corner [1,72057594037927936,6,11,0,2,1,8,10,1,3,0] [0]],[0,1,-7,-3639696088418195]⟩
def localLedger : Ledger := fun key => if key = (898,2261,8,0) then some [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3639696088418195),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S8O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60868816228890624,6,1,9,10,11,0,2,2,1,4,1,1,10,1,0,0,11188777809037312,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,7,11,5,6,7,1,9,10,2,1,4,1,1,6,1,0,0] [0],.land 898 2261 9 0],[0,1,2,-7,-12246941829179490,-5,-6369142634550776]⟩
def localLedger : Ledger := fun key => if key = (898,2261,9,0) then some [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6369142634550776,-4305441243766195),(-21757574346970227,-10878787173485114),(-12246941829179490,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S9O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60868816228890624,6,1,9,10,11,0,2,2,1,4,1,1,10,1,0,0,11188777809037312,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,5,11,6,1,9,10,0] [6,0,10,9,0,0,0],.land 898 2261 10 0],[0,1,2,-7,-9768799024557945,-5,-5182104741470732]⟩
def localLedger : Ledger := fun key => if key = (898,2261,10,0) then some [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5182104741470732,-4305441243766195),(-21757574346970227,-10878787173485114),(-9768799024557945,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S10O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60868816228890624,6,1,9,10,11,0,2,2,1,4,1,1,10,1,0,0,11188777809037312,5,11,0,2,1,10,0] [0],.land 898 2261 11 0,.corner [1,72057594037927936,5,11,2,1,8,10,0] [0]],[0,1,2,-7,-4181142614626708,-5,-5428087750238006]⟩
def localLedger : Ledger := fun key => if key = (898,2261,11,0) then some [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5428087750238006,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-4181142614626708),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S11O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,0,6,7,1,9,10,2,1,4,1,1,6,1,0,0] [0],.land 898 2261 12 0],[0,1,-7,-15989947610745803]⟩
def localLedger : Ledger := fun key => if key = (898,2261,12,0) then some [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-15989947610745803,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S12O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,11,0,5,2,6,7,1,9,10,2,1,6,1,1,5,1,2,1,4,1,1,2,1,0,0,0] [0],.land 898 2261 13 0],[0,1,-7,-14512729463019381]⟩
def localLedger : Ledger := fun key => if key = (898,2261,13,0) then some [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-14512729463019381,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S13O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,2,6,7,1,8,10,2,0,3,1,1,2,1,0,0] [0],.corner [2,60868816228890624,6,1,9,10,11,0,2,2,1,4,1,1,10,1,0,0,11188777809037312,5,11,0,2,1,10,0] [0],.corner [2,60868816228890624,6,1,9,10,11,0,2,2,1,4,1,1,10,1,0,0,11188777809037312,5,11,0,2,1,10,0] [10,2,0,12,0,0,0],.corner [1,72057594037927936,7,11,0,2,6,1,9,10,2,1,4,1,1,2,1,0,0] [6,0,0]],[0,1,-9,3229080932824645,2,-8,-5439393586742557,3,-2,389083076361564214]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P898L2261S14O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60868816228890624,6,1,9,10,11,0,2,2,1,4,1,1,10,1,0,0,11188777809037312,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,6,6,2,1,9,10,11,2,1,4,1,1,1,1,0,0] [9,0,10,6,0,0,0],.corner [1,72057594037927936,8,11,0,5,6,7,1,9,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,11,6,2,1,9,10,2,1,5,1,1,2,1,0,0] [0],.land 898 2261 15 0,.corner [1,72057594037927936,6,11,6,2,1,9,10,2,2,5,1,1,1,1,0,0] [9,0,5,0,10,6,0,0,0]],[0,1,2,3,4,0,-9,3918356495505730,-8,-9843642365181379,-7,-13229238877439868,-6,-15612527947573646,-5,-6363732550390408,5,-4,-6232708065423422]⟩
def localLedger : Ledger := fun key => if key = (898,2261,15,0) then some [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-10878787173485114,-6232708065423422),(-6363732550390408,-4305441243766195),(-15612527947573646,-10878787173485114),(-13229238877439868,-8610882487532389),(-9843642365181379,0),(2152720621883097,3918356495505730)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2261S15O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0898Block0010 : List (Ledger × CropRoute.Packet × Box) := [(P898L2260S9O0.localLedger,P898L2260S9O0.packet,P898L2260S9O0.box),(P898L2260S10O0.localLedger,P898L2260S10O0.packet,P898L2260S10O0.box),(P898L2261S0O0.localLedger,P898L2261S0O0.packet,P898L2261S0O0.box),(P898L2261S1O0.localLedger,P898L2261S1O0.packet,P898L2261S1O0.box),(P898L2261S2O0.localLedger,P898L2261S2O0.packet,P898L2261S2O0.box),(P898L2261S5O0.localLedger,P898L2261S5O0.packet,P898L2261S5O0.box),(P898L2261S6O0.localLedger,P898L2261S6O0.packet,P898L2261S6O0.box),(P898L2261S7O0.localLedger,P898L2261S7O0.packet,P898L2261S7O0.box),(P898L2261S8O0.localLedger,P898L2261S8O0.packet,P898L2261S8O0.box),(P898L2261S9O0.localLedger,P898L2261S9O0.packet,P898L2261S9O0.box),(P898L2261S10O0.localLedger,P898L2261S10O0.packet,P898L2261S10O0.box),(P898L2261S11O0.localLedger,P898L2261S11O0.packet,P898L2261S11O0.box),(P898L2261S12O0.localLedger,P898L2261S12O0.packet,P898L2261S12O0.box),(P898L2261S13O0.localLedger,P898L2261S13O0.packet,P898L2261S13O0.box),(P898L2261S14O0.localLedger,P898L2261S14O0.packet,P898L2261S14O0.box),(P898L2261S15O0.localLedger,P898L2261S15O0.packet,P898L2261S15O0.box)]
private theorem batchOK_Part0898Block0010 : CropRoute.batchPackets batchRows_Part0898Block0010 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P898L2260S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2260S9O0
namespace FifthStrict.CloudRoute.Crop.P898L2260S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2260S10O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S0O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S1O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S2O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S5O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S6O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S7O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S8O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S9O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S10O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S11O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S12O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S13O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S14O0
namespace FifthStrict.CloudRoute.Crop.P898L2261S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0010 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0010 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2261S15O0
