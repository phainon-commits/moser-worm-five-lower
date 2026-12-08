import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P225L35S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(0,14148475504056880),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,10,0,2,12,9,6,1,7,8,10,11,2,0,5,1,1,2,1,2,0,2,1,1,2,1,0,0,2,0,4,1,1,7,1,0,0] [0],.land 225 35 0 0,.corner [1,72057594037927936,5,0,12,9,1,8,0] [0]],[0,1,2,-7,-3026189806443932,-5,-6413530833054080]⟩
def localLedger : Ledger := fun key => if key = (225,35,0,0) then some [(56593902016227524,75458536021636699),(0,14148475504056880),(196310097618789216,198078657056796327),(0,10878787173485113),(-6413530833054080,0),(10878787173485113,21757574346970226),(-8610882487532389,-3026189806443932),(-10878787173485114,0),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P225L35S0O0
namespace FifthStrict.CloudRoute.Crop.P225L35S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,10,11,0,12,9,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,9,11,0,12,6,1,3,7,8,10,2,2,7,1,1,6,1,2,1,5,1,1,1,1,0,0,0] [6,0,0],.corner [1,72057594037927936,5,0,2,9,3,10,0] [0],.corner [1,72057594037927936,10,11,0,2,12,6,1,3,7,8,10,2,4,8,1,1,1,1,0,2,0,3,1,1,10,1,0,0] [6,5,2,0,1,0,0,0,0],.corner [1,72057594037927936,5,0,2,12,3,10,0] [0],.corner [1,72057594037927936,9,11,0,2,6,1,3,7,8,10,2,2,7,1,1,6,1,2,1,5,1,1,1,1,0,0,0] [6,2,0,5,0,0,0],.corner [1,72057594037927936,5,0,2,1,3,10,0] [0],.corner [1,72057594037927936,9,0,2,12,6,1,3,8,10,11,2,3,7,1,1,1,1,0,2,2,5,1,1,2,1,0,0] [6,5,1,0,2,0,9,0,0,0,0],.corner [1,72057594037927936,9,0,2,12,6,1,3,8,10,11,2,3,7,1,1,1,1,0,2,2,5,1,1,2,1,0,0] [6,5,0,0,0],.corner [1,72057594037927936,5,0,2,6,3,10,0] [0],.corner [1,72057594037927936,5,0,2,1,4,10,0] [0],.corner [1,72057594037927936,5,0,12,1,7,10,0] [0],.corner [1,72057594037927936,9,0,2,12,6,1,3,7,10,11,2,3,7,1,1,1,1,0,2,2,5,1,1,2,1,0,0] [2,0,0],.corner [1,72057594037927936,9,0,2,12,6,1,3,7,10,11,2,3,7,1,1,1,1,0,2,2,5,1,1,2,1,0,0] [2,0,6,5,0,0,0],.corner [1,72057594037927936,9,0,5,2,6,1,3,7,10,11,2,3,7,1,1,1,1,0,2,2,5,1,1,5,1,0,0] [0]],[0,1,2,-8,-5439393586742557,3,4,-8,-5439393586742557,-9,-7534522176590841,5,4,-8,-5439393586742557,6,-9,-5381801554707744,-9,-6458161865649292,1,2,-8,-5439393586742557,7,-9,-7534522176590841,8,6,-9,-5381801554707744,-9,-6458161865649292,-2,7074237752028440,9,-9,-4305441243766195,-3,196310097618789216,0,6,4,-8,-5439393586742557,6,-9,-7534522176590841,6,-9,-6458161865649292,6,4,-8,-5439393586742557,6,-9,-7534522176590841,6,-9,-6458161865649292,-2,7074237752028440,9,-9,-4305441243766195,-3,196310097618789216,-1,66026219018932111,0,10,2,-8,-5439393586742557,11,4,-8,-5439393586742557,-9,-7534522176590841,12,-9,-6458161865649292,13,-2,21222713256085320,6,-9,-4305441243766195,-3,196310097618789216,14,-1,66026219018932111,-2,14148475504056880]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L35S1O0
namespace FifthStrict.CloudRoute.Crop.P225L175S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15607224508652455,-15069044353181680),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,11,2,3,1,7,1,3,0] [0],.corner [1,72057594037927936,7,0,11,5,2,3,1,7,2,0,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,0,11,2,3,1,7,0] [0],.land 225 175 0 0,.corner [1,72057594037927936,7,0,11,5,2,3,1,7,1,4,0] [0]],[0,1,2,3,-9,-12432141375072011,-6,5715720768935143,-5,-16574027733042797,4,-4,21479183435284394]⟩
def localLedger : Ledger := fun key => if key = (225,175,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21479183435284394),(-16574027733042797,-12916323731298583),(5715720768935143,10878787173485113),(-15607224508652455,-15069044353181680),(-5439393586742557,0),(-12432141375072011,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L175S0O0
namespace FifthStrict.CloudRoute.Crop.P225L175S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-16145404664123229,-15607224508652455),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,11,5,2,3,1,7,1,6,0] [0],.corner [1,72057594037927936,6,0,11,2,3,1,7,0] [0],.land 225 175 1 0,.corner [1,72057594037927936,7,0,11,5,2,3,1,7,1,4,0] [0]],[0,1,2,-9,-12733580628786815,-6,5457113269692423,3,-4,21738008548461108]⟩
def localLedger : Ledger := fun key => if key = (225,175,1,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21738008548461108),(-17221764975064777,-12916323731298583),(5457113269692423,10878787173485113),(-16145404664123229,-15607224508652455),(-5439393586742557,0),(-12733580628786815,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L175S1O0
namespace FifthStrict.CloudRoute.Crop.P225L175S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-16683584819594003,-16145404664123229),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,11,2,3,1,7,1,3,0] [0],.corner [1,72057594037927936,7,0,11,5,2,3,1,7,2,0,4,1,1,11,1,0,0] [0],.land 225 175 2 0],[0,1,1,2,-9,-12357109964128138,-6,6134368905112040,-5,-15418695901915381,1,-4,21061290462693014]⟩
def localLedger : Ledger := fun key => if key = (225,175,2,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21061290462693014),(-15418695901915381,-12916323731298583),(6134368905112040,10878787173485113),(-16683584819594003,-16145404664123229),(-5439393586742557,0),(-12357109964128138,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L175S2O0
namespace FifthStrict.CloudRoute.Crop.P225L178S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-16145404664123229,-15607224508652455),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,2,3,1,0] [0],.corner [1,72057594037927936,4,0,8,2,1,0] [0]],[0,1,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L178S0O0
namespace FifthStrict.CloudRoute.Crop.P225L178S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-16145404664123229,-15607224508652455),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,2,3,1,10,1,3,0] [0],.corner [1,72057594037927936,5,0,11,2,1,10,0] [0],.corner [1,72057594037927936,6,0,8,2,3,1,10,2,0,3,1,1,8,1,0,0] [0]],[0,1,-3,215764251436867428,2,1,-3,215764251436867428,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L178S1O0
namespace FifthStrict.CloudRoute.Crop.P225L178S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-16683584819594003,-16145404664123229),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,11,2,3,1,10,2,1,4,1,1,2,1,0,0] [2,0,0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,11,2,1,10,0] [0],.corner [1,72057594037927936,8,0,11,8,2,5,3,1,10,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,11,8,2,3,1,10,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,11,8,2,1,0] [0],.corner [1,72057594037927936,5,0,11,8,5,1,0] [0]],[0,1,2,3,4,-4,13598483966856391,-8,-2719696793371279,-2,82238013867330617,-3,222838489188895868,2,1,2,5,6,-6,2719696793371278,6,-4,13598483966856391,-8,-2719696793371279,-2,82238013867330617,-3,222838489188895868,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L178S2O0
namespace FifthStrict.CloudRoute.Crop.P225L178S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-16683584819594003,-16145404664123229),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,2,3,1,10,1,3,0] [0],.corner [1,72057594037927936,5,0,11,2,1,10,0] [0],.corner [1,72057594037927936,6,0,8,2,3,1,10,1,5,0] [0]],[0,1,-3,215764251436867428,2,1,-3,215764251436867428,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L178S3O0
namespace FifthStrict.CloudRoute.Crop.P225L186S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15607224508652455,-15069044353181680),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 225 186 0 0],[0,1,-5,-12865270925922711]⟩
def localLedger : Ledger := fun key => if key = (225,186,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-12865270925922711,-8610882487532389),(10878787173485113,16318180760227669),(-15607224508652455,-15069044353181680),(-5439393586742557,0),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L186S0O0
namespace FifthStrict.CloudRoute.Crop.P225L209S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 225 209 2 0,.corner [1,72057594037927936,5,0,8,5,1,10,0] [0],.corner [1,72057594037927936,7,0,8,5,1,3,4,10,1,1,0] [0]],[0,1,-9,-180952471299925,2,-5,-4692848089472008]⟩
def localLedger : Ledger := fun key => if key = (225,209,2,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4692848089472008),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,-180952471299925)] else (none)
end FifthStrict.CloudRoute.Crop.P225L209S2O0
namespace FifthStrict.CloudRoute.Crop.P225L209S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 225 209 4 0,.corner [1,72057594037927936,7,0,8,5,1,3,4,10,2,0,3,1,1,8,1,0,0] [0]],[0,1,-5,-4417763900776575]⟩
def localLedger : Ledger := fun key => if key = (225,209,4,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4417763900776575),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P225L209S4O0
namespace FifthStrict.CloudRoute.Crop.P225L223S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-14530864197710906,-13992684042240132),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,9,1,10,0] [0],.corner [1,72057594037927936,5,0,5,1,7,10,0] [0]],[0,1,-3,201615775932810547,0,1,-3,201615775932810547,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L223S0O0
namespace FifthStrict.CloudRoute.Crop.P225L223S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-14530864197710906),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,2,5,9,1,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,6,0,8,5,9,1,10,0] [0],.corner [1,72057594037927936,5,0,5,9,1,10,0] [10,9,12,0,0,0,0],.corner [1,72057594037927936,5,0,5,9,1,10,0] [10,12,0,9,5,0,0,0,0]],[0,1,2,3,-6,8159090380113834,-2,82238013867330617,-3,201615775932810547,4,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L223S1O0
namespace FifthStrict.CloudRoute.Crop.P225L226S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,9,1,10,0] [0],.corner [1,72057594037927936,5,0,5,1,7,10,0] [0]],[0,1,-3,208690013684838987,0,1,-3,208690013684838987,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L226S0O0
namespace FifthStrict.CloudRoute.Crop.P225L226S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,9,1,10,0] [0],.corner [1,72057594037927936,5,0,5,1,7,10,0] [0]],[0,1,-3,208690013684838987,0,1,-3,208690013684838987,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L226S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0225Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P225L35S0O0.localLedger,P225L35S0O0.packet,P225L35S0O0.box),(P225L35S1O0.localLedger,P225L35S1O0.packet,P225L35S1O0.box),(P225L175S0O0.localLedger,P225L175S0O0.packet,P225L175S0O0.box),(P225L175S1O0.localLedger,P225L175S1O0.packet,P225L175S1O0.box),(P225L175S2O0.localLedger,P225L175S2O0.packet,P225L175S2O0.box),(P225L178S0O0.localLedger,P225L178S0O0.packet,P225L178S0O0.box),(P225L178S1O0.localLedger,P225L178S1O0.packet,P225L178S1O0.box),(P225L178S2O0.localLedger,P225L178S2O0.packet,P225L178S2O0.box),(P225L178S3O0.localLedger,P225L178S3O0.packet,P225L178S3O0.box),(P225L186S0O0.localLedger,P225L186S0O0.packet,P225L186S0O0.box),(P225L209S2O0.localLedger,P225L209S2O0.packet,P225L209S2O0.box),(P225L209S4O0.localLedger,P225L209S4O0.packet,P225L209S4O0.box),(P225L223S0O0.localLedger,P225L223S0O0.packet,P225L223S0O0.box),(P225L223S1O0.localLedger,P225L223S1O0.packet,P225L223S1O0.box),(P225L226S0O0.localLedger,P225L226S0O0.packet,P225L226S0O0.box),(P225L226S1O0.localLedger,P225L226S1O0.packet,P225L226S1O0.box)]
private theorem batchOK_Part0225Block0000 : CropRoute.batchPackets batchRows_Part0225Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P225L35S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L35S0O0
namespace FifthStrict.CloudRoute.Crop.P225L35S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L35S1O0
namespace FifthStrict.CloudRoute.Crop.P225L175S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L175S0O0
namespace FifthStrict.CloudRoute.Crop.P225L175S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L175S1O0
namespace FifthStrict.CloudRoute.Crop.P225L175S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L175S2O0
namespace FifthStrict.CloudRoute.Crop.P225L178S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L178S0O0
namespace FifthStrict.CloudRoute.Crop.P225L178S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L178S1O0
namespace FifthStrict.CloudRoute.Crop.P225L178S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L178S2O0
namespace FifthStrict.CloudRoute.Crop.P225L178S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L178S3O0
namespace FifthStrict.CloudRoute.Crop.P225L186S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L186S0O0
namespace FifthStrict.CloudRoute.Crop.P225L209S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L209S2O0
namespace FifthStrict.CloudRoute.Crop.P225L209S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L209S4O0
namespace FifthStrict.CloudRoute.Crop.P225L223S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L223S0O0
namespace FifthStrict.CloudRoute.Crop.P225L223S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L223S1O0
namespace FifthStrict.CloudRoute.Crop.P225L226S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L226S0O0
namespace FifthStrict.CloudRoute.Crop.P225L226S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L226S1O0
