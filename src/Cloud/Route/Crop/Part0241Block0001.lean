import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P241L147S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-16683584819594003,-16145404664123229),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,5,1,0] [0],.corner [3,24199224004399104,4,0,5,1,7,0,8665286801452032,5,0,2,5,1,10,0,39193083232076800,5,0,2,5,9,1,0] [0],.corner [1,72057594037927936,7,0,11,2,5,9,1,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,11,2,5,9,1,7,2,0,4,1,1,11,1,0,0] [0],.land 241 147 1 0,.corner [2,18223190507986432,5,0,5,9,1,10,0,53834403529941504,5,0,2,5,9,1,0] [0]],[0,1,2,-3,222838489188895868,-1,70742377520284405,0,3,4,-9,-7509153580033847,5,-8,2104405284504727,2,-6,11734550366038950,-5,-13462652880079107,-4,15456910205761515]⟩
def localLedger : Ledger := fun key => if key = (241,147,1,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(15456910205761515,16318180760227669),(-13462652880079107,-12916323731298583),(10878787173485113,11734550366038950),(-16683584819594003,-16145404664123229),(0,2104405284504727),(-7509153580033847,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L147S1O0
namespace FifthStrict.CloudRoute.Crop.P241L147S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,12,9,1,4,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,12,9,1,10,1,5,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,5,12,9,1,0] [0],.corner [1,72057594037927936,5,0,5,12,1,7,0] [0]],[0,1,2,3,4,-7,-16145404664123229,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L147S3O0
namespace FifthStrict.CloudRoute.Crop.P241L147S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,9,1,4,10,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,0,2,5,9,1,10,1,3,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,4,0,5,9,1,0] [0],.corner [1,72057594037927936,5,0,5,9,1,7,0] [0]],[0,1,2,3,4,-7,-16145404664123229,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L147S4O0
namespace FifthStrict.CloudRoute.Crop.P241L147S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,12,9,3,1,10,2,3,7,1,1,9,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,5,12,9,1,0] [0],.corner [1,72057594037927936,8,0,2,5,12,9,1,7,10,2,3,7,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,12,9,1,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,9,1,7,0] [0]],[0,1,2,3,-7,-16145404664123229,-2,82238013867330617,-3,219301370312881648,4,1,2,5,-7,-16145404664123229,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L147S7O0
namespace FifthStrict.CloudRoute.Crop.P241L147S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,12,9,3,1,4,10,2,1,6,1,1,12,1,2,1,5,1,1,9,1,0,0,0] [12,0,0],.corner [1,72057594037927936,7,0,5,12,9,3,1,10,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,5,12,9,1,0] [0],.corner [1,72057594037927936,5,0,5,12,1,7,0] [0]],[0,1,2,3,4,-7,-16145404664123229,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L147S8O0
namespace FifthStrict.CloudRoute.Crop.P241L147S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,6,3,1,0] [0],.land 241 147 9 0],[0,1,-7,-16861530327494726]⟩
def localLedger : Ledger := fun key => if key = (241,147,9,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-16861530327494726,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L147S9O0
namespace FifthStrict.CloudRoute.Crop.P241L147S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,9,3,1,4,10,2,2,6,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,5,9,1,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,4,0,5,9,1,0] [0],.corner [1,72057594037927936,5,0,5,9,1,7,0] [0]],[0,1,2,3,4,-7,-16145404664123229,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L147S10O0
namespace FifthStrict.CloudRoute.Crop.P241L153S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 241 153 0 0,.corner [1,72057594037927936,8,0,8,5,12,9,1,3,10,2,3,7,1,1,9,1,0,0] [0]],[0,1,-9,-349461316685441]⟩
def localLedger : Ledger := fun key => if key = (241,153,0,0) then some [(70742377520284405,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,-349461316685441)] else (none)
end FifthStrict.CloudRoute.Crop.P241L153S0O0
namespace FifthStrict.CloudRoute.Crop.P241L158S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,2,12,9,1,10,1,6,0] [0],.corner [1,72057594037927936,8,0,8,2,12,9,1,7,10,2,2,6,1,1,12,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,10,0] [0],.land 241 158 0 0],[0,1,-3,222838489188895868,2,-1,70742377520284405,3,-5,-11488223642548114]⟩
def localLedger : Ledger := fun key => if key = (241,158,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-11488223642548114,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P241L158S0O0
namespace FifthStrict.CloudRoute.Crop.P241L158S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,7,0,8,5,12,1,7,10,0] [0],.corner [1,72057594037927936,7,0,8,5,12,9,1,10,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,8,5,2,12,9,1,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,8,5,2,12,1,7,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,8,5,2,1,10,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,5,12,1,10,0] [0],.corner [1,72057594037927936,5,0,8,5,1,7,0] [0],.corner [1,72057594037927936,7,0,8,5,2,1,7,10,2,0,4,1,1,8,1,0,0] [0]],[0,1,0,2,0,-9,-2152720621883098,3,-8,2719696793371278,-6,2719696793371278,4,5,6,-9,-2152720621883098,7,-8,2719696793371278,-6,2719696793371278,-4,13598483966856391,-2,82238013867330617,-3,222838489188895868,0,1,0,8,6,-9,-2152720621883098,7,-8,2719696793371278,-6,2719696793371278,4,9,6,-9,-2152720621883098,4,-8,2719696793371278,-6,2719696793371278,-4,13598483966856391,-2,82238013867330617,-3,222838489188895868,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L158S1O0
namespace FifthStrict.CloudRoute.Crop.P241L158S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,10,0] [0],.land 241 158 2 0],[0,1,-5,-12692494829818269]⟩
def localLedger : Ledger := fun key => if key = (241,158,2,0) then some [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12692494829818269,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P241L158S2O0
namespace FifthStrict.CloudRoute.Crop.P241L158S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,12,9,1,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,9,0,8,2,5,12,9,1,4,10,2,1,4,1,1,2,1,0,2,3,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,0,8,2,3,1,4,10,2,0,3,1,1,8,1,0,0] [5,0,10,1,0,0,0],.corner [1,72057594037927936,5,0,8,5,1,10,0] [0],.corner [1,72057594037927936,8,0,8,2,5,12,1,7,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,0,8,2,5,1,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,8,2,5,12,9,1,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,8,5,1,7,0] [0],.corner [1,72057594037927936,5,0,5,12,1,10,0] [0]],[0,1,2,3,-4,13598483966856391,-2,82238013867330617,-3,222838489188895868,4,1,4,5,6,-9,-2152720621883098,7,-8,2719696793371278,-6,2719696793371278,4,8,4,-9,-2152720621883098,9,-8,2719696793371278,-6,2719696793371278,-4,13598483966856391,-2,82238013867330617,-3,222838489188895868,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L158S3O0
namespace FifthStrict.CloudRoute.Crop.P241L158S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,12,9,1,7,10,2,1,5,1,1,12,1,0,0] [0],.land 241 158 4 0],[0,1,-5,-17198957305399892]⟩
def localLedger : Ledger := fun key => if key = (241,158,4,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17198957305399892,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L158S4O0
namespace FifthStrict.CloudRoute.Crop.P241L158S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 241 158 7 0,.corner [1,72057594037927936,5,0,8,5,1,10,0] [0]],[0,1,-9,-1098903529236314]⟩
def localLedger : Ledger := fun key => if key = (241,158,7,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,-1098903529236314)] else (none)
end FifthStrict.CloudRoute.Crop.P241L158S7O0
namespace FifthStrict.CloudRoute.Crop.P241L158S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,12,9,1,10,2,2,5,1,1,9,1,0,0] [0],.corner [1,72057594037927936,9,0,8,5,2,12,9,3,1,10,2,0,4,1,1,8,1,0,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,5,12,1,10,0] [0]],[0,1,2,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L158S10O0
namespace FifthStrict.CloudRoute.Crop.P241L178S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,9,1,7,0] [0],.corner [1,72057594037927936,6,0,5,9,1,7,10,1,1,0] [0]],[0,0,-3,208690013684838987,1,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L178S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0241Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P241L147S1O0.localLedger,P241L147S1O0.packet,P241L147S1O0.box),(P241L147S3O0.localLedger,P241L147S3O0.packet,P241L147S3O0.box),(P241L147S4O0.localLedger,P241L147S4O0.packet,P241L147S4O0.box),(P241L147S7O0.localLedger,P241L147S7O0.packet,P241L147S7O0.box),(P241L147S8O0.localLedger,P241L147S8O0.packet,P241L147S8O0.box),(P241L147S9O0.localLedger,P241L147S9O0.packet,P241L147S9O0.box),(P241L147S10O0.localLedger,P241L147S10O0.packet,P241L147S10O0.box),(P241L153S0O0.localLedger,P241L153S0O0.packet,P241L153S0O0.box),(P241L158S0O0.localLedger,P241L158S0O0.packet,P241L158S0O0.box),(P241L158S1O0.localLedger,P241L158S1O0.packet,P241L158S1O0.box),(P241L158S2O0.localLedger,P241L158S2O0.packet,P241L158S2O0.box),(P241L158S3O0.localLedger,P241L158S3O0.packet,P241L158S3O0.box),(P241L158S4O0.localLedger,P241L158S4O0.packet,P241L158S4O0.box),(P241L158S7O0.localLedger,P241L158S7O0.packet,P241L158S7O0.box),(P241L158S10O0.localLedger,P241L158S10O0.packet,P241L158S10O0.box),(P241L178S0O0.localLedger,P241L178S0O0.packet,P241L178S0O0.box)]
private theorem batchOK_Part0241Block0001 : CropRoute.batchPackets batchRows_Part0241Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P241L147S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L147S1O0
namespace FifthStrict.CloudRoute.Crop.P241L147S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L147S3O0
namespace FifthStrict.CloudRoute.Crop.P241L147S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L147S4O0
namespace FifthStrict.CloudRoute.Crop.P241L147S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L147S7O0
namespace FifthStrict.CloudRoute.Crop.P241L147S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L147S8O0
namespace FifthStrict.CloudRoute.Crop.P241L147S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L147S9O0
namespace FifthStrict.CloudRoute.Crop.P241L147S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L147S10O0
namespace FifthStrict.CloudRoute.Crop.P241L153S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L153S0O0
namespace FifthStrict.CloudRoute.Crop.P241L158S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L158S0O0
namespace FifthStrict.CloudRoute.Crop.P241L158S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L158S1O0
namespace FifthStrict.CloudRoute.Crop.P241L158S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L158S2O0
namespace FifthStrict.CloudRoute.Crop.P241L158S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L158S3O0
namespace FifthStrict.CloudRoute.Crop.P241L158S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L158S4O0
namespace FifthStrict.CloudRoute.Crop.P241L158S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L158S7O0
namespace FifthStrict.CloudRoute.Crop.P241L158S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L158S10O0
namespace FifthStrict.CloudRoute.Crop.P241L178S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L178S0O0
