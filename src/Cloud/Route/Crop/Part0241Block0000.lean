import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P241L125S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-16145404664123229,-15607224508652455),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,12,9,1,2,0,3,1,1,2,1,0,0] [9,2,0,1,0,10,0,5,4,0,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L125S0O0
namespace FifthStrict.CloudRoute.Crop.P241L125S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,5,12,9,1,10,2,1,5,1,1,2,1,0,0] [0],.land 241 125 1 0],[0,1,-7,-17069392707288115]⟩
def localLedger : Ledger := fun key => if key = (241,125,1,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17069392707288115,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L125S1O0
namespace FifthStrict.CloudRoute.Crop.P241L125S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,12,1,0] [0],.land 241 125 2 0,.corner [1,72057594037927936,8,0,2,5,12,9,1,4,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,1,4,0] [0]],[0,0,1,2,-8,5082518984782494,3,-6,9023393478425076,-5,-10981036899424933,-4,2098619059703480]⟩
def localLedger : Ledger := fun key => if key = (241,125,2,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(2098619059703480,5439393586742556),(-10981036899424933,-8610882487532389),(5439393586742556,9023393478425076),(-17221764975064777,-15069044353181680),(0,5082518984782494),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L125S2O0
namespace FifthStrict.CloudRoute.Crop.P241L125S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,5,12,9,1,10,2,1,5,1,1,2,1,0,0] [0],.land 241 125 3 0],[0,0,1,-7,-16963989020457255,-5,-16717188878573591]⟩
def localLedger : Ledger := fun key => if key = (241,125,3,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-16717188878573591,-12916323731298583),(0,5439393586742556),(-16963989020457255,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L125S3O0
namespace FifthStrict.CloudRoute.Crop.P241L125S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,12,9,1,10,1,1,0] [0],.land 241 125 4 0],[0,1,-7,-17069392707288115]⟩
def localLedger : Ledger := fun key => if key = (241,125,4,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17069392707288115,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L125S4O0
namespace FifthStrict.CloudRoute.Crop.P241L125S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,5,1,0] [0],.corner [1,72057594037927936,5,0,8,2,5,1,0] [0],.land 241 125 5 0,.corner [1,72057594037927936,7,0,2,5,12,9,1,10,2,0,3,1,1,2,1,0,0] [0]],[0,0,1,2,3,-8,3417102254099692,-7,-16472004267948256,0,-6,7576569944439792,-5,-14539803662827251,-4,8529682225962928]⟩
def localLedger : Ledger := fun key => if key = (241,125,5,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(8529682225962928,10878787173485113),(-14539803662827251,-12916323731298583),(5439393586742556,7576569944439792),(-16472004267948256,-15069044353181680),(0,3417102254099692),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L125S5O0
namespace FifthStrict.CloudRoute.Crop.P241L125S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,12,9,1,4,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,12,9,1,10,1,5,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,8,0,8,2,5,12,9,1,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,5,12,9,1,0] [0]],[0,1,2,3,4,-7,-16145404664123229,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L125S7O0
namespace FifthStrict.CloudRoute.Crop.P241L138S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-16145404664123229,-15607224508652455),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,9,1,4,10,1,1,0] [0],.corner [1,72057594037927936,6,0,2,5,9,1,10,1,3,0] [10,0,0],.corner [1,72057594037927936,7,0,2,5,9,1,7,10,1,1,0] [0],.corner [1,72057594037927936,7,0,2,5,9,1,4,10,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,3,-5,-10763603109415486,-3,222838489188895868,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L138S0O0
namespace FifthStrict.CloudRoute.Crop.P241L138S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-16683584819594003,-16145404664123229),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,9,1,4,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,4,0,2,5,1,0] [0],.corner [1,72057594037927936,6,0,2,5,9,1,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,11,2,5,9,1,10,2,0,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,0,2,5,9,1,10,1,3,0] [0],.corner [1,72057594037927936,7,0,11,2,5,9,1,10,2,1,4,1,1,2,1,0,0] [0]],[0,1,2,3,4,-5,-10763603109415486,5,-8,2719696793371278,2,-6,13598483966856391,-4,8159090380113834,-2,82238013867330617,6,-3,222838489188895868,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L138S1O0
namespace FifthStrict.CloudRoute.Crop.P241L144S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-16145404664123229,-15607224508652455),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,9,1,10,0] [0],.corner [1,72057594037927936,7,0,2,5,9,1,4,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [2,31698907893021184,5,0,5,9,1,10,0,40358686144906752,5,0,2,5,9,1,0] [0],.corner [2,17179886176295680,5,0,5,9,1,10,0,54877707861632256,5,0,2,5,9,1,0] [0],.corner [1,72057594037927936,8,0,11,5,9,1,3,4,10,1,3,0] [0],.corner [1,72057594037927936,6,0,8,5,9,1,10,1,3,0] [0],.corner [1,72057594037927936,5,0,5,12,9,1,0] [0],.corner [1,72057594037927936,5,0,2,5,9,1,0] [0],.corner [1,72057594037927936,8,0,2,5,9,1,3,4,10,2,2,6,1,1,9,1,0,0] [1,0,10,0,0]],[0,1,-3,208690013684838987,0,2,3,4,5,6,-9,-10763603109415486,-5,-10763603109415486,7,-8,2719696793371278,8,9,-5,-10763603109415486,0,-8,2719696793371278,-6,13598483966856391,-4,13598483966856391,-2,82238013867330617,-3,208690013684838987,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L144S0O0
namespace FifthStrict.CloudRoute.Crop.P241L144S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-16683584819594003,-16145404664123229),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [2,29920806293920256,5,0,5,9,1,10,0,42136787744007680,5,0,2,5,9,1,0] [0],.corner [2,31485724518071808,5,0,5,9,1,10,0,40571869519856128,5,0,2,5,9,1,0] [0],.corner [1,72057594037927936,5,0,5,9,1,10,0] [0],.corner [1,72057594037927936,7,0,2,5,9,1,4,10,2,0,3,1,1,2,1,0,0] [0],.land 241 144 1 0],[0,1,2,3,4,3,-8,1368066024853710,-7,-16612695999731370,-6,14222439680830064,-5,-11040739498389118,-4,13358191706578262]⟩
def localLedger : Ledger := fun key => if key = (241,144,1,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(13358191706578262,16318180760227669),(-11040739498389118,-8610882487532389),(14222439680830064,16318180760227669),(-16612695999731370,-16145404664123229),(0,1368066024853710),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P241L144S1O0
namespace FifthStrict.CloudRoute.Crop.P241L144S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,9,3,1,0] [0],.corner [1,72057594037927936,5,0,5,9,1,4,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,8,5,9,1,0] [0],.corner [1,72057594037927936,5,0,5,12,9,1,0] [0],.corner [1,72057594037927936,4,0,5,9,1,0] [0],.corner [1,72057594037927936,8,0,5,12,9,3,1,4,10,2,2,6,1,1,9,1,0,0] [0],.corner [1,72057594037927936,9,0,11,2,5,12,9,3,1,4,2,4,8,1,1,9,1,0,2,0,2,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,0,5,12,9,3,1,4,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,5,9,1,7,0] [0],.corner [1,72057594037927936,5,0,11,5,9,1,0] [0],.corner [1,72057594037927936,8,0,11,2,5,9,3,1,4,2,3,7,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,9,3,1,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,11,2,5,9,3,1,4,2,0,4,1,1,11,1,0,0] [0],.land 241 144 2 0,.corner [1,72057594037927936,5,0,5,9,3,4,0] [0],.corner [1,72057594037927936,5,0,5,9,3,1,0] [0]],[0,1,2,3,4,5,6,-8,2719696793371278,4,7,-6,13194410920225545,8,-8,2719696793371278,-3,201615775932810547,-7,-15607224508652455,-7,-16145404664123229,-2,82238013867330617,2,3,9,-7,-16145404664123229,-2,82238013867330617,-1,70742377520284405,10,-3,205152894808824767,-1,66026219018932111,11,12,2,5,9,-7,-16263654058243230,-2,82238013867330617,-1,70742377520284405,10,-3,205152894808824767,-1,66026219018932111,13,14,-9,-15714295608209352,5,-8,1248050499103839,-7,-15305543141421683,-6,15510034666965977,15,-5,-8748573020523822,-5,-11823016194815254,16,16,10,-3,205152894808824767,-1,66026219018932111,-4,20684585610853713]⟩
def localLedger : Ledger := fun key => if key = (241,144,2,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,20684585610853713),(-11823016194815254,-8748573020523822),(15510034666965977,16318180760227669),(-15305543141421683,-15069044353181680),(0,1248050499103839),(-15714295608209352,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P241L144S2O0
namespace FifthStrict.CloudRoute.Crop.P241L144S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,9,1,10,0] [0],.land 241 144 3 0],[0,1,-7,-17167721058960391]⟩
def localLedger : Ledger := fun key => if key = (241,144,3,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17167721058960391,-15069044353181680),(0,5439393586742556),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P241L144S3O0
namespace FifthStrict.CloudRoute.Crop.P241L144S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,3,0,5,1,0] [0],.land 241 144 4 0],[0,1,-7,-16861530327494726]⟩
def localLedger : Ledger := fun key => if key = (241,144,4,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-16861530327494726,-15069044353181680),(0,5439393586742556),(-17221764975064777,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P241L144S4O0
namespace FifthStrict.CloudRoute.Crop.P241L144S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,9,6,1,0] [0],.land 241 144 5 0],[0,1,-7,-16861530327494726]⟩
def localLedger : Ledger := fun key => if key = (241,144,5,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-16861530327494726,-15069044353181680),(0,5439393586742556),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P241L144S5O0
namespace FifthStrict.CloudRoute.Crop.P241L147S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-16145404664123229,-15607224508652455),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,5,1,0] [0],.corner [3,24326677428726528,4,0,5,1,7,0,9237122299796224,5,0,2,5,1,10,0,38493794309405184,5,0,2,5,9,1,0] [0],.corner [1,72057594037927936,6,0,2,5,9,1,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,11,2,5,9,1,7,10,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,3,1,0] [0],.corner [3,25108196107994624,4,0,5,1,7,0,8500707356588800,5,0,2,5,1,10,0,38448690573344512,5,0,2,5,9,1,0] [2,0,0],.corner [1,72057594037927936,8,0,11,2,5,9,3,1,7,1,7,0] [0],.land 241 147 0 0,.corner [1,72057594037927936,7,0,11,2,5,3,1,10,2,0,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,9,1,0] [0],.corner [1,72057594037927936,6,0,2,5,9,1,10,1,3,0] [0],.corner [1,72057594037927936,9,0,11,2,5,12,9,1,7,10,2,0,4,1,1,11,1,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,11,2,5,9,1,10,2,1,4,1,1,2,1,0,0] [0]],[0,1,2,-6,13598483966856391,3,-3,222838489188895868,-1,70742377520284405,4,5,3,-3,222838489188895868,-1,70742377520284405,6,7,8,-9,-6119885328710417,-9,-7146358005571688,9,10,11,-3,222838489188895868,-1,70742377520284405,-8,1739601464896730,3,-7,-15754278925989116,12,-6,11285545086069813,-5,-13234483229133948,-4,15815176239862450]⟩
def localLedger : Ledger := fun key => if key = (241,147,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(15815176239862450,16318180760227669),(-13234483229133948,-12916323731298583),(10878787173485113,11285545086069813),(-16145404664123229,-15754278925989116),(0,1739601464896730),(-7146358005571688,-6119885328710417)] else (none)
end FifthStrict.CloudRoute.Crop.P241L147S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0241Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P241L125S0O0.localLedger,P241L125S0O0.packet,P241L125S0O0.box),(P241L125S1O0.localLedger,P241L125S1O0.packet,P241L125S1O0.box),(P241L125S2O0.localLedger,P241L125S2O0.packet,P241L125S2O0.box),(P241L125S3O0.localLedger,P241L125S3O0.packet,P241L125S3O0.box),(P241L125S4O0.localLedger,P241L125S4O0.packet,P241L125S4O0.box),(P241L125S5O0.localLedger,P241L125S5O0.packet,P241L125S5O0.box),(P241L125S7O0.localLedger,P241L125S7O0.packet,P241L125S7O0.box),(P241L138S0O0.localLedger,P241L138S0O0.packet,P241L138S0O0.box),(P241L138S1O0.localLedger,P241L138S1O0.packet,P241L138S1O0.box),(P241L144S0O0.localLedger,P241L144S0O0.packet,P241L144S0O0.box),(P241L144S1O0.localLedger,P241L144S1O0.packet,P241L144S1O0.box),(P241L144S2O0.localLedger,P241L144S2O0.packet,P241L144S2O0.box),(P241L144S3O0.localLedger,P241L144S3O0.packet,P241L144S3O0.box),(P241L144S4O0.localLedger,P241L144S4O0.packet,P241L144S4O0.box),(P241L144S5O0.localLedger,P241L144S5O0.packet,P241L144S5O0.box),(P241L147S0O0.localLedger,P241L147S0O0.packet,P241L147S0O0.box)]
private theorem batchOK_Part0241Block0000 : CropRoute.batchPackets batchRows_Part0241Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P241L125S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L125S0O0
namespace FifthStrict.CloudRoute.Crop.P241L125S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L125S1O0
namespace FifthStrict.CloudRoute.Crop.P241L125S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L125S2O0
namespace FifthStrict.CloudRoute.Crop.P241L125S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L125S3O0
namespace FifthStrict.CloudRoute.Crop.P241L125S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L125S4O0
namespace FifthStrict.CloudRoute.Crop.P241L125S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L125S5O0
namespace FifthStrict.CloudRoute.Crop.P241L125S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L125S7O0
namespace FifthStrict.CloudRoute.Crop.P241L138S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L138S0O0
namespace FifthStrict.CloudRoute.Crop.P241L138S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L138S1O0
namespace FifthStrict.CloudRoute.Crop.P241L144S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L144S0O0
namespace FifthStrict.CloudRoute.Crop.P241L144S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L144S1O0
namespace FifthStrict.CloudRoute.Crop.P241L144S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L144S2O0
namespace FifthStrict.CloudRoute.Crop.P241L144S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L144S3O0
namespace FifthStrict.CloudRoute.Crop.P241L144S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L144S4O0
namespace FifthStrict.CloudRoute.Crop.P241L144S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L144S5O0
namespace FifthStrict.CloudRoute.Crop.P241L147S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L147S0O0
