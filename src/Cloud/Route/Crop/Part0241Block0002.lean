import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P241L178S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,11,2,5,9,3,1,7,1,7,0] [0],.land 241 178 1 0],[0,1,-5,-12511186394003797]⟩
def localLedger : Ledger := fun key => if key = (241,178,1,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12511186394003797,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P241L178S1O0
namespace FifthStrict.CloudRoute.Crop.P241L178S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,9,3,1,7,10,2,2,6,1,1,9,1,0,0] [0],.land 241 178 2 0],[0,1,-5,-12870330089600114]⟩
def localLedger : Ledger := fun key => if key = (241,178,2,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12870330089600114,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P241L178S2O0
namespace FifthStrict.CloudRoute.Crop.P241L182S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,9,1,10,0] [0],.land 241 182 0 0],[0,1,-5,-12203175487712733]⟩
def localLedger : Ledger := fun key => if key = (241,182,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-12203175487712733,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L182S0O0
namespace FifthStrict.CloudRoute.Crop.P241L182S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,9,1,7,4,2,0,3,1,1,2,1,0,0] [1,0,9,5,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L182S1O0
namespace FifthStrict.CloudRoute.Crop.P241L182S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,4,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,7,0,2,5,9,1,7,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,11,2,5,9,1,7,10,2,0,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,8,0,2,5,12,9,1,7,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.corner [1,72057594037927936,8,0,11,2,5,9,1,7,4,2,0,4,1,1,11,1,0,0] [0]],[0,1,2,3,4,-8,2719696793371278,5,-6,13598483966856391,-4,13598483966856391,-2,82238013867330617,6,-3,222838489188895868,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L182S2O0
namespace FifthStrict.CloudRoute.Crop.P241L182S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,9,1,4,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,2,5,9,1,7,4,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,11,2,5,9,1,7,4,2,0,4,1,1,11,1,0,0] [0]],[0,1,2,-3,222838489188895868,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L182S3O0
namespace FifthStrict.CloudRoute.Crop.P241L182S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,10,0] [0],.land 241 182 4 0],[0,1,0,-9,-744977524024283,-5,-12027260562811999]⟩
def localLedger : Ledger := fun key => if key = (241,182,4,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12027260562811999,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,-744977524024283)] else (none)
end FifthStrict.CloudRoute.Crop.P241L182S4O0
namespace FifthStrict.CloudRoute.Crop.P241L182S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,9,1,10,1,4,0] [0],.corner [1,72057594037927936,7,0,2,5,12,9,1,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,5,9,1,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,5,12,1,10,0] [0],.corner [1,72057594037927936,8,0,2,5,12,9,1,7,10,2,2,6,1,1,12,1,0,0] [0]],[0,1,-3,219301370312881648,2,3,4,5,-7,-13992684042240132,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L182S5O0
namespace FifthStrict.CloudRoute.Crop.P241L182S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,3,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,5,12,1,10,0] [0],.corner [1,72057594037927936,5,0,5,9,1,7,0] [0]],[0,1,2,3,-7,-13992684042240132,-2,82238013867330617,-3,219301370312881648,0,1,2,3,-7,-13992684042240132,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L182S8O0
namespace FifthStrict.CloudRoute.Crop.P241L182S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,3,10,0] [0],.corner [1,72057594037927936,7,0,2,5,9,1,7,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,5,9,7,10,0] [0]],[0,1,-3,219301370312881648,0,2,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L182S9O0
namespace FifthStrict.CloudRoute.Crop.P241L185S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,12,9,3,4,2,0,3,1,1,5,1,0,0] [2,9,1,0,0,0,0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,7,0,5,12,9,1,3,4,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,0,5,12,9,3,4,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,5,9,3,4,0] [0]],[0,1,2,3,-4,19037877553598947,-2,82238013867330617,1,2,4,-4,19037877553598947,-2,82238013867330617,-3,201615775932810547,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L185S0O0
namespace FifthStrict.CloudRoute.Crop.P241L185S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,11,2,5,12,9,3,4,2,1,6,1,1,2,1,2,0,3,1,1,2,1,0,0,0] [0],.corner [1,72057594037927936,5,0,5,9,3,4,0] [2,9,6,0,1,0,0,0,0],.corner [1,72057594037927936,7,0,11,5,12,9,3,4,1,6,0] [2,0,0]],[0,1,2,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L185S7O0
namespace FifthStrict.CloudRoute.Crop.P241L194S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,4,0] [0],.corner [1,72057594037927936,6,0,5,9,1,3,10,2,0,2,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,5,12,9,1,3,4,10,2,1,6,1,1,12,1,2,1,5,1,1,9,1,0,0,0] [0]],[0,1,2,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L194S5O0
namespace FifthStrict.CloudRoute.Crop.P241L194S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,6,3,4,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,5,6,3,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,6,0,5,6,3,4,10,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,0,5,6,1,3,10,0] [10,2,12,0,5,4,0,0,0,0,0],.corner [1,72057594037927936,5,0,5,6,3,10,0] [10,2,0,0,0],.corner [1,72057594037927936,7,0,2,5,6,1,3,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,5,6,3,4,10,2,0,3,1,1,5,1,0,0] [2,0,0]],[0,1,2,3,0,4,5,-4,19037877553598947,6,7,1,-9,-2152720621883098,7,1,-9,-2152720621883098,-8,2719696793371278,1,-6,19037877553598947,-4,19037877553598947,-7,-13454503886769358,-1,70742377520284405,-7,-13992684042240132,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L194S9O0
namespace FifthStrict.CloudRoute.Crop.P241L194S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,9,3,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,5,9,3,4,10,2,1,4,1,1,9,1,0,0] [2,9,6,0,12,0,0,0,0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,5,0,5,9,3,4,0] [2,0,0],.corner [1,72057594037927936,5,0,5,9,3,4,0] [2,9,1,0,0,0,0],.corner [1,72057594037927936,6,0,2,5,9,3,4,1,3,0] [0],.corner [1,72057594037927936,5,0,5,9,3,4,0] [2,9,10,0,4,0,12,0,0,0,0]],[0,1,2,3,0,4,5,6,-4,19037877553598947,-7,-13454503886769358,-1,70742377520284405,-7,-13992684042240132,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P241L194S10O0
namespace FifthStrict.CloudRoute.Crop.P241L229S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,12,9,1,7,1,6,0] [0],.corner [1,72057594037927936,6,0,2,12,9,1,7,0] [0],.land 241 229 0 0,.corner [1,72057594037927936,7,0,2,5,12,9,1,7,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,3,-8,5258751683672935,-5,-9734062940776021,-4,5619408588744048]⟩
def localLedger : Ledger := fun key => if key = (241,229,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5619408588744048,10878787173485113),(-9734062940776021,-8610882487532389),(0,5439393586742556),(-11839963420357035,-11301783264886261),(0,5258751683672935),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P241L229S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0241Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P241L178S1O0.localLedger,P241L178S1O0.packet,P241L178S1O0.box),(P241L178S2O0.localLedger,P241L178S2O0.packet,P241L178S2O0.box),(P241L182S0O0.localLedger,P241L182S0O0.packet,P241L182S0O0.box),(P241L182S1O0.localLedger,P241L182S1O0.packet,P241L182S1O0.box),(P241L182S2O0.localLedger,P241L182S2O0.packet,P241L182S2O0.box),(P241L182S3O0.localLedger,P241L182S3O0.packet,P241L182S3O0.box),(P241L182S4O0.localLedger,P241L182S4O0.packet,P241L182S4O0.box),(P241L182S5O0.localLedger,P241L182S5O0.packet,P241L182S5O0.box),(P241L182S8O0.localLedger,P241L182S8O0.packet,P241L182S8O0.box),(P241L182S9O0.localLedger,P241L182S9O0.packet,P241L182S9O0.box),(P241L185S0O0.localLedger,P241L185S0O0.packet,P241L185S0O0.box),(P241L185S7O0.localLedger,P241L185S7O0.packet,P241L185S7O0.box),(P241L194S5O0.localLedger,P241L194S5O0.packet,P241L194S5O0.box),(P241L194S9O0.localLedger,P241L194S9O0.packet,P241L194S9O0.box),(P241L194S10O0.localLedger,P241L194S10O0.packet,P241L194S10O0.box),(P241L229S0O0.localLedger,P241L229S0O0.packet,P241L229S0O0.box)]
private theorem batchOK_Part0241Block0002 : CropRoute.batchPackets batchRows_Part0241Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P241L178S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L178S1O0
namespace FifthStrict.CloudRoute.Crop.P241L178S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L178S2O0
namespace FifthStrict.CloudRoute.Crop.P241L182S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L182S0O0
namespace FifthStrict.CloudRoute.Crop.P241L182S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L182S1O0
namespace FifthStrict.CloudRoute.Crop.P241L182S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L182S2O0
namespace FifthStrict.CloudRoute.Crop.P241L182S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L182S3O0
namespace FifthStrict.CloudRoute.Crop.P241L182S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L182S4O0
namespace FifthStrict.CloudRoute.Crop.P241L182S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L182S5O0
namespace FifthStrict.CloudRoute.Crop.P241L182S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L182S8O0
namespace FifthStrict.CloudRoute.Crop.P241L182S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L182S9O0
namespace FifthStrict.CloudRoute.Crop.P241L185S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L185S0O0
namespace FifthStrict.CloudRoute.Crop.P241L185S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L185S7O0
namespace FifthStrict.CloudRoute.Crop.P241L194S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L194S5O0
namespace FifthStrict.CloudRoute.Crop.P241L194S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L194S9O0
namespace FifthStrict.CloudRoute.Crop.P241L194S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L194S10O0
namespace FifthStrict.CloudRoute.Crop.P241L229S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0241Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0241Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P241L229S0O0
