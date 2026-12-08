import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P753L1318S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,8,1,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,10,0] [0],.corner [1,72057594037927936,7,0,6,2,7,8,1,10,2,0,4,1,1,6,1,0,0] [0],.land 753 1318 0 0],[0,1,2,3,0,-7,-14668420703577429,-7,-15910996266686266,0,-6,12511590637106349,-5,-11000949294961374,-4,14768956179355086]⟩
def localLedger : Ledger := fun key => if key = (753,1318,0,0) then some [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(223722768907899423,224607048626902978),(14768956179355086,16318180760227669),(-11000949294961374,-10763603109415486),(10878787173485113,12511590637106349),(-15910996266686266,-14668420703577429),(0,2719696793371278),(-4305441243766195,-3767261088295421)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1318S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1318S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,1,10,0] [0],.corner [1,72057594037927936,4,0,2,1,10,0] [0],.corner [1,72057594037927936,6,0,6,2,7,1,10,2,1,4,1,1,2,1,0,0] [0],.land 753 1318 1 0,.corner [1,72057594037927936,6,0,2,7,1,5,10,0] [0]],[0,1,2,3,1,-9,-3454007992038097,4,-7,-13632424174512166,-7,-14772587161518658,0,-6,12528083899805691,-5,-11647615040560011,-4,14691550470687663]⟩
def localLedger : Ledger := fun key => if key = (753,1318,1,0) then some [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(14691550470687663,16318180760227669),(-11647615040560011,-10763603109415486),(10878787173485113,12528083899805691),(-14772587161518658,-13632424174512166),(0,2719696793371278),(-4305441243766195,-3454007992038097)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1318S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1318S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,1,5,10,0] [0],.corner [1,72057594037927936,4,0,2,1,10,0] [0],.corner [1,72057594037927936,6,0,6,2,7,1,10,1,3,0] [0],.land 753 1318 2 0],[0,1,2,3,1,-9,-3380280823546310,0,-7,-11060226033544794,-7,-12771671714147145,0,-6,12670594365262322,-5,-11458165537771133,-4,14728446841138844]⟩
def localLedger : Ledger := fun key => if key = (753,1318,2,0) then some [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(14728446841138844,16318180760227669),(-11458165537771133,-10763603109415486),(10878787173485113,12670594365262322),(-12771671714147145,-11060226033544794),(0,2719696793371278),(-4305441243766195,-3380280823546310)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1318S2O0
namespace FifthStrict.CloudRoute.Crop.P753L1318S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.land 753 1318 3 0,.corner [1,72057594037927936,7,0,2,7,3,1,5,10,0] [0]],[0,1,-7,-9810469210614137,1,-6,15830383995084156]⟩
def localLedger : Ledger := fun key => if key = (753,1318,3,0) then some [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,15830383995084156),(-12916323731298583,-9810469210614137),(0,2719696793371278),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1318S3O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(311266461089251372,318340698841279812),(212227132560853208,219301370312881648),(16318180760227669,17678029156913308),(-4305441243766195,-3767261088295421),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,7,12,9,1,3,5,4,10,2,0,4,1,1,7,1,0,2,0,4,1,1,3,1,0,0] [0],.corner [1,72057594037927936,8,0,7,12,9,1,3,4,10,2,0,4,1,1,7,1,0,0] [6,0,0],.corner [1,72057594037927936,8,0,7,12,9,1,3,4,10,2,0,4,1,1,7,1,0,0] [6,0,9,12,0,0,0],.corner [1,72057594037927936,9,0,2,7,12,9,1,3,4,10,2,0,4,1,1,2,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,2,1,3,4,0] [0]],[0,1,2,3,-6,13598483966856391,4,-4,16998104958570488,-3,215764251436867428,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L1798S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,9,3,4,10,1,1,0] [0],.land 753 1798 1 0],[0,1,-7,-11439114230483445]⟩
def localLedger : Ledger := fun key => if key = (753,1798,1,0) then some [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-11439114230483445,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1798S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,9,3,4,0] [0],.land 753 1798 2 0],[0,1,-7,-11572976343503644]⟩
def localLedger : Ledger := fun key => if key = (753,1798,2,0) then some [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-11572976343503644,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1798S2O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,11,6,7,12,9,3,4,1,7,0] [0],.land 753 1798 3 0],[0,1,-7,-12521244192979611]⟩
def localLedger : Ledger := fun key => if key = (753,1798,3,0) then some [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12521244192979611,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1798S3O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,8,1,3,4,10,2,0,4,1,1,6,1,0,0] [0],.land 753 1798 4 0],[0,1,-7,-11967641550656899]⟩
def localLedger : Ledger := fun key => if key = (753,1798,4,0) then some [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-11967641550656899,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1798S4O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,9,1,3,4,10,2,2,6,1,1,9,1,0,0] [0],.land 753 1798 5 0],[0,1,-7,-12521244192979611]⟩
def localLedger : Ledger := fun key => if key = (753,1798,5,0) then some [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12521244192979611,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1798S5O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,11,6,7,9,3,4,1,6,0] [0],.land 753 1798 6 0],[0,1,-7,-12449917983521168]⟩
def localLedger : Ledger := fun key => if key = (753,1798,6,0) then some [(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12449917983521168,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1798S6O0
namespace FifthStrict.CloudRoute.Crop.P753L1860S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,12,9,1,3,4,10,0,2,2,4,7,1,1,10,1,0,2,1,5,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,9,1,5,10,1,1,0] [0],.land 753 1860 1 0],[0,1,2,0,-6,20437471297860043,-5,-10664425919285443,-4,12184177503044633]⟩
def localLedger : Ledger := fun key => if key = (753,1860,1,0) then some [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(219301370312881648,222838489188895868),(12184177503044633,16318180760227669),(-10664425919285443,-8610882487532389),(16318180760227669,20437471297860043),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1860S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1860S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,9,1,10,1,4,0] [0],.land 753 1860 3 0],[0,1,-7,-17173590149994780]⟩
def localLedger : Ledger := fun key => if key = (753,1860,3,0) then some [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17173590149994780,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1860S3O0
namespace FifthStrict.CloudRoute.Crop.P753L1860S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,12,9,1,3,4,10,0,2,2,4,7,1,1,10,1,0,2,1,5,1,1,9,1,0,0] [0],.corner [2,10437874747903744,6,2,7,9,1,10,0,0,61619719290024192,6,7,9,1,3,0,2,0] [0],.corner [1,72057594037927936,7,0,2,7,8,1,3,10,1,2,0] [0],.corner [1,72057594037927936,7,0,2,7,9,1,3,10,1,2,0] [10,6,0,12,0,1,0,5,0,0,0],.corner [1,72057594037927936,8,0,2,7,9,8,1,3,10,2,2,6,1,1,9,1,0,0] [0]],[0,1,-4,13598483966856391,0,-8,6799241983428195,0,2,-4,13598483966856391,0,-8,6799241983428195,-6,19037877553598947,0,3,-4,13598483966856391,0,-8,6799241983428195,0,4,-4,13598483966856391,0,-8,6799241983428195,-6,19037877553598947,-2,328952055469322472]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L1860S5O0
namespace FifthStrict.CloudRoute.Crop.P753L1860S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,12,9,1,3,4,10,0,2,2,4,7,1,1,10,1,0,2,1,5,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,9,1,3,10,1,2,0] [10,6,0,0,0],.corner [1,72057594037927936,5,0,2,7,9,1,0] [1,0,2,0,6,0,0],.corner [2,8330875275543808,6,2,7,9,1,10,0,0,63726718762384128,6,9,1,0,6,2,7,0] [6,0,0],.corner [1,72057594037927936,5,0,2,7,9,1,0] [1,0,0]],[0,1,-4,13598483966856391,0,-8,6799241983428195,2,-6,19037877553598947,3,4,-6,19037877553598947,-2,336026293221350912]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L1860S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0753Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P753L1318S0O0.localLedger,P753L1318S0O0.packet,P753L1318S0O0.box),(P753L1318S1O0.localLedger,P753L1318S1O0.packet,P753L1318S1O0.box),(P753L1318S2O0.localLedger,P753L1318S2O0.packet,P753L1318S2O0.box),(P753L1318S3O0.localLedger,P753L1318S3O0.packet,P753L1318S3O0.box),(P753L1798S0O0.localLedger,P753L1798S0O0.packet,P753L1798S0O0.box),(P753L1798S1O0.localLedger,P753L1798S1O0.packet,P753L1798S1O0.box),(P753L1798S2O0.localLedger,P753L1798S2O0.packet,P753L1798S2O0.box),(P753L1798S3O0.localLedger,P753L1798S3O0.packet,P753L1798S3O0.box),(P753L1798S4O0.localLedger,P753L1798S4O0.packet,P753L1798S4O0.box),(P753L1798S5O0.localLedger,P753L1798S5O0.packet,P753L1798S5O0.box),(P753L1798S6O0.localLedger,P753L1798S6O0.packet,P753L1798S6O0.box),(P753L1860S1O0.localLedger,P753L1860S1O0.packet,P753L1860S1O0.box),(P753L1860S3O0.localLedger,P753L1860S3O0.packet,P753L1860S3O0.box),(P753L1860S5O0.localLedger,P753L1860S5O0.packet,P753L1860S5O0.box),(P753L1860S6O0.localLedger,P753L1860S6O0.packet,P753L1860S6O0.box)]
private theorem batchOK_Part0753Block0006 : CropRoute.batchPackets batchRows_Part0753Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P753L1318S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1318S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1318S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1318S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1318S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1318S2O0
namespace FifthStrict.CloudRoute.Crop.P753L1318S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1318S3O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1798S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1798S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1798S2O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1798S3O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1798S4O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1798S5O0
namespace FifthStrict.CloudRoute.Crop.P753L1798S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1798S6O0
namespace FifthStrict.CloudRoute.Crop.P753L1860S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1860S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1860S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1860S3O0
namespace FifthStrict.CloudRoute.Crop.P753L1860S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1860S5O0
namespace FifthStrict.CloudRoute.Crop.P753L1860S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0006 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0006 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1860S6O0
